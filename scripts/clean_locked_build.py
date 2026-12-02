"""Rebuild project modules from source with the pinned package caches and bounded concurrency."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import time


ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^import (EulerLean(?:\.[\w']+)*)$", re.MULTILINE)
LOCKS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def record(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def verify_packages(project):
    manifest = json.loads((project / "lake-manifest.json").read_text())
    directory = ROOT / manifest["packagesDir"]
    revisions = {}
    for package in manifest["packages"]:
        name = package["name"]
        if package["type"] != "git":
            raise ValueError(f"Unpinned package {name}")
        path = directory / name
        revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
        if revision != package["rev"]:
            raise ValueError(f"Package revision mismatch for {name}")
        changed = subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=path)
        if changed:
            raise ValueError(f"Changed tracked package sources in {name}")
        revisions[name] = revision
    return directory, revisions


def git_head(project, revision="HEAD"):
    return subprocess.check_output(["git", "rev-parse", "--verify", revision + "^{commit}"],
                                   cwd=project, text=True).strip()


def prepare(folder, revision):
    project = folder / "project"
    manifest = folder / "inputs.json"
    if manifest.exists():
        data = json.loads(manifest.read_text())
        commit = data["commit"]
        if revision is not None and git_head(ROOT, revision) != commit:
            raise ValueError("Choose a different snapshot name for this revision")
    else:
        commit = git_head(ROOT, revision or "HEAD")
        folder.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "clone", "--local", "--no-hardlinks", "--no-checkout",
                        "--quiet", str(ROOT), str(project)], check=True)
        subprocess.run(["git", "checkout", "--quiet", "--detach", commit], cwd=project, check=True)
        packages, revisions = verify_packages(project)
        (project / ".lake").mkdir(exist_ok=True)
        (project / ".lake" / "packages").symlink_to(packages, target_is_directory=True)
        if (project / ".lake" / "build").exists():
            raise ValueError("A fresh project build directory was expected")
        files = [project / name for name in (*LOCKS, "EulerLean.lean")]
        files.extend(sorted((project / "EulerLean").rglob("*.lean")))
        hashes = {str(f.relative_to(project)): digest(f) for f in files}
        data = {"commit": commit, "packages": revisions, "files": hashes}
        record(manifest, data)
    if git_head(project) != commit:
        raise ValueError("The detached checkout revision changed")
    if subprocess.check_output(["git", "status", "--porcelain"], cwd=project):
        raise ValueError("The certificate checkout contains changes")
    if verify_packages(project)[1] != data["packages"]:
        raise ValueError("A pinned package revision changed")
    for name, expected in data["files"].items():
        if digest(project / name) != expected:
            raise ValueError(f"Changed checkout source {name}")
    return project


def dependencies(project):
    deps = {}
    pending = ["EulerLean"]
    while pending:
        name = pending.pop()
        if name in deps:
            continue
        src = project / (name.replace(".", "/") + ".lean")
        deps[name] = set(IMPORT.findall(src.read_text()))
        pending.extend(deps[name] - deps.keys())
    return deps


def build_module(project, logs, name):
    start = time.monotonic()
    log = logs / (name + ".log")
    with log.open("wb") as output:
        result = subprocess.run(["lake", "build", "+" + name], cwd=project, stdout=output, stderr=subprocess.STDOUT)
    info = {"module": name, "exit": result.returncode, "seconds": round(time.monotonic() - start, 3), "log_sha256": digest(log)}
    record(logs / (name + ".json"), info)
    if result.returncode:
        raise RuntimeError(f"Failed to build {name}. See {log}")
    return name


def validate_log(project, logs, name):
    stamp = logs / (name + ".json")
    if not stamp.exists():
        return False
    info = json.loads(stamp.read_text())
    log = logs / (name + ".log")
    olean = project / ".lake" / "build" / "lib" / "lean" / (name.replace(".", "/") + ".olean")
    return info["exit"] == 0 and olean.is_file() and info["log_sha256"] == digest(log)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", help="Snapshot name under .lake/certificates")
    parser.add_argument("--workers", type=int, choices=(1, 2, 3), default=2)
    parser.add_argument("--revision", help="Git commit for a fresh detached checkout; defaults to HEAD")
    args = parser.parse_args()
    if not re.fullmatch(r"[A-Za-z0-9_-]+", args.name):
        parser.error("Use a single snapshot name")
    folder = ROOT / ".lake" / "certificates" / args.name
    project = prepare(folder, args.revision)
    deps = dependencies(project)
    logs = folder / "logs"
    logs.mkdir(exist_ok=True)
    done = {name for name in deps if validate_log(project, logs, name)}
    unfinished = set(deps) - done
    running = set()
    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        while unfinished or running:
            ready = sorted(name for name in unfinished if deps[name] <= done)
            for name in ready[:args.workers - len(running)]:
                unfinished.remove(name)
                running.add(pool.submit(build_module, project, logs, name))
            if not running:
                raise ValueError(f"Unresolved local import dependencies: {sorted(unfinished)}")
            finished, running = wait(running, return_when=FIRST_COMPLETED)
            for task in finished:
                name = task.result()
                done.add(name)
                print(f"{len(done)}/{len(deps)} {name}", flush=True)
    for name, command in [
        ("aggregate", ["lake", "build"]),
        ("leaves", ["lake", "env", "lean", "-j1", "EulerLean/Audit/Leaves.lean"]),
        ("main", ["lake", "env", "lean", "-j1", "EulerLean/Audit/Main.lean"]),
    ]:
        with (folder / (name + ".log")).open("wb") as output:
            subprocess.run(command, cwd=project, stdout=output, stderr=subprocess.STDOUT, check=True)
    report = {"input_sha256": digest(folder / "inputs.json"), "modules": len(done),
              "seconds_this_invocation": round(time.monotonic() - start, 3),
              "audits": {n: digest(folder / (n + ".log")) for n in ("main", "leaves", "aggregate")}}
    record(folder / "completed.json", report)
    print(json.dumps(report), flush=True)


if __name__ == "__main__":
    main()

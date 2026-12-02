"""Check a completed locked build and replay the exact Euler theorem in its detached checkout."""

import argparse
from collections import Counter
import csv
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from clean_locked_build import ROOT, dependencies, digest, prepare, validate_log
from declaration_inventory import aggregate_inventory


THEOREM = "EulerLean.Euler.theorem12"
MODULE = "EulerLean.Euler.Theorem12Actual"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_ROW = re.compile(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", re.M)
FREE_ROW = re.compile(r"^'([^']+)' does not depend on any axioms", re.M)


def verify(condition, message):
    if not condition:
        raise ValueError(message)


def checked_roots(output):
    roots = {}
    for name, axioms in AXIOM_ROW.findall(output):
        actual = set(map(str.strip, axioms.split(",")))
        verify(name not in roots and actual <= ALLOWED, f"Duplicate or unapproved axiom row for {name}")
        roots[name] = actual
    for name in FREE_ROW.findall(output):
        verify(name not in roots, f"Duplicate axiom row for {name}")
        roots[name] = set()
    return roots


def certificate(folder):
    verify((folder / "completed.json").is_file(), "A completed clean build is required")
    project = prepare(folder, None)
    inputs = json.loads((folder / "inputs.json").read_text())
    completed = json.loads((folder / "completed.json").read_text())
    verify(completed["input_sha256"] == digest(folder / "inputs.json"), "Build inputs changed")
    for name, expected in completed["audits"].items():
        verify(digest(folder / (name + ".log")) == expected, f"Changed {name} audit")
    deps = dependencies(project)
    verify(len(deps) == completed["modules"], "Clean build module count changed")
    for name in deps:
        verify(validate_log(project, folder / "logs", name), f"Missing successful kernel build for {name}")
    modules, declarations = aggregate_inventory(project)
    roots = checked_roots((folder / "leaves.log").read_text())
    verify(Counter(roots.keys()) == Counter(d["name"] for d in declarations), "Incomplete public-root audit")
    main = (folder / "main.log").read_text()
    verify(re.search(r"^EulerLean\.Euler\.theorem12 : EulerLean\.Euler\.Theorem12Target$", main, re.M),
           "Incorrect or missing theorem type")
    verify(checked_roots(main).get(THEOREM) == ALLOWED, "Wrong transitive axioms for Theorem 1.2")

    def run(command, env=None):
        return subprocess.run(command, cwd=project, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, check=True).stdout

    replay = run(["lake", "env", "leanchecker", "-v", MODULE])
    verify(f"replaying {MODULE}" in replay, "Missing kernel replay")
    with tempfile.TemporaryDirectory() as tmp:
        closure = Path(tmp) / "closure.tsv"
        env = {**os.environ, "EULER_THEOREM_CLOSURE": str(closure)}
        audit = run(["lake", "env", "lean", "-j1", "Scratch/FinalTheoremDependencyAudit.lean"], env)
        canonical = gzip.decompress((ROOT / "reports/THEOREM12_DEPENDENCIES.tsv.gz").read_bytes())
        verify(closure.read_bytes() == canonical, "The clean declaration inventory differs from the reviewed inventory")
        with closure.open() as stream:
            rows = list(csv.DictReader(stream, delimiter="\t"))
        verify(f"checked_declarations={len(rows)} " in audit, "Incomplete checked-body replay")
    verify({r["declaration"] for r in rows if r["kind"] == "axiom"} == ALLOWED, "Invalid complete axiom set")
    local = {r["module"] for r in rows if r["module"].startswith("EulerLean.")}
    for name in local:
        relative = name.replace(".", "/") + ".lean"
        verify(digest(ROOT / relative) == inputs["files"][relative], f"Current theorem dependency changed: {name}")
    return {
        "proof_commit": inputs["commit"], "lean_toolchain": (project / "lean-toolchain").read_text().strip(),
        "mathlib_commit": inputs["packages"]["mathlib"], "input_sha256": completed["input_sha256"],
        "clean_build_modules_with_aggregate": len(deps), "clean_registered_modules": len(modules),
        "clean_public_declarations": len(roots), "axiom_free_public_declarations": sum(not x for x in roots.values()),
        "audit_log_sha256": completed["audits"], "theorem": THEOREM, "type": "EulerLean.Euler.Theorem12Target",
        "kernel_replayed_module": MODULE, "axioms": sorted(ALLOWED), "closure_declarations": len(rows),
        "closure_modules": len({r["module"] for r in rows}), "closure_kind_counts": dict(Counter(r["kind"] for r in rows)),
        "closure_project_modules": len(local), "closure_project_declarations": sum(r["module"] in local for r in rows),
        "closure_tsv_sha256": sha256(canonical).hexdigest(), "all_current_project_dependency_sources_match": True,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", help="Existing directory under .lake/certificates")
    args = parser.parse_args()
    if not re.fullmatch(r"[A-Za-z0-9_-]+", args.snapshot):
        parser.error("Use a single snapshot name")
    print(json.dumps(certificate(ROOT / ".lake" / "certificates" / args.snapshot), indent=2, sort_keys=True))

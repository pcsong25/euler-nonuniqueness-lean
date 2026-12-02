#!/usr/bin/env python3
"""Fresh project-only Lean build; imported public package objects are never built."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import resource
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
LOCKS = ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json')


def digest(path):
    value = hashlib.sha256()
    with Path(path).open('rb') as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b''):
            value.update(chunk)
    return value.hexdigest()


def write_json(path, value):
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def lean_code(text):
    """Remove nested comments and string literals while preserving command lines."""
    output = []
    i = depth = 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            output.extend('  ')
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            output.extend('  ')
            i += 2
        elif depth:
            output.append('\n' if text[i] == '\n' else ' ')
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            end = len(text) if end < 0 else end
            output.extend(' ' * (end - i))
            i = end
        elif text[i] == '"':
            output.append(' ')
            i += 1
            while i < len(text):
                if text[i] == '\\':
                    output.extend('  ')
                    i += 2
                elif text[i] == '"':
                    output.append(' ')
                    i += 1
                    break
                else:
                    output.append('\n' if text[i] == '\n' else ' ')
                    i += 1
        else:
            output.append(text[i])
            i += 1
    if depth:
        raise ValueError('Unclosed Lean block comment')
    return ''.join(output)


def uses_module_header(text):
    """Lean 4.33 Module.header permits `module` only before prelude/imports.

    Inspect the first noncomment token; a later Mathlib `module` tactic is not
    a module-system header. Preserve strings as tokens rather than skipping them.
    """
    i = 1 if text.startswith('\ufeff') else 0
    while i < len(text):
        if text[i].isspace():
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end + 1
        elif text.startswith('/-', i):
            depth = 1
            i += 2
            while depth and i < len(text):
                if text.startswith('/-', i):
                    depth += 1
                    i += 2
                elif text.startswith('-/', i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                raise ValueError('Unclosed Lean block comment')
        else:
            break
    return re.match(r'module(?=\s|$|/-|--)', text[i:]) is not None


def imports(text):
    result = []
    for match in re.finditer(r'^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)', lean_code(text), re.M):
        for name in match[1].split():
            if not re.fullmatch(r"[\w']+(?:\.[\w']+)*", name):
                raise ValueError(f'Unsupported import syntax: {name}')
            result.append(name)
    return result


def dependency_graph(project, roots=('EulerLean',)):
    project = Path(project)
    graph = {}
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name in graph:
            continue
        source = project / (name.replace('.', '/') + '.lean')
        if not source.is_file():
            raise ValueError(f'Missing local source for {name}: {source}')
        local = {n for n in imports(source.read_text()) if n == 'EulerLean' or n.startswith('EulerLean.')}
        graph[name] = local
        pending.extend(sorted(local - graph.keys()))
    topological_order(graph)
    return graph


def topological_order(graph):
    remaining = {name: set(deps) for name, deps in graph.items()}
    order = []
    while remaining:
        ready = sorted(name for name, deps in remaining.items() if not deps)
        if not ready:
            raise ValueError('Local import cycle or missing graph dependency: ' + ', '.join(sorted(remaining)))
        order.extend(ready)
        for name in ready:
            del remaining[name]
        for deps in remaining.values():
            deps.difference_update(ready)
    return order


def require_empty_build(project):
    build = Path(project) / '.lake/build'
    if build.is_symlink() or (build.exists() and any(build.iterdir())):
        raise ValueError('A fresh empty project .lake/build directory is required; choose a new checkout')


def git(project, *args):
    return subprocess.check_output(['git', *args], cwd=project, text=True).strip()


def verify_packages(project, packages):
    manifest = json.loads((Path(project) / 'lake-manifest.json').read_text())
    entries = manifest['packages']
    if len(entries) != 9 or len({p['name'] for p in entries}) != 9:
        raise ValueError('The release requires exactly nine locked public packages')
    revisions = {}
    for package in entries:
        name = package['name']
        if package['type'] != 'git' or not package['url'].startswith('https://github.com/'):
            raise ValueError(f'Package is not a pinned public Git source: {name}')
        directory = packages / name
        if not directory.is_dir() or git(directory, 'rev-parse', 'HEAD') != package['rev']:
            raise ValueError(f'Missing or mismatched pinned package {name}')
        if git(directory, 'status', '--porcelain', '--untracked-files=no'):
            raise ValueError(f'Tracked package sources are modified: {name}')
        revisions[name] = package['rev']
    if not (packages / 'mathlib/.lake/build/lib/lean').is_dir():
        raise ValueError('Matching mathlib object cache is missing; populate public caches before this build')
    return revisions


def object_part_paths(target):
    """Pinned Lean 4.33 exported/server/private filenames; legacy has main only."""
    target = Path(target)
    return {'main': target, 'server': Path(str(target) + '.server'),
            'private': Path(str(target) + '.private')}


def hash_object_parts(target):
    result = {}
    for role, path in object_part_paths(target).items():
        if path.is_symlink():
            raise ValueError(f'Kernel object part symlink is forbidden: {path.name}')
        if path.is_file():
            result[role] = digest(path)
    return result


def source_hashes(project):
    project = Path(project)
    files = [project / p for p in (*LOCKS, 'EulerLean.lean')]
    files.extend(sorted((project / 'EulerLean').rglob('*.lean')))
    return {str(p.relative_to(project)): digest(p) for p in files}


def command_record(command, cwd, log, **fields):
    start = time.monotonic()
    started = datetime.now(timezone.utc).isoformat()
    with Path(log).open('wb') as output:
        completed = subprocess.run(command, cwd=cwd, stdout=output, stderr=subprocess.STDOUT)
    return {**fields, 'command': list(command), 'cwd': str(cwd), 'exit': completed.returncode,
            'seconds': round(time.monotonic() - start, 6), 'started_utc': started,
            'log': str(log), 'log_sha256': digest(log)}


def run_modules(project, graph, logs, workers, compiler=('lake', 'env', 'lean')):
    """Compile local modules directly; never invoke Lake's dependency builder."""
    project, logs = Path(project), Path(logs)
    topological_order(graph)
    logs.mkdir(parents=True, exist_ok=True)
    done, remaining, records = set(), set(graph), {}

    def compile_module(name):
        relative = name.replace('.', '/')
        source = project / (relative + '.lean')
        target = project / '.lake/build/lib/lean' / (relative + '.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        command = [*compiler, '-j1', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
                   '-R', str(project), '-o', str(target), str(source)]
        record = command_record(command, project, logs / (name + '.log'), module=name,
                                source_sha256=digest(source))
        record['object_parts_sha256'] = hash_object_parts(target)
        record['object_sha256'] = record['object_parts_sha256'].get('main')
        record['object_format_expected'] = 'module-split' if uses_module_header(source.read_text()) else 'legacy-single'
        write_json(logs / (name + '.json'), record)
        if record['exit']:
            raise RuntimeError(f'Lean failed for {name} (exit {record["exit"]}); see {record["log"]}')
        if not record['object_sha256']:
            raise RuntimeError(f'Lean produced no object for {name}; see {record["log"]}')
        roles = set(record['object_parts_sha256'])
        if roles not in ({'main'}, {'main', 'server', 'private'}) or (record['object_format_expected'] == 'module-split' and len(roles) != 3):
            raise RuntimeError(f'Lean produced incomplete required split object parts for {name}; see {record["log"]}')
        return name, record

    with ThreadPoolExecutor(max_workers=workers) as pool:
        running = set()
        while remaining or running:
            ready = sorted(name for name in remaining if graph[name] <= done)
            for name in ready[:workers - len(running)]:
                remaining.remove(name)
                running.add(pool.submit(compile_module, name))
            if not running:
                raise ValueError('Unresolved local import cycle')
            finished, running = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                name, record = future.result()
                done.add(name)
                records[name] = record
                print(f'{len(done)}/{len(graph)} {name}', flush=True)
    return records


def machine_info():
    result = {'platform': platform.platform(), 'machine': platform.machine(),
              'python': platform.python_version(), 'logical_cpus': os.cpu_count()}
    try:
        result['physical_memory_bytes'] = os.sysconf('SC_PHYS_PAGES') * os.sysconf('SC_PAGE_SIZE')
    except (ValueError, OSError):
        pass
    return result


def build(project, output, workers=2, packages=None):
    project, output = Path(project).resolve(), Path(output).resolve()
    if output.exists() and any(output.iterdir()):
        raise ValueError('Evidence output must be new or empty; existing evidence is never overwritten')
    output.mkdir(parents=True, exist_ok=True)
    certificate = {'status': 'PARTIAL', 'scope': 'fresh project-source build; cached public imports',
                   'object_receipt_format': 'all-emitted-kernel-parts-v1',
                   'started_utc': datetime.now(timezone.utc).isoformat(), 'workers': workers,
                   'machine': machine_info(), 'commands': [], 'errors': []}
    start = time.monotonic()
    try:
        if Path(git(project, 'rev-parse', '--show-toplevel')).resolve() != project:
            raise ValueError('A dedicated Git checkout/export is required')
        certificate['source_commit'] = git(project, 'rev-parse', 'HEAD')
        if git(project, 'status', '--porcelain', '--untracked-files=no'):
            raise ValueError('Commit tracked release files before building')
        require_empty_build(project)
        hashes = source_hashes(project)
        tracked = set(subprocess.check_output(['git', 'ls-files', '-z'], cwd=project).decode().split('\0'))
        if set(hashes) - tracked:
            raise ValueError('All production Lean sources and locks must be Git-tracked')
        package_path = Path(packages).resolve() if packages else project / '.lake/packages'
        certificate['packages'] = verify_packages(project, package_path)
        local = project / '.lake/packages'
        local.parent.mkdir(exist_ok=True)
        if local.exists() or local.is_symlink():
            if local.resolve() != package_path.resolve():
                raise ValueError('Existing public package cache path differs from --packages')
        else:
            local.symlink_to(package_path, target_is_directory=True)
        graph = dependency_graph(project)
        certificate.update({'modules': len(graph), 'registered_modules': len(graph) - 1,
                            'source_sha256': hashes, 'lean_toolchain': (project / 'lean-toolchain').read_text().strip(),
                            'runner_sha256': digest(__file__)})
        for tool in ('lean', 'lake'):
            record = command_record(['lake', 'env', tool, '--version'], project, output / (tool + '-version.log'))
            certificate['commands'].append(record)
            if record['exit']:
                raise RuntimeError(f'Cannot execute pinned {tool}; see {record["log"]}')
        write_json(output / 'inputs.json', {k: v for k, v in certificate.items() if k not in ('commands', 'errors', 'status')})
        records = run_modules(project, graph, output / 'modules', workers)
        certificate['compiled_modules'] = len(records)
        certificate['module_records_sha256'] = {name: digest(output / 'modules' / (name + '.json')) for name in records}
        if source_hashes(project) != hashes:
            raise ValueError('Production sources or locks changed during the build')
        if verify_packages(project, package_path) != certificate['packages']:
            raise ValueError('Public package sources changed during the build')
        certificate['status'] = 'PASS'
    except (Exception, KeyboardInterrupt) as error:
        certificate['errors'].append(f'{type(error).__name__}: {error}')
    certificate['seconds'] = round(time.monotonic() - start, 6)
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    certificate['largest_child_maxrss_bytes'] = int(usage.ru_maxrss * (1 if sys.platform == 'darwin' else 1024))
    certificate['memory_measurement'] = 'getrusage(RUSAGE_CHILDREN).ru_maxrss: largest child high-water mark, not simultaneous aggregate memory'
    certificate['finished_utc'] = datetime.now(timezone.utc).isoformat()
    write_json(output / 'build-certificate.json', certificate)
    return certificate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project', type=Path, default=ROOT)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--packages', type=Path, help='Preloaded directory containing the nine matching public package checkouts/caches')
    parser.add_argument('--workers', type=int, choices=range(1, 65), default=2)
    args = parser.parse_args()
    try:
        result = build(args.project, args.output, args.workers, args.packages)
    except Exception as error:
        parser.exit(1, str(error) + '\n')
    print(json.dumps({k: result[k] for k in ('status', 'seconds', 'errors')}, indent=2), flush=True)
    return 0 if result['status'] == 'PASS' else 1


if __name__ == '__main__':
    sys.exit(main())

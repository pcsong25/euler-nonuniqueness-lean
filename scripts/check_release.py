#!/usr/bin/env python3
"""Check release-source receipts and documentation without Lean or dependency caches.

This is an integrity check, not a semantic or kernel certificate. Deliberately
rewriting both source receipts and this checker is outside its trust boundary;
review the Git diff and retained frozen-source fingerprints as well.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import sys
import tomllib
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from trust_scan import code_only
from declaration_inventory import declarations

FROZEN = 'be1e0bd72a02c235be7976cf669f308792eea52a'
TOOLCHAIN = 'leanprover/lean4:v4.33.0'
LOCK_HASHES = {
    'lean-toolchain': '302cd63c54178885b89e669f33b38f12f4dd7ae7e5cac537b3203e3768d8fb2b',
    'lakefile.toml': '5c32c3e4568775b35d7ba538e1a90107efd948c68da36652cdce29702345d267',
    'lake-manifest.json': '23f2da0f937dbca608a9c5dd1cc960bbc37b4cdac2a969d57a7f655132d8cf79',
}
# Unchanged public plastexdepgraph 0.0.5 runtimes contain a virtual home directory
# or upstream build paths. See docs/CI.md for source and byte evidence.
PUBLIC_RUNTIME_ASSETS = {
    'js/hpcc.min.js': '5b89eaba7e26acaf24e50279dde60ef33a1833e037ea18dd3b465ba49456c369',
    'js/graphvizlib.wasm': 'd0b94b72100d77383de7e2f2afc344c3f613d1cd453e9cbf264759d7d2c62d86',
}
PERSONAL_PATH = re.compile(r"/(?:Users|Volumes|home)/[^/\s\"'<>()[\]{},;:]+(?:/[^\s\"'<>()[\]{},;:]*)?")
IMPORT = re.compile(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([^\n]+)', re.M)


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def included_file(project, relative):
    """Resolve an included relative file, rejecting symlinks at every component."""
    name = PurePosixPath(relative)
    if not relative or name.is_absolute() or '..' in name.parts or '\\' in relative:
        raise ValueError('Unsafe relative release path: ' + relative)
    target = Path(project)
    for part in name.parts:
        target = target / part
        if target.is_symlink():
            raise ValueError('Source symlink is forbidden: ' + relative)
    if not target.is_file():
        raise ValueError('Missing included file: ' + relative)
    return target


def load_json(project, relative):
    return json.loads(included_file(project, relative).read_text())


def check_source_receipts(project, manifest, inventory):
    """Cross-check actual files against two independently recorded receipts."""
    receipts = {}
    for row in manifest['files']:
        name = row['path']
        if name in receipts:
            raise ValueError('Duplicate source receipt: ' + name)
        target = included_file(project, name)
        if digest(target) != row['export_sha256']:
            raise ValueError('Source hash mismatch: ' + name)
        receipts[name] = row
    sources = {}
    for row in inventory['source_files']:
        if row['owner'] != 'project':
            continue
        name = row['path']
        if name in sources:
            raise ValueError('Duplicate project source in inventory: ' + name)
        if name not in receipts:
            raise ValueError('Source inventory has no independent receipt: ' + name)
        receipt = receipts[name]
        if any(row[key] != receipt[key] for key in ['original_sha256', 'export_sha256']):
            raise ValueError('Independent source receipts disagree: ' + name)
        if digest(included_file(project, name)) != row['export_sha256']:
            raise ValueError('Source inventory hash mismatch: ' + name)
        sources[name] = row
    actual = {'EulerLean.lean'} | {str(p.relative_to(project))
                                 for p in (Path(project) / 'EulerLean').rglob('*.lean')}
    if actual - receipts.keys():
        raise ValueError('Production source missing from manifest: ' + ', '.join(sorted(actual - receipts.keys())))
    return len(sources)


def imports(source):
    return sorted({m for group in IMPORT.findall(code_only(source)) for m in group.split()})


def local_import_graph(project):
    graph, pending = {}, ['EulerLean']
    while pending:
        module = pending.pop()
        if module in graph:
            continue
        path = module.replace('.', '/') + '.lean'
        deps = imports(included_file(project, path).read_text())
        if any(d == 'Scratch' or d.startswith('Scratch.') for d in deps):
            raise ValueError('Production import from Scratch: ' + module)
        if any('/' in d or d == 'PDE' or d.startswith('PDE.') for d in deps):
            raise ValueError('External private/filesystem source import: ' + module)
        graph[module] = {d for d in deps if d == 'EulerLean' or d.startswith('EulerLean.')}
        pending.extend(graph[module] - graph.keys())
    remaining = {m: set(ds) for m, ds in graph.items()}
    while remaining:
        ready = {m for m, deps in remaining.items() if not deps}
        if not ready:
            raise ValueError('Cycle in local source imports')
        remaining = {m: deps - ready for m, deps in remaining.items() if m not in ready}
    return graph


def check_locks(project):
    for path, expected in LOCK_HASHES.items():
        if digest(included_file(project, path)) != expected:
            raise ValueError('Frozen dependency lock fingerprint changed: ' + path)
    if included_file(project, 'lean-toolchain').read_text().strip() != TOOLCHAIN:
        raise ValueError('Pinned Lean toolchain changed')
    lake = tomllib.loads(included_file(project, 'lakefile.toml').read_text())
    manifest = load_json(project, 'lake-manifest.json')
    if len(lake['require']) != 1 or lake['require'][0]['name'] != 'mathlib':
        raise ValueError('The only direct dependency must be pinned public mathlib')
    packages = manifest['packages']
    if len(packages) != 9 or len({p['name'] for p in packages}) != 9:
        raise ValueError('Exactly nine public package pins are required')
    for pkg in packages:
        if pkg['type'] != 'git' or not pkg['url'].startswith('https://github.com/') or not re.fullmatch(r'[0-9a-f]{40}', pkg['rev']):
            raise ValueError('Nonpublic or unpinned dependency: ' + pkg['name'])
    return packages


def check_markdown_links(project, documents):
    project = Path(project).resolve()
    checked = 0
    for source in documents:
        source = Path(source).resolve()
        for destination in re.findall(r'\[[^\]]*\]\(([^)]+)\)', source.read_text()):
            destination = destination.strip().split(' "', 1)[0].strip('<>')
            parsed = urlsplit(destination)
            if parsed.scheme or not parsed.path:
                continue
            path = re.sub(r':\d+$', '', unquote(parsed.path))
            if path.startswith('/'):
                raise ValueError('Absolute local document link: ' + str(source.relative_to(project)))
            target = (source.parent / path).resolve()
            if not target.is_relative_to(project) or not target.exists():
                raise ValueError('Broken local document link in ' + str(source.relative_to(project)) + ': ' + path)
            checked += 1
    return checked


def hosted_artifact_prefixes(environment):
    """Allow only the default hosted Linux workspace and public Lean/cache roots."""
    if (environment.get('GITHUB_ACTIONS') != 'true' or
            environment.get('RUNNER_ENVIRONMENT') != 'github-hosted' or
            environment.get('RUNNER_OS') != 'Linux'):
        return ()
    repository = environment.get('GITHUB_REPOSITORY', '').split('/')
    if (len(repository) != 2 or
            any(not re.fullmatch(r'[A-Za-z0-9_.-]+', part) or part in ('.', '..') for part in repository)):
        return ()
    workspace = PurePosixPath('/home/runner/work') / repository[1] / repository[1]
    if environment.get('GITHUB_WORKSPACE') != str(workspace):
        return ()
    toolchain = TOOLCHAIN.replace('/', '--').replace(':', '---')
    return (workspace, PurePosixPath('/home/runner/.elan/toolchains') / toolchain,
            PurePosixPath('/home/runner/.cache/mathlib'))


def check_artifacts(directory):
    """Reject personal checkout paths before uploading evidence; never edit logs."""
    directory = Path(directory)
    if not directory.is_dir():
        raise ValueError('Missing artifact directory')
    allowed = hosted_artifact_prefixes(os.environ)
    count = 0
    for path in directory.rglob('*'):
        if path.is_symlink():
            raise ValueError('Artifact symlink is forbidden: ' + str(path.relative_to(directory)))
        if path.is_file():
            if '.git' in path.relative_to(directory).parts:
                raise ValueError('Git metadata cannot be uploaded as evidence')
            relative = path.relative_to(directory).as_posix()
            content = path.read_bytes()
            expected_public = PUBLIC_RUNTIME_ASSETS.get(relative)
            if expected_public is not None:
                if hashlib.sha256(content).hexdigest() != expected_public:
                    raise ValueError('Public runtime asset fingerprint mismatch: ' + relative)
            else:
                for match in PERSONAL_PATH.finditer(content.decode('utf-8', errors='ignore')):
                    candidate = PurePosixPath(match.group())
                    if '..' in candidate.parts or not any(candidate.is_relative_to(prefix) for prefix in allowed):
                        raise ValueError('Personal absolute path in artifact: ' + relative)
            count += 1
    return count


def check_tree_boundary(project):
    """Check the export, excluding operational caches and generated evidence."""
    project = Path(project)
    ignored = {'.git', '.lake', '.venv', '__pycache__'}
    for folder, directories, files in os.walk(project, followlinks=False):
        relative = Path(folder).relative_to(project)
        retained = []
        for name in directories:
            path = relative / name
            if name in ignored or path.as_posix() in {'blueprint/web', 'blueprint/print', 'certificates/runs'}:
                continue
            if (project / path).is_symlink():
                raise ValueError('Release directory symlink: ' + path.as_posix())
            retained.append(name)
        directories[:] = retained
        for name in files:
            path = relative / name
            if (project / path).is_symlink():
                raise ValueError('Release file symlink: ' + path.as_posix())


def check_result_map(project, mapping, inventory):
    if mapping['source_revision'] != FROZEN or len(mapping['results']) != 36:
        raise ValueError('Result map must identify the frozen 36 manuscript results')
    table = included_file(project, 'docs/ALL_36_RESULTS.md').read_text()
    labels = [r['label'] for r in mapping['results']]
    if len(set(labels)) != 36:
        raise ValueError('Duplicate result labels')
    count, union, declarations_by_path = 0, set(), {}
    inventory_paths = {e['path'] for e in inventory['source_files'] if e['owner'] == 'project'}
    for result in mapping['results']:
        rows = [line for line in table.splitlines() if line.startswith('|') and
                line.split('|')[1].strip().strip('`') == result['label'] + ' / ' + str(result['pdf_page'])]
        if len(rows) != 1:
            raise ValueError('Missing or repeated manuscript table row: ' + result['label'])
        for declaration in result['declarations']:
            path, name = declaration['path'], declaration['name']
            source = included_file(project, path)
            if path not in inventory_paths:
                raise ValueError('Mapped source absent from import inventory: ' + path)
            if path not in declarations_by_path:
                declarations_by_path[path] = {d['name'] for d in declarations(source)}
            if name not in declarations_by_path[path]:
                raise ValueError('Mapped declaration is not owned by claimed source: ' + name)
            if name not in rows[0]:
                raise ValueError('Manuscript table omits mapped declaration: ' + name)
            count += 1
        paths = result['local_source_import_closure']
        if len(set(paths)) != result['local_source_import_closure_count'] or not set(paths) <= inventory_paths:
            raise ValueError('Incorrect result source closure: ' + result['label'])
        union.update(paths)
    if count != 50 or mapping['declaration_count'] != count or len(union) != 2562:
        raise ValueError('Result map declaration/closure counts differ from frozen mapping')
    return count


def validate_release(project):
    project = Path(project).resolve()
    check_tree_boundary(project)
    packages = check_locks(project)
    manifest = load_json(project, 'certificates/SOURCE_MANIFEST.json')
    inventory = load_json(project, 'reports/SOURCE_IMPORT_INVENTORY.json')
    if manifest['original_certified_revision'] != FROZEN or inventory['source_revision'] != FROZEN:
        raise ValueError('Source receipts identify a different frozen revision')
    local_count = check_source_receipts(project, manifest, inventory)
    graph = local_import_graph(project)
    local = {e['module']: e for e in inventory['source_files'] if e['owner'] == 'project'}
    if local_count != 2744 or set(graph) != local.keys():
        raise ValueError('Aggregate source closure differs from 2744-file frozen inventory')
    all_modules = {e['module']: e for e in inventory['source_files']}
    if len(all_modules) != 8120:
        raise ValueError('Incomplete public/compiler source inventory')
    for module, entry in all_modules.items():
        deps = set(entry['explicit_imports']) | ({'Init'} if entry.get('implicit_init_import') else set())
        if not deps <= all_modules.keys():
            raise ValueError('Missing transitive import inventory source: ' + module)
        if entry['owner'] == 'project' and imports(included_file(project, entry['path']).read_text()) != entry['explicit_imports']:
            raise ValueError('Source imports disagree with inventory: ' + module)
    inventory_packages = {p['name']: p for p in inventory['public_packages']}
    if any(p['rev'] != inventory_packages[p['name']]['revision'] or p['url'] != inventory_packages[p['name']]['url'] for p in packages):
        raise ValueError('Public pins disagree between source inventory and Lake manifest')
    notice = included_file(project, 'NOTICE').read_text()
    credited = inventory['private_source_origin']['credited_modules']
    if len(credited) != 46 or any(c['path'] not in notice or c['module'] not in local for c in credited):
        raise ValueError('Missing incorporated source/NOTICE attribution')
    provenance = load_json(project, 'reports/provenance/INDEX.json')
    for entry in provenance['manifests']:
        if digest(included_file(project, entry['export_path'])) != entry['export_sha256']:
            raise ValueError('Historical provenance fingerprint mismatch: ' + entry['export_path'])
    if digest(included_file(project, 'LICENSE')) != digest(included_file(project, 'LICENSES/LeanPDE-Apache-2.0.txt')):
        raise ValueError('Root Apache license differs from retained license')
    mapped = check_result_map(project, load_json(project, 'reports/RESULT_MAP.json'), inventory)
    documents = [included_file(project, 'README.md'), *sorted((project / 'docs').glob('*.md')),
                 included_file(project, 'reports/PRIVATE_LIBRARY_INDEPENDENCE.md'),
                 included_file(project, 'reports/provenance/README.md')]
    for path in [*documents, project / 'NOTICE', project / 'CITATION.cff',
                 project / 'certificates/SOURCE_MANIFEST.json',
                 project / 'reports/SOURCE_IMPORT_INVENTORY.json',
                 *sorted((project / 'EulerLean').rglob('*.lean')),
                 *sorted((project / 'reports/provenance').glob('*.json'))]:
        if path.is_symlink():
            raise ValueError('Release source/document symlink: ' + str(path.relative_to(project)))
        if PERSONAL_PATH.search(path.read_text()):
            raise ValueError('Personal absolute path in release file: ' + str(path.relative_to(project)))
    links = check_markdown_links(project, documents)
    kernel = project / 'certificates/KERNEL_CERTIFICATE.json'
    kernel_status = json.loads(kernel.read_text()).get('status', 'unrecorded') if kernel.is_file() else 'pending'
    return {'status': 'PASS', 'scope': 'source receipts, public locks, attribution, source/result mapping and local document links only',
            'source_revision': FROZEN, 'frozen_local_modules': local_count, 'full_source_inventory_modules': len(all_modules),
            'public_packages': len(packages), 'manuscript_results': 36, 'mapped_declarations': mapped,
            'credited_modules': len(credited), 'local_document_links': links,
            'kernel_certificate_status': kernel_status, 'semantic_completion': 'Not certified by this static checker'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project', type=Path, default=ROOT)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check-artifacts', type=Path, help='Scan generated upload evidence only; do not edit it')
    args = parser.parse_args()
    try:
        result = ({'status': 'PASS', 'scope': 'artifact privacy scan',
                   'files': check_artifacts(args.check_artifacts)} if args.check_artifacts else validate_release(args.project))
        code = 0
    except (ValueError, KeyError, OSError, TypeError) as error:
        result = {'status': 'FAIL', 'error': str(error)}
        code = 1
    result['checked_utc'] = datetime.now(timezone.utc).isoformat()
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))
    return code


if __name__ == '__main__':
    raise SystemExit(main())

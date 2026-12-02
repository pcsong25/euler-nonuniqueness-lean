#!/usr/bin/env python3
"""Verify observed build, types, transitive bodies, fresh kernel replays and negative controls."""
import argparse
from collections import Counter
from datetime import datetime, timezone
import csv
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import resource
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import release_build as build_tools
from declaration_inventory import aggregate_inventory

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
RELEASE_ROOTS = {
    'EulerLean.Euler.theorem12': 'theorem12',
    'EulerLean.Euler.definition11_iff_distribution_momentum': 'definition11',
    'EulerLean.Patch.proposition_4_6': 'proposition46',
    'EulerLean.Patch.Proposition46.realize': 'realize46',
}
FRESH_KERNEL_MODULE = 'EulerLean'
KERNEL_MODULES = ('EulerLean.Euler.Theorem12Actual', 'EulerLean.Euler.Definition11Distribution',
                  'EulerLean.Patch.Proposition46')
AXIOM_ROW = re.compile(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", re.M)
FREE_ROW = re.compile(r"^'([^']+)' does not depend on any axioms", re.M)
CANONICAL_AUDIT_SOURCE = 'Scratch/FinalTheoremDependencyAudit.lean'


SEMANTIC_PREDICATES = (
    'EulerLean.perp', 'EulerLean.kernel',
    'EulerLean.Flow.IsAEMeasurePreservingInverse', 'EulerLean.Flow.IsInvertibleRegularLagrangianFlow',
    'EulerLean.Flow.ExactTransport', 'EulerLean.Euler.StrongLpPath', 'EulerLean.Euler.IsCanonicalVelocity',
    'EulerLean.Euler.LagrangianEulerEvolution', 'EulerLean.Euler.StrongLocalL2Path',
    'EulerLean.Euler.ConservesInitiallyFiniteNorms', 'EulerLean.Euler.ConservesCasimirs',
    'EulerLean.Euler.IsRenormalization', 'EulerLean.Euler.IsInitialTransportTest',
    'EulerLean.Euler.transportDensity', 'EulerLean.Euler.HasWeakTransportWithInitial',
    'EulerLean.Euler.HasRenormalizedTransport', 'EulerLean.Euler.Theorem12EvolutionConclusions',
    'EulerLean.Euler.HasPositiveSignedGap', 'EulerLean.Euler.Theorem12Target',
    'EulerLean.WeakEquation.spacetimeSlab', 'EulerLean.WeakEquation.spacetimeVolume',
    'EulerLean.WeakEquation.IsInteriorTest', 'EulerLean.WeakEquation.timeTestDerivative',
    'EulerLean.WeakEquation.spatialTestDerivative', 'EulerLean.WeakEquation.spatialTestDivergence',
    'EulerLean.WeakEquation.momentumDensity', 'EulerLean.WeakEquation.divergenceDensity',
    'EulerLean.WeakEquation.LocalEulerIntegrability', 'EulerLean.WeakEquation.HasWeakEulerMomentum',
    'EulerLean.WeakEquation.IsWeaklyDivergenceFree', 'EulerLean.WeakEquation.IsWeakEuler',
    'EulerLean.Euler.DistributionPressureSource.slab',
    'EulerLean.Euler.DistributionPressureSource.divergenceTest',
    'EulerLean.Euler.DistributionPressureSource.regularPressure',
    'EulerLean.Euler.DistributionPressureSource.HasMomentum',
    'EulerLean.Patch.BootstrapFinitePair.Pair', 'EulerLean.Patch.BootstrapFinitePair.tags',
    'EulerLean.Patch.BootstrapFinitePair.Prepared', 'EulerLean.Patch.Definition41.Regime',
    'EulerLean.Patch.Proposition46.AtScale', 'EulerLean.Patch.BootstrapContinuationOnScale.Result',
    'EulerLean.Patch.BootstrapOriginalRegimeAtContact.SignedContacts',
    'EulerLean.Patch.BootstrapSingleStepAdmission.Admitted',
    'EulerLean.Patch.BootstrapSeparateStageDeadlines.Positive',
    'EulerLean.Patch.BootstrapSeparateStageDeadlines.Both',
    'EulerLean.Patch.BootstrapFiniteStepContinuation.StepResult',
    'EulerLean.Patch.BootstrapSectionTimes.hits', 'EulerLean.Patch.BootstrapSectionTimes.first',
    'EulerLean.Patch.BootstrapSectionTimes.sections', 'EulerLean.Patch.BootstrapSectionTimes.positive',
    'EulerLean.Patch.BootstrapSectionTimes.outgoing',
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def parse_axioms(output):
    rows = {}
    for name, text in AXIOM_ROW.findall(output):
        require(name not in rows, f'Duplicate axiom evidence for {name}')
        axioms = {part.strip() for part in text.split(',') if part.strip()}
        require(axioms <= ALLOWED, f'Unapproved axioms for {name}: {sorted(axioms - ALLOWED)}')
        rows[name] = axioms
    for name in FREE_ROW.findall(output):
        require(name not in rows, f'Duplicate axiom evidence for {name}')
        rows[name] = set()
    return rows


def require_release_axioms(rows):
    for name in RELEASE_ROOTS:
        require(name in rows, f'Missing axiom evidence for {name}')
        require(rows[name] == ALLOWED, f'The release root must have the exact three standard axioms: {name}')


def result_declarations(mapping):
    rows = mapping.get('results', [])
    require(mapping.get('result_count') == 36 and len(rows) == 36, 'Exactly 36 manuscript results are required')
    require(len({r['label'] for r in rows}) == 36, 'Duplicate manuscript result labels')
    names = []
    for row in rows:
        require(bool(row.get('declarations')), f'Missing declaration for {row["label"]}')
        for entry in row['declarations']:
            name = entry['name']
            require(bool(re.fullmatch(r"EulerLean\.[\w'.]+", name)), f'Invalid declaration name {name}')
            names.append(name)
    require(len(names) == len(set(names)), 'Duplicate named declaration mapping')
    return names


def negative_type_passed(record, output):
    return record['exit'] != 0 and 'type mismatch' in output.lower()


def fresh_replays_complete(records):
    observed = [record for record in records if record.get('module') == FRESH_KERNEL_MODULE and record.get('fresh_imports')]
    return len(observed) == 1 and observed[0].get('exit') == 0


def validate_module_command(project, name, command):
    relative = name.replace('.', '/')
    source = project / (relative + '.lean')
    target = project / '.lake/build/lib/lean' / (relative + '.olean')
    expected = ['lake', 'env', 'lean', '-j1', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
                '-R', str(project), '-o', str(target), str(source)]
    require(command == expected, f'Unexpected module build command source/output/options for {name}')


def validate_record_parts(target, record, source=None):
    actual = build_tools.hash_object_parts(target)
    require(actual.get('main') == record.get('object_sha256'), f'Changed/missing main kernel object part: {target.name}')
    require(set(actual) in ({'main'}, {'main', 'server', 'private'}), f'Incomplete kernel object parts: {target.name}')
    source_is_module = source is not None and build_tools.uses_module_header(Path(source).read_text())
    if source_is_module:
        require(len(actual) == 3, f'Missing required split kernel object parts for module source: {target.name}')
    if 'object_parts_sha256' not in record:
        return 'legacy-main-only'
    require(record['object_parts_sha256'] == actual, f'Changed/missing compiled kernel object part: {target.name}')
    if record.get('object_format_expected') == 'module-split':
        require(len(actual) == 3, f'Missing required split kernel object parts: {target.name}')
    return 'all-emitted-parts'


def kernel_input_roots(project, packages, toolchain_prefix):
    roots = {'project': project / '.lake/build/lib/lean', 'toolchain': toolchain_prefix / 'lib/lean'}
    roots.update({'package:' + name: project / '.lake/packages' / name / '.lake/build/lib/lean' for name in packages})
    return roots


def snapshot_kernel_inputs(roots):
    """Hash the complete object trees, a superset of imported proof-body inputs."""
    files, sizes, owners = {}, {}, {}
    for owner, value in sorted(roots.items()):
        root = Path(value).resolve()
        owners[owner] = 0
        if not root.is_dir():
            if owner in ('project', 'toolchain'):
                raise ValueError('Missing kernel object root for ' + owner)
            continue
        for directory, children, names in os.walk(root, followlinks=False):
            base = Path(directory)
            for name in children:
                require(not (base / name).is_symlink(), 'Kernel object subdirectory symlink is forbidden for ' + owner)
            for name in sorted(names):
                if not (name.endswith('.olean') or name.endswith('.olean.server') or name.endswith('.olean.private')):
                    continue
                path = base / name
                require(not path.is_symlink(), 'Kernel object part symlink is forbidden for ' + owner)
                relative = path.relative_to(root).as_posix()
                key = owner + '::' + relative
                files[key] = build_tools.digest(path)
                sizes[key] = path.stat().st_size
                owners[owner] += 1
    # Split format always has all three parts in the pinned compiler. A lone
    # legacy .olean is valid; orphan/missing companion parts are never accepted.
    for key in files:
        if key.endswith('.olean.server') or key.endswith('.olean.private'):
            main = key.rsplit('.', 1)[0]
            require(main in files and main + '.server' in files and main + '.private' in files,
                    'Incomplete split kernel object parts for ' + main)
    return {'schema_version': 1,
            'scope': 'All .olean/.olean.server/.olean.private files under project, all nine pinned public package caches and pinned toolchain lib/lean; a superset of imported kernel proof-body inputs',
            'owners': owners, 'files': files, 'bytes': sum(sizes.values()), 'file_count': len(files)}


def require_unchanged_kernel_inputs(before, after):
    require(before['files'] == after['files'] and before['owners'] == after['owners'],
            'Kernel object part set/content changed between the before/after verification snapshots')


def validate_build(project, path):
    data = json.loads(path.read_text())
    require(data.get('status') == 'PASS', 'A successful fresh project-source build is required')
    require(data.get('source_sha256') == build_tools.source_hashes(project), 'Build source/configuration hashes differ')
    graph = build_tools.dependency_graph(project)
    require(data.get('compiled_modules') == len(graph) == data.get('modules'), 'Incomplete build module count')
    stamps = data.get('module_records_sha256', {})
    require(set(stamps) == set(graph), 'Build stamps do not cover the whole aggregate graph')
    receipt_kinds = Counter()
    for name, expected in stamps.items():
        stamp = path.parent / 'modules' / (name + '.json')
        require(stamp.is_file() and build_tools.digest(stamp) == expected, f'Changed/missing build stamp for {name}')
        record = json.loads(stamp.read_text())
        log = path.parent / 'modules' / (name + '.log')
        object_path = project / '.lake/build/lib/lean' / (name.replace('.', '/') + '.olean')
        source = project / (name.replace('.', '/') + '.lean')
        require(record['exit'] == 0 and record['log_sha256'] == build_tools.digest(log), f'Failed or changed build log for {name}')
        receipt_kinds[validate_record_parts(object_path, record, source=source)] += 1
        require(record['source_sha256'] == build_tools.digest(source), f'Changed source for {name}')
        validate_module_command(project, name, record['command'])
    require(data['packages'] == build_tools.verify_packages(project, project / '.lake/packages'), 'Pinned public package sources differ')
    data['validated_project_compile_receipt_coverage'] = {
        'all_emitted_parts_modules': receipt_kinds['all-emitted-parts'],
        'legacy_main_only_modules': receipt_kinds['legacy-main-only'],
        'qualification': 'New receipts bind every emitted project kernel object part immediately after compilation. Legacy receipts bind only main .olean bytes; split-part hashes first captured at verification are not retrospective compilation receipts.'}
    return data


def lean_command(project, source):
    root = '.' if source.is_relative_to(project) else os.path.relpath(source.parent, project)
    return ['lake', 'env', 'lean', '-j1', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
            '-R', root, os.path.relpath(source, project)]


def encode_record_paths(value, project, output):
    """Encode path prefixes explicitly; recorded hashes still refer to original bytes."""
    if isinstance(value, dict):
        return {key: encode_record_paths(item, project, output) for key, item in value.items()}
    if isinstance(value, list):
        return [encode_record_paths(item, project, output) for item in value]
    if isinstance(value, str):
        for path, token in sorted([(str(project), '$PROJECT'), (str(output), '$EVIDENCE')],
                                  key=lambda pair: len(pair[0]), reverse=True):
            if value == path or value.startswith(path + '/'):
                return token + value[len(path):]
    return value


def audit_source(groups, inventory_dir, prelude=''):
    """Generate executable Lean audit code; every stored proof/opaque value is traversed."""
    group_terms = []
    for label, names in groups.items():
        require(bool(re.fullmatch(r'[A-Za-z0-9_-]+', label)), 'Invalid inventory label')
        require(all(re.fullmatch(r"[\w'.]+", n) for n in names), 'Invalid Lean declaration name')
        group_terms.append('(' + json.dumps(label) + ', #[' + ', '.join('``' + n for n in names) + '])')
    directory = json.dumps(str(inventory_dir), ensure_ascii=False)
    return '''import EulerLean
import Lean.Util.CollectAxioms

''' + prelude + '''
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let groups : Array (String × Array Name) := #[\n    ''' + ',\n    '.join(group_terms) + ''']
  for (label, roots) in groups do
    let mut pending := roots
    let mut visited : Std.HashSet Name := {}
    for root in roots do visited := visited.insert root
    let mut rows : Array String := #[]
    let mut axioms : Array Name := #[]
    while !pending.isEmpty do
      let name := pending.back!
      pending := pending.pop
      let some info := env.checked.get.find? name | throwError "Missing checked declaration {name}"
      if info.isUnsafe || info.isPartial then throwError "Unsafe or partial dependency {name}"
      let body := info.value? true
      if info.type.hasMVar || info.type.hasFVar || body.any (fun value => value.hasMVar || value.hasFVar) then
        throwError "Open type or body {name}"
      let mut children := info.type.getUsedConstants
      if let some value := body then children := children ++ value.getUsedConstants
      let kind ← match info with
        | .axiomInfo _ => do
          unless allowed.contains name do throwError "Unapproved axiom {name}"
          axioms := axioms.push name
          pure "axiom"
        | .thmInfo _ => pure "theorem"
        | .defnInfo _ => pure "definition"
        | .opaqueInfo _ => do
          unless body.isSome do throwError "Missing opaque body {name}"
          pure "opaque-with-value"
        | .quotInfo _ => pure "quotient"
        | .ctorInfo _ => pure "constructor"
        | .inductInfo value => do
          children := children ++ value.ctors.toArray
          pure "inductive"
        | .recInfo value => do
          for rule in value.rules do children := children.push rule.ctor ++ rule.rhs.getUsedConstants
          pure "recursor"
      let some index := env.getModuleIdxFor? name | throwError "Missing defining module {name}"
      let moduleName := env.header.moduleNames[index.toNat]!
      rows := rows.push (moduleName.toString ++ "\\t" ++ kind ++ "\\t" ++ name.toString)
      for child in children do
        unless visited.contains child do
          visited := visited.insert child
          pending := pending.push child
    let mut compilerAxioms : Std.HashSet Name := {}
    for root in roots do
      for axiomName in (← collectAxioms root) do compilerAxioms := compilerAxioms.insert axiomName
    unless axioms.qsort Name.lt == compilerAxioms.toArray.qsort Name.lt do
      throwError "Body traversal and compiler axioms differ for {label}"
    IO.FS.writeFile (''' + directory + ''' ++ "/" ++ label ++ ".tsv")
      ("module\\tkind\\tdeclaration\\n" ++ String.intercalate "\\n" (rows.qsort (· < ·)).toList ++ "\\n")
    logInfo m!"RELEASE_CLOSURE {label}: {visited.size} declarations, axioms {axioms.qsort Name.lt}"
'''


def inventory_rows(data):
    reader = csv.DictReader(io.StringIO(data.decode('utf-8')), delimiter='\t')
    require(reader.fieldnames == ['module', 'kind', 'declaration'], 'Invalid closure inventory columns')
    rows = list(reader)
    require(rows and all(set(row) == {'module', 'kind', 'declaration'} and
                        all(isinstance(value, str) and value for value in row.values()) for row in rows),
            'Invalid or empty closure inventory')
    require(len(rows) == len({r['declaration'] for r in rows}), 'Duplicate closure declarations')
    require(not any(r['module'] == 'Scratch' or r['module'].startswith('Scratch.') for r in rows),
            'Scratch reached from production')
    return rows


def validate_inventory_comparison(canonical_data, comparison):
    """Reconstruct the aggregate inventory from every recorded ownership change.

    This checks receipt consistency, not equality of proof expressions. The
    canonical byte equality and the executed body/kernel audits remain separate.
    """
    rows = {row['declaration']: row for row in inventory_rows(canonical_data)}
    require(comparison.get('canonical_sha256') == hashlib.sha256(canonical_data).hexdigest(),
            'Canonical inventory comparison fingerprint differs')
    require(comparison.get('names_and_kinds_identical') is True and
            comparison.get('declarations') == len(rows), 'Aggregate declaration names/kinds differ')
    changes = comparison.get('owner_changes')
    require(isinstance(changes, list) and comparison.get('owner_change_count') == len(changes),
            'Incomplete module relocation receipt')
    seen = set()
    for change in changes:
        require(isinstance(change, dict) and set(change) == {
            'declaration', 'kind', 'canonical_module', 'aggregate_module'}, 'Invalid module relocation row')
        name = change['declaration']
        require(isinstance(name, str) and name in rows and name not in seen, 'Unknown or duplicate module relocation')
        seen.add(name)
        row = rows[name]
        require(row['kind'] == change['kind'] and row['module'] == change['canonical_module'],
                'Canonical owner/kind differs in module relocation')
        module = change['aggregate_module']
        require(isinstance(module, str) and module and not any(c in module for c in '\t\r\n') and
                module != row['module'] and module != 'Scratch' and not module.startswith('Scratch.'),
                'Invalid aggregate module relocation')
        row['module'] = module
    serialized = ('module\tkind\tdeclaration\n' + '\n'.join(sorted(
        '\t'.join(row[key] for key in ('module', 'kind', 'declaration')) for row in rows.values())) + '\n').encode()
    require(comparison.get('aggregate_sha256') == hashlib.sha256(serialized).hexdigest(),
            'Aggregate fingerprint cannot be reconstructed from the complete module relocation receipt')


def compare_theorem_inventories(canonical_path, aggregate_path, historical_path):
    canonical_data = canonical_path.read_bytes()
    reviewed = gzip.decompress(historical_path.read_bytes())
    require(canonical_data == reviewed, 'Canonical theorem inventory differs byte-for-byte from reviewed inventory')
    canonical = {r['declaration']: r for r in inventory_rows(canonical_data)}
    aggregate_data = aggregate_path.read_bytes()
    aggregate = {r['declaration']: r for r in inventory_rows(aggregate_data)}
    require({n: r['kind'] for n, r in canonical.items()} == {n: r['kind'] for n, r in aggregate.items()},
            'Aggregate theorem declaration names/kinds differ from canonical inventory')
    changes = [{'declaration': name, 'kind': canonical[name]['kind'],
                'canonical_module': canonical[name]['module'], 'aggregate_module': aggregate[name]['module']}
               for name in sorted(canonical) if canonical[name]['module'] != aggregate[name]['module']]
    result = {'canonical_sha256': hashlib.sha256(canonical_data).hexdigest(),
              'reviewed_decompressed_sha256': hashlib.sha256(reviewed).hexdigest(),
              'reviewed_gzip_sha256': build_tools.digest(historical_path),
              'aggregate_sha256': hashlib.sha256(aggregate_data).hexdigest(),
              'names_and_kinds_identical': True, 'declarations': len(canonical),
              'owner_change_count': len(changes), 'owner_changes': changes,
              'qualification': 'Module ownership is recorded for each import context. No proof-expression identity claim follows from this comparison.'}
    validate_inventory_comparison(canonical_data, result)
    return result


def inventory_summary(path):
    rows = inventory_rows(path.read_bytes())
    axes = {r['declaration'] for r in rows if r['kind'] == 'axiom'}
    require(axes <= ALLOWED, f'Unapproved inventory axioms {path}')
    return {'declarations': len(rows), 'modules': len({r['module'] for r in rows}),
            'project_modules': len({r['module'] for r in rows if r['module'].startswith('EulerLean.')}),
            'kinds': dict(Counter(r['kind'] for r in rows)), 'axioms': sorted(axes),
            'sha256': build_tools.digest(path), 'path': str(path)}


def verify(project, build_path, output, result_map=None, kernel_mode='named'):
    project, build_path, output = Path(project).resolve(), Path(build_path).resolve(), Path(output).resolve()
    require(kernel_mode in ('named', 'fresh'), 'Kernel mode must be named or fresh')
    if output.exists() and any(output.iterdir()):
        raise ValueError('Verification evidence output must be new or empty')
    output.mkdir(parents=True, exist_ok=True)
    certificate = {'status': 'PARTIAL', 'scope': 'Observed kernel/trust checks; independent mathematical semantic review remains separate',
                   'started_utc': datetime.now(timezone.utc).isoformat(), 'machine': build_tools.machine_info(),
                   'commands': [], 'kernel_replays': [], 'negative_controls': {}, 'errors': [],
                   'kernel_replay_mode': kernel_mode, 'imported_body_replay_requested': kernel_mode == 'fresh',
                   'imported_bodies_independently_replayed': False,
                   'record_path_encoding': '$PROJECT and $EVIDENCE replace absolute directory prefixes; log hashes cover original unchanged bytes'}
    started = time.monotonic()
    before_snapshot = input_roots = None

    def run(label, command, expected_success=True):
        log = output / (label + '.log')
        record = build_tools.command_record(command, project, log, label=label)
        certificate['commands'].append(encode_record_paths(record, project, output))
        text = log.read_text()
        if expected_success:
            require(record['exit'] == 0, f'Failed {label} (exit {record["exit"]}); see {log}')
        return record, text

    try:
        build = validate_build(project, build_path)
        certificate.update({'build_certificate_sha256': build_tools.digest(build_path),
                            'build_source_commit': build['source_commit'],
                            'verification_source_commit': build_tools.git(project, 'rev-parse', 'HEAD'),
                            'verifier_sha256': build_tools.digest(__file__), 'packages': build['packages'],
                            'lean_toolchain': build['lean_toolchain'], 'compiled_modules': build['compiled_modules']})
        certificate['project_compile_receipt_coverage'] = build['validated_project_compile_receipt_coverage']
        certificate['audit_tool_sha256'] = {
            'release_verify.py': build_tools.digest(__file__),
            'release_build.py': build_tools.digest(build_tools.__file__),
            'declaration_inventory.py': build_tools.digest(Path(__file__).parent / 'declaration_inventory.py'),
            'trust_scan.py': build_tools.digest(project / 'scripts/trust_scan.py')}
        _, prefix_output = run('pinned-toolchain-prefix', ['lake', 'env', 'lean', '--print-prefix'])
        prefix = Path(prefix_output.strip())
        require(prefix.is_absolute() and (prefix / 'lib/lean').is_dir(), 'Invalid pinned toolchain object path')
        input_roots = kernel_input_roots(project, build['packages'], prefix)
        before_snapshot = snapshot_kernel_inputs(input_roots)
        build_tools.write_json(output / 'kernel-inputs-before.json', before_snapshot)
        certificate['kernel_input_objects'] = {
            'scope': before_snapshot['scope'], 'owners': before_snapshot['owners'],
            'file_count': before_snapshot['file_count'], 'bytes': before_snapshot['bytes'],
            'before_snapshot_sha256': build_tools.digest(output / 'kernel-inputs-before.json'),
            'snapshot_timing': 'before all Lean source/type/body/kernel checks and after checks/replay',
            'unchanged': False,
            'public_cache_provenance': 'Pinned clean public sources; matching preloaded object caches. Object bytes first bound here at verification, not rebuilt.',
            'toolchain_provenance': 'Pinned installed Lean toolchain; object bytes bound before and after verification.'}
        map_path = Path(result_map).resolve() if result_map else project / 'reports/RESULT_MAP.json'
        mapping = json.loads(map_path.read_text())
        names = result_declarations(mapping)
        require(set(RELEASE_ROOTS) <= set(names), 'Result map does not contain all four release roots')
        certificate['result_map_sha256'] = build_tools.digest(map_path)
        certificate['results'] = [{'label': r['label'], 'declarations': [d['name'] for d in r['declarations']]} for r in mapping['results']]
        run('production-source-scan', [sys.executable, str(project / 'scripts/trust_scan.py')])
        modules, entries = aggregate_inventory(project)
        require(len(modules) + 1 == build['compiled_modules'], 'Public inventory module count differs from build')
        _, leaves = run('public-axioms', lean_command(project, project / 'EulerLean/Audit/Leaves.lean'))
        public_rows = parse_axioms(leaves)
        require(set(public_rows) == {e['name'] for e in entries} and len(public_rows) == len(entries), 'Incomplete public declaration axiom evidence')
        tracked_lean = [name for name in build_tools.git(project, 'ls-files', '--', '*.lean').splitlines() if name]
        all_lean_hashes = {name: build_tools.digest(project / name) for name in tracked_lean}
        compiled_sources = {name.replace('.', '/') + '.lean' for name in build_tools.dependency_graph(project)}
        supplemental = sorted(set(tracked_lean) - compiled_sources - {'EulerLean/Audit/Main.lean', 'EulerLean/Audit/Leaves.lean'})
        certificate['supplemental_lean_sources_checked'] = []
        canonical_path = output / 'theorem12-canonical.tsv'
        canonical_record = None
        require(CANONICAL_AUDIT_SOURCE in supplemental, 'Missing frozen canonical theorem audit source')
        inherited_closure_output = os.environ.pop('EULER_THEOREM_CLOSURE', None)
        try:
            for index, name in enumerate(supplemental):
                if name == CANONICAL_AUDIT_SOURCE:
                    os.environ['EULER_THEOREM_CLOSURE'] = os.path.relpath(canonical_path, project)
                    try:
                        canonical_record, _ = run('canonical-theorem-closure', lean_command(project, project / name))
                    finally:
                        os.environ.pop('EULER_THEOREM_CLOSURE', None)
                else:
                    run('supplemental-lean-' + str(index), lean_command(project, project / name))
                certificate['supplemental_lean_sources_checked'].append(name)
        finally:
            if inherited_closure_output is not None:
                os.environ['EULER_THEOREM_CLOSURE'] = inherited_closure_output
        certificate['included_lean_files_checked'] = len(tracked_lean)
        certificate['included_lean_source_sha256'] = all_lean_hashes
        certificate['public_declarations'] = len(public_rows)
        certificate['axiom_free_public_declarations'] = sum(not axes for axes in public_rows.values())
        _, main_text = run('exact-theorem-type', lean_command(project, project / 'EulerLean/Audit/Main.lean'))
        require(bool(re.search(r'^EulerLean\.Euler\.theorem12 : EulerLean\.Euler\.Theorem12Target$', main_text, re.M)), 'Missing exact theorem type evidence')
        type_source = output / 'ReleaseTypes.lean'
        type_source.write_text('import EulerLean\nset_option pp.universes true\nset_option pp.explicit true\n' +
                               '\n'.join('#check @' + n + '\nset_option pp.universes false in\n#print axioms ' + n for n in names) + '\n')
        _, types = run('all-result-types-and-axioms', lean_command(project, type_source))
        predicate_source = output / 'ExpandedPredicates.lean'
        predicate_source.write_text('import EulerLean\nset_option pp.all true\nset_option pp.deepTerms true\nset_option pp.maxSteps 10000000\n' + '\n'.join('#print ' + name for name in SEMANTIC_PREDICATES) + '\n')
        _, predicates = run('expanded-custom-predicates', lean_command(project, predicate_source))
        certificate['printed_semantic_predicates'] = list(SEMANTIC_PREDICATES)
        elaborated = output / 'ELABORATED_TYPES.txt'
        elaborated.write_text('Exact theorem and defining predicates\n\n' + main_text + '\nAll manuscript declaration types and axioms\n\n' + types + '\nExpanded custom predicate definitions (pp.all)\n\n' + predicates)
        certificate['elaborated_types_sha256'] = build_tools.digest(elaborated)
        named_rows = parse_axioms(types)
        require(set(named_rows) == set(names), 'Missing all-results axiom evidence')
        require_release_axioms(named_rows)
        certificate['named_results_checked'] = len(mapping['results'])
        certificate['named_declarations_checked'] = len(names)
        certificate['named_axioms'] = {name: sorted(axes) for name, axes in named_rows.items()}
        inventory_dir = output / 'inventories'
        inventory_dir.mkdir()
        groups = {label: [name] for name, label in RELEASE_ROOTS.items()}
        groups['all36-union'] = names
        closure_source = output / 'ReleaseClosures.lean'
        closure_source.write_text(audit_source(groups, Path(os.path.relpath(inventory_dir, project))))
        run('checked-body-traversal', lean_command(project, closure_source))
        certificate['closures'] = {label: inventory_summary(inventory_dir / (label + '.tsv')) for label in groups}
        for name, label in RELEASE_ROOTS.items():
            require(set(certificate['closures'][label]['axioms']) == ALLOWED, f'Incorrect closure axiom set for {name}')
        historical = project / 'reports/THEOREM12_DEPENDENCIES.tsv.gz'
        comparison = compare_theorem_inventories(canonical_path, inventory_dir / 'theorem12.tsv', historical)
        certificate['canonical_theorem_inventory'] = {
            **inventory_summary(canonical_path), 'matches_reviewed_bytes': True,
            'reviewed_decompressed_sha256': comparison['reviewed_decompressed_sha256'],
            'reviewed_gzip_sha256': comparison['reviewed_gzip_sha256'],
            'source': CANONICAL_AUDIT_SOURCE, 'source_sha256': all_lean_hashes[CANONICAL_AUDIT_SOURCE],
            'command': encode_record_paths(canonical_record, project, output)}
        build_tools.write_json(output / 'theorem12-module-relocations.json', comparison)
        certificate['theorem_inventory_comparison'] = {
            **comparison, 'receipt_sha256': build_tools.digest(output / 'theorem12-module-relocations.json')}
        certificate['theorem_inventory_matches_reviewed'] = True
        if kernel_mode == 'fresh':
            record, text = run('kernel-fresh-aggregate', ['lake', 'env', 'leanchecker', '--fresh', '-v', FRESH_KERNEL_MODULE])
            require('replaying ' + FRESH_KERNEL_MODULE + ' with --fresh' in text, 'Missing fresh aggregate kernel replay marker')
            certificate['kernel_replays'].append(encode_record_paths({**record, 'module': FRESH_KERNEL_MODULE, 'fresh_imports': True}, project, output))
            certificate['imported_bodies_independently_replayed'] = fresh_replays_complete(certificate['kernel_replays'])
        for module in KERNEL_MODULES:
            record, text = run('kernel-named-' + module, ['lake', 'env', 'leanchecker', '-v', module])
            require('replaying ' + module in text, f'Missing kernel replay marker for {module}')
            certificate['kernel_replays'].append(encode_record_paths({**record, 'module': module, 'fresh_imports': False}, project, output))
        # Negative fixtures live only in the evidence directory, never in production imports.
        fixture = output / 'NegativeType.lean'
        fixture.write_text('import EulerLean.Euler.Theorem12Actual\nexample : False := EulerLean.Euler.theorem12\n')
        record, text = run('negative-type-mismatch', lean_command(project, fixture), False)
        require(negative_type_passed(record, text), 'Type negative control did not fail for the expected type reason')
        certificate['negative_controls']['type_mismatch'] = True
        for label, source, forbidden in [
            ('sorry', 'theorem release_negative_sorry : False := by sorry\n#print axioms release_negative_sorry\n', 'sorryAx'),
            ('custom-axiom', 'axiom release_negative_custom : False\n#print axioms release_negative_custom\n', 'release_negative_custom'),
        ]:
            fixture = output / ('Negative-' + label + '.lean')
            fixture.write_text('import Lean.Util.CollectAxioms\n' + source)
            _, text = run('negative-' + label, lean_command(project, fixture))
            require(forbidden in text, f'Negative control did not expose {forbidden}')
            rejected = False
            try:
                parse_axioms(text)
            except ValueError as error:
                rejected = 'Unapproved' in str(error)
            require(rejected, f'Axiom validator accepted the {label} negative control')
            certificate['negative_controls'][label] = True
        fixture = output / 'NegativeUnsafe.lean'
        fixture.write_text(audit_source({'negativeUnsafe': ['release_negative_unsafe']}, Path(os.path.relpath(inventory_dir, project)),
                                       'unsafe def release_negative_unsafe : Nat := 0\n'))
        record, text = run('negative-unsafe-body', lean_command(project, fixture), False)
        require(record['exit'] != 0 and 'Unsafe or partial dependency' in text, 'Unsafe-body negative control was not rejected')
        certificate['negative_controls']['unsafe_body'] = True
        require(all(build_tools.digest(project / name) == expected for name, expected in all_lean_hashes.items()), 'An included Lean source changed during verification')
        require(build_tools.source_hashes(project) == build['source_sha256'], 'Production source changed during verification')
        require(build_tools.verify_packages(project, project / '.lake/packages') == build['packages'], 'Public package sources changed during verification')
        certificate['status'] = 'PASS'
    except (Exception, KeyboardInterrupt) as error:
        certificate['errors'].append(f'{type(error).__name__}: {error}')
    if before_snapshot is not None:
        try:
            after_snapshot = snapshot_kernel_inputs(input_roots)
            build_tools.write_json(output / 'kernel-inputs-after.json', after_snapshot)
            certificate['kernel_input_objects']['after_snapshot_sha256'] = build_tools.digest(output / 'kernel-inputs-after.json')
            require_unchanged_kernel_inputs(before_snapshot, after_snapshot)
            certificate['kernel_input_objects']['unchanged'] = True
        except (Exception, KeyboardInterrupt) as error:
            certificate['status'] = 'PARTIAL'
            certificate['errors'].append(f'{type(error).__name__}: {error}')
    certificate['seconds'] = round(time.monotonic() - started, 6)
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    certificate['largest_child_maxrss_bytes'] = int(usage.ru_maxrss * (1 if sys.platform == 'darwin' else 1024))
    certificate['memory_measurement'] = 'largest child high-water mark, not simultaneous aggregate memory'
    certificate['finished_utc'] = datetime.now(timezone.utc).isoformat()
    certificate['artifacts_sha256'] = {str(p.relative_to(output)): build_tools.digest(p) for p in sorted(output.rglob('*')) if p.is_file()}
    certificate = encode_record_paths(certificate, project, output)
    build_tools.write_json(output / 'verification-certificate.json', certificate)
    return certificate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project', type=Path, default=ROOT)
    builds = parser.add_mutually_exclusive_group(required=True)
    builds.add_argument('--build', type=Path, help='Observed build-certificate.json from release_build.py')
    builds.add_argument('--build-evidence', type=Path, help='Evidence directory containing build-certificate.json')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--result-map', type=Path)
    parser.add_argument('--kernel-mode', choices=('named', 'fresh'), default='named', help='named replays defining modules; fresh additionally replays the aggregate and all its imports once')
    args = parser.parse_args()
    try:
        build_path = args.build if args.build is not None else args.build_evidence / 'build-certificate.json'
        result = verify(args.project, build_path, args.output, args.result_map, args.kernel_mode)
    except Exception as error:
        parser.exit(1, str(error) + '\n')
    print(json.dumps({k: result[k] for k in ('status', 'seconds', 'errors')}, indent=2), flush=True)
    return 0 if result['status'] == 'PASS' else 1


if __name__ == '__main__':
    sys.exit(main())

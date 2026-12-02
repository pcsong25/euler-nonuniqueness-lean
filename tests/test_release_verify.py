"""Fail-closed checks for observed release evidence, not historical status prose."""
import importlib.util
import inspect
import gzip
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


def verifier():
    path = ROOT / 'scripts/release_verify.py'
    if not path.exists():
        raise AssertionError('The observed-evidence release verifier is not implemented')
    spec = importlib.util.spec_from_file_location('release_verify', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class ReleaseVerifyTests(unittest.TestCase):
    def test_canonical_inventory_remains_byte_exact_while_owner_changes_are_recorded(self):
        v = verifier()
        self.assertTrue(hasattr(v, 'compare_theorem_inventories'), 'Separate canonical inventory gate is missing')
        canonical = b'module\tkind\tdeclaration\nEulerLean.Old\ttheorem\tEulerLean.f.eq_1\n'
        aggregate = b'module\tkind\tdeclaration\nEulerLean.New\ttheorem\tEulerLean.f.eq_1\n'
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'canonical.tsv').write_bytes(canonical)
            (root / 'aggregate.tsv').write_bytes(aggregate)
            (root / 'reviewed.gz').write_bytes(gzip.compress(canonical))
            result = v.compare_theorem_inventories(root / 'canonical.tsv', root / 'aggregate.tsv', root / 'reviewed.gz')
            self.assertTrue(result['names_and_kinds_identical'])
            self.assertEqual(result['canonical_sha256'], hashlib.sha256(canonical).hexdigest())
            self.assertEqual(result['aggregate_sha256'], hashlib.sha256(aggregate).hexdigest())
            self.assertEqual(result['owner_changes'], [{'declaration': 'EulerLean.f.eq_1', 'kind': 'theorem',
                'canonical_module': 'EulerLean.Old', 'aggregate_module': 'EulerLean.New'}])
            (root / 'canonical.tsv').write_bytes(aggregate)
            with self.assertRaisesRegex(ValueError, 'canonical|reviewed'):
                v.compare_theorem_inventories(root / 'canonical.tsv', root / 'aggregate.tsv', root / 'reviewed.gz')

    def test_aggregate_changed_kind_added_missing_or_duplicate_declarations_are_rejected(self):
        v = verifier()
        self.assertTrue(hasattr(v, 'compare_theorem_inventories'), 'Separate canonical inventory gate is missing')
        canonical = b'module\tkind\tdeclaration\nEulerLean.Old\ttheorem\tEulerLean.f.eq_1\n'
        variants = [canonical.replace(b'theorem', b'definition'),
                    canonical + b'EulerLean.New\ttheorem\tEulerLean.extra\n',
                    b'module\tkind\tdeclaration\n', canonical + canonical.split(b'\n', 1)[1]]
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'canonical.tsv').write_bytes(canonical)
            (root / 'reviewed.gz').write_bytes(gzip.compress(canonical))
            for data in variants:
                with self.subTest(data=data):
                    (root / 'aggregate.tsv').write_bytes(data)
                    with self.assertRaises(ValueError):
                        v.compare_theorem_inventories(root / 'canonical.tsv', root / 'aggregate.tsv', root / 'reviewed.gz')

    def test_relocation_receipt_cannot_omit_or_forge_owner_changes(self):
        v = verifier()
        self.assertTrue(hasattr(v, 'validate_inventory_comparison'), 'Relocation receipt consistency gate is missing')
        canonical = b'module\tkind\tdeclaration\nEulerLean.Old\ttheorem\tEulerLean.f.eq_1\n'
        aggregate = b'module\tkind\tdeclaration\nEulerLean.New\ttheorem\tEulerLean.f.eq_1\n'
        result = {'canonical_sha256': hashlib.sha256(canonical).hexdigest(),
                  'aggregate_sha256': hashlib.sha256(aggregate).hexdigest(),
                  'names_and_kinds_identical': True, 'declarations': 1, 'owner_change_count': 1,
                  'owner_changes': [{'declaration': 'EulerLean.f.eq_1', 'kind': 'theorem',
                                     'canonical_module': 'EulerLean.Old', 'aggregate_module': 'EulerLean.New'}]}
        v.validate_inventory_comparison(canonical, result)
        changed = dict(result, owner_changes=[], owner_change_count=0)
        with self.assertRaisesRegex(ValueError, 'aggregate|relocation'):
            v.validate_inventory_comparison(canonical, changed)
        result['owner_changes'][0]['canonical_module'] = 'EulerLean.Wrong'
        with self.assertRaisesRegex(ValueError, 'owner|relocation'):
            v.validate_inventory_comparison(canonical, result)

    def test_unapproved_axiom_cannot_be_a_success(self):
        v = verifier()
        output = "'EulerLean.Euler.theorem12' depends on axioms: [propext, Classical.choice, Quot.sound, sorryAx]\n"
        with self.assertRaisesRegex(ValueError, 'Unapproved'):
            v.parse_axioms(output)

    def test_four_release_roots_require_exact_axiom_set(self):
        v = verifier()
        rows = {name: set(v.ALLOWED) for name in v.RELEASE_ROOTS}
        rows['EulerLean.Euler.theorem12'].remove('Quot.sound')
        with self.assertRaisesRegex(ValueError, 'exact'):
            v.require_release_axioms(rows)
        rows['EulerLean.Euler.theorem12'].add('Quot.sound')
        v.require_release_axioms(rows)

    def test_duplicate_or_missing_axiom_evidence_is_rejected(self):
        v = verifier()
        row = "'A' depends on axioms: [propext]\n"
        with self.assertRaisesRegex(ValueError, 'Duplicate'):
            v.parse_axioms(row + row)
        with self.assertRaisesRegex(ValueError, 'Missing'):
            v.require_release_axioms({})

    def test_all_results_need_nonempty_distinct_declarations(self):
        v = verifier()
        with self.assertRaisesRegex(ValueError, '36'):
            v.result_declarations({'result_count': 0, 'results': []})
        rows = [{'label': f'Lemma {i}', 'declarations': [{'name': f'EulerLean.test{i}'}]} for i in range(36)]
        self.assertEqual(len(v.result_declarations({'result_count': 36, 'results': rows})), 36)
        rows[-1]['declarations'] = []
        with self.assertRaisesRegex(ValueError, 'declaration'):
            v.result_declarations({'result_count': 36, 'results': rows})

    def test_type_negative_control_must_actually_fail_for_type_reason(self):
        v = verifier()
        self.assertFalse(v.negative_type_passed({'exit': 0}, 'type mismatch'))
        self.assertFalse(v.negative_type_passed({'exit': 1}, 'unknown module'))
        self.assertTrue(v.negative_type_passed({'exit': 1}, 'error: Type mismatch\n'))

    def test_commands_under_checkout_use_relative_source_paths(self):
        v = verifier()
        project = Path('/private/tmp/release-path-fixture')
        command = v.lean_command(project, project / 'evidence/Audit.lean')
        self.assertEqual(command[command.index('-R') + 1], '.')
        self.assertEqual(command[-1], 'evidence/Audit.lean')

    def test_record_path_encoding_preserves_receipt_hashes(self):
        v = verifier()
        self.assertTrue(hasattr(v, 'encode_record_paths'), 'Canonical evidence-path encoding is not implemented')
        record = {'cwd': '/private/tmp/project', 'command': ['lean', '/private/tmp/project/A.lean'],
                  'log': '/private/tmp/evidence/a.log', 'log_sha256': 'original-bytes-hash'}
        encoded = v.encode_record_paths(record, Path('/private/tmp/project'), Path('/private/tmp/evidence'))
        self.assertEqual(encoded['cwd'], '$PROJECT')
        self.assertEqual(encoded['command'], ['lean', '$PROJECT/A.lean'])
        self.assertEqual(encoded['log'], '$EVIDENCE/a.log')
        self.assertEqual(encoded['log_sha256'], 'original-bytes-hash')

    def test_failed_fresh_replay_does_not_claim_completed_imported_replay(self):
        v = verifier()
        self.assertTrue(hasattr(v, 'fresh_replays_complete'), 'Completed imported-replay coverage is not implemented')
        observed = [{'module': v.FRESH_KERNEL_MODULE, 'exit': 0, 'fresh_imports': True}]
        observed[-1]['exit'] = 1
        self.assertFalse(v.fresh_replays_complete(observed))
        self.assertFalse(v.fresh_replays_complete(observed[:-1]))
        observed[-1]['exit'] = 0
        self.assertTrue(v.fresh_replays_complete(observed))
        observed[-1]['fresh_imports'] = False
        self.assertFalse(v.fresh_replays_complete(observed))

    def test_mutated_build_source_or_output_command_is_rejected(self):
        v = verifier()
        self.assertTrue(hasattr(v, 'validate_module_command'), 'Exact module-command receipt validation is not implemented')
        project = Path('/private/tmp/checked-project')
        command = ['lake', 'env', 'lean', '-j1', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
                   '-R', '/private/tmp/checked-project', '-o', '/private/tmp/checked-project/.lake/build/lib/lean/EulerLean/A.olean',
                   '/private/tmp/checked-project/EulerLean/A.lean']
        v.validate_module_command(project, 'EulerLean.A', command)
        for index in [-1, command.index('-o') + 1, command.index('-R') + 1]:
            changed = list(command)
            changed[index] = '/private/tmp/other-source-or-output'
            with self.subTest(argument=index), self.assertRaisesRegex(ValueError, 'command'):
                v.validate_module_command(project, 'EulerLean.A', changed)

    def test_kernel_snapshot_covers_project_public_package_and_toolchain_parts(self):
        v = verifier()
        self.assertTrue(hasattr(v, 'snapshot_kernel_inputs'), 'All kernel object input parts are not snapshotted')
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            owners = {'project': root / 'project', 'package:mathlib': root / 'mathlib', 'toolchain': root / 'toolchain'}
            for path in owners.values():
                path.mkdir()
                (path / 'A.olean').write_text('main')
                (path / 'A.olean.server').write_text('server')
                (path / 'A.olean.private').write_text('private')
                (path / 'A.olean.hash').write_text('not a kernel input')
            snapshot = v.snapshot_kernel_inputs(owners)
            self.assertEqual(set(snapshot['files']), {
                'project::A.olean', 'project::A.olean.server', 'project::A.olean.private',
                'package:mathlib::A.olean', 'package:mathlib::A.olean.server', 'package:mathlib::A.olean.private',
                'toolchain::A.olean', 'toolchain::A.olean.server', 'toolchain::A.olean.private'})

    def test_mutation_or_deletion_of_split_inputs_is_rejected_after_snapshot(self):
        v = verifier()
        self.assertTrue(hasattr(v, 'snapshot_kernel_inputs'), 'Kernel split-part stability checking is not implemented')
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'A.olean').write_text('main')
            (root / 'A.olean.server').write_text('server')
            private = root / 'A.olean.private'
            private.write_text('private')
            owners = {'toolchain': root}
            before = v.snapshot_kernel_inputs(owners)
            for role in ['server', 'private']:
                part = root / ('A.olean.' + role)
                for action in ['mutate', 'delete']:
                    with self.subTest(part=role, action=action):
                        if action == 'mutate':
                            part.write_text('altered proof body')
                        else:
                            part.unlink()
                        with self.assertRaisesRegex(ValueError, 'kernel|object|part'):
                            v.require_unchanged_kernel_inputs(before, v.snapshot_kernel_inputs(owners))
                        part.write_text(role)

    def test_compile_part_receipts_reject_tampering_and_qualify_legacy_receipts(self):
        v = verifier()
        self.assertTrue(hasattr(v, 'validate_record_parts'), 'Compile-time split-part receipts are not validated')
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            target = root / 'A.olean'
            target.write_text('main')
            server = root / 'A.olean.server'
            server.write_text('server')
            private = root / 'A.olean.private'
            private.write_text('private')
            hashes = {'main': v.build_tools.digest(target), 'server': v.build_tools.digest(server), 'private': v.build_tools.digest(private)}
            legacy = {'object_sha256': hashes['main']}
            self.assertEqual(v.validate_record_parts(target, legacy), 'legacy-main-only')
            bound = {'object_sha256': hashes['main'], 'object_parts_sha256': hashes}
            self.assertEqual(v.validate_record_parts(target, bound), 'all-emitted-parts')
            private.write_text('different private proof data')
            with self.assertRaisesRegex(ValueError, 'object|part'):
                v.validate_record_parts(target, bound)
            private.write_text('private')
            server.unlink()
            with self.assertRaisesRegex(ValueError, 'object|part'):
                v.validate_record_parts(target, bound)

    def test_legacy_module_source_requires_both_split_companions(self):
        v = verifier()
        self.assertIn('source', inspect.signature(v.validate_record_parts).parameters,
                      'Legacy receipt structure is not checked against the actual Lean source header')
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / 'A.lean'
            source.write_text('module\n')
            target = root / 'A.olean'
            target.write_text('main')
            legacy = {'object_sha256': v.build_tools.digest(target)}
            with self.assertRaisesRegex(ValueError, 'split|part'):
                v.validate_record_parts(target, legacy, source=source)
            source.write_text('/- module\n-/\n-- legacy source\n')
            self.assertEqual(v.validate_record_parts(target, legacy, source=source), 'legacy-main-only')

    def test_frozen_module_tactics_do_not_require_split_legacy_objects(self):
        v = verifier()
        for name in ['PrescribedExteriorCurl', 'PrescribedPatchWeakTransport']:
            with self.subTest(source=name), tempfile.TemporaryDirectory() as temp:
                source = ROOT / 'EulerLean/Euler' / (name + '.lean')
                target = Path(temp) / (name + '.olean')
                target.write_text('main')
                legacy = {'object_sha256': v.build_tools.digest(target)}
                self.assertEqual(v.validate_record_parts(target, legacy, source=source), 'legacy-main-only')

    def test_partial_build_produces_partial_verification(self):
        v = verifier()
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            build = root / 'build.json'
            build.write_text(json.dumps({'status': 'PARTIAL', 'errors': ['real compile failure']}))
            output = root / 'verification'
            result = v.verify(root, build, output)
            self.assertEqual(result['status'], 'PARTIAL')
            self.assertTrue(result['errors'])
            stored = json.loads((output / 'verification-certificate.json').read_text())
            self.assertEqual(stored['status'], 'PARTIAL')
            self.assertEqual(stored['kernel_replays'], [])


if __name__ == '__main__':
    unittest.main()

"""Fail-closed checks for observed release evidence, not historical status prose."""
import importlib.util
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

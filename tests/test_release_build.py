"""Behavior checks for release graph validation and fail-closed build recording."""
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


def builder():
    path = ROOT / 'scripts/release_build.py'
    if not path.exists():
        raise AssertionError('The project-only release runner is not implemented')
    spec = importlib.util.spec_from_file_location('release_build', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class ReleaseBuildTests(unittest.TestCase):
    def test_module_header_is_the_first_noncomment_token(self):
        b = builder()
        self.assertTrue(hasattr(b, 'uses_module_header'), 'Shared first-token module header classifier is missing')
        cases = [
            ('module\nimport Mathlib\n', True),
            ('\ufeff /- outer /- nested -/ comment -/\n-- line\nmodule\nimport Mathlib\n', True),
            ('module/- trailing comment -/\nimport Mathlib\n', True),
            ('import Mathlib\nexample : True := by\n  module\n', False),
            ('prelude\nexample : True := by\n  module\n', False),
            ('/- module\n-/\nimport Mathlib\n', False),
            ('"first token is a string"\nmodule\n', False),
            ('moduleName\n', False),
        ]
        for source, expected in cases:
            with self.subTest(source=source):
                self.assertEqual(b.uses_module_header(source), expected)

    def test_comments_do_not_create_dependencies(self):
        b = builder()
        text = '/- import EulerLean.Missing /- nested -/ -/\nimport EulerLean.A Mathlib.Data.Real.Basic -- import EulerLean.No\n'
        self.assertEqual(b.imports(text), ['EulerLean.A', 'Mathlib.Data.Real.Basic'])

    def test_missing_local_source_is_rejected_before_compiling(self):
        b = builder()
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'EulerLean.lean').write_text('import EulerLean.Missing\n')
            with self.assertRaisesRegex(ValueError, 'Missing.*EulerLean.Missing'):
                b.dependency_graph(root)

    def test_cycle_is_rejected_before_compiling(self):
        b = builder()
        with self.assertRaisesRegex(ValueError, 'cycle'):
            b.topological_order({'EulerLean': {'EulerLean.A'}, 'EulerLean.A': {'EulerLean'}})

    def test_existing_objects_are_rejected(self):
        b = builder()
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            path = root / '.lake/build/lib/lean/EulerLean.olean'
            path.parent.mkdir(parents=True)
            path.write_text('cached')
            with self.assertRaisesRegex(ValueError, 'empty'):
                b.require_empty_build(root)
            self.assertEqual(path.read_text(), 'cached')

    def test_success_requires_produced_object_and_dependency_order(self):
        b = builder()
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'EulerLean').mkdir()
            (root / 'EulerLean/A.lean').write_text('-- prerequisite\n')
            (root / 'EulerLean.lean').write_text('import EulerLean.A\n')
            tool = root / 'compiler.py'
            tool.write_text('''import pathlib,sys
args=sys.argv[1:]
out=pathlib.Path(args[args.index('-o')+1])
source=pathlib.Path(args[-1])
if source.name == 'EulerLean.lean' and not (out.parent/'EulerLean/A.olean').exists():
 sys.exit(7)
out.write_text('compiled '+source.name)
''')
            logdir = root / 'evidence'
            logdir.mkdir()
            result = b.run_modules(root, b.dependency_graph(root), logdir, 2, [sys.executable, str(tool)])
            self.assertEqual(set(result), {'EulerLean', 'EulerLean.A'})
            record = json.loads((logdir / 'EulerLean.json').read_text())
            self.assertEqual(record['exit'], 0)
            self.assertTrue(record['object_sha256'])
            self.assertIn('-DautoImplicit=false', record['command'])

    def test_compiler_failure_does_not_make_success_certificate(self):
        b = builder()
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'EulerLean.lean').write_text('-- fails\n')
            logdir = root / 'evidence'
            logdir.mkdir()
            with self.assertRaisesRegex(RuntimeError, 'EulerLean'):
                b.run_modules(root, {'EulerLean': set()}, logdir, 2, [sys.executable, '-c', 'import sys;sys.exit(9)'])
            record = json.loads((logdir / 'EulerLean.json').read_text())
            self.assertEqual(record['exit'], 9)
            self.assertFalse((logdir / 'certificate.json').exists())

    def test_split_module_records_every_emitted_kernel_object_part(self):
        b = builder()
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'EulerLean.lean').write_text('module\n')
            tool = root / 'compiler.py'
            tool.write_text("import pathlib,sys\na=sys.argv[1:]\np=pathlib.Path(a[a.index('-o')+1])\np.write_text('main')\npathlib.Path(str(p)+'.server').write_text('server')\npathlib.Path(str(p)+'.private').write_text('private')\n")
            records = b.run_modules(root, {'EulerLean': set()}, root / 'logs', 1, [sys.executable, str(tool)])
            record = records['EulerLean']
            self.assertIn('object_parts_sha256', record, 'Split object parts are not bound to compile receipts')
            self.assertEqual(set(record['object_parts_sha256']), {'main', 'server', 'private'})
            self.assertEqual(record['object_sha256'], record['object_parts_sha256']['main'])

    def test_frozen_module_tactics_accept_legacy_single_objects(self):
        b = builder()
        for name in ['PrescribedExteriorCurl', 'PrescribedPatchWeakTransport']:
            with self.subTest(source=name), tempfile.TemporaryDirectory() as temp:
                root = Path(temp)
                source = ROOT / 'EulerLean/Euler' / (name + '.lean')
                (root / 'EulerLean.lean').write_text(source.read_text())
                tool = root / 'compiler.py'
                tool.write_text("import pathlib,sys\na=sys.argv[1:]\npathlib.Path(a[a.index('-o')+1]).write_text('main')\n")
                records = b.run_modules(root, {'EulerLean': set()}, root / 'logs', 1, [sys.executable, str(tool)])
                self.assertEqual(records['EulerLean']['object_format_expected'], 'legacy-single')

    def test_split_module_missing_server_or_private_is_not_success(self):
        b = builder()
        for missing in ['server', 'private']:
            with self.subTest(missing=missing), tempfile.TemporaryDirectory() as temp:
                root = Path(temp)
                (root / 'EulerLean.lean').write_text('module\n')
                tool = root / 'compiler.py'
                present = 'private' if missing == 'server' else 'server'
                tool.write_text("import pathlib,sys\na=sys.argv[1:]\np=pathlib.Path(a[a.index('-o')+1])\np.write_text('main')\npathlib.Path(str(p)+'." + present + "').write_text('one split part')\n")
                with self.assertRaisesRegex(RuntimeError, 'object part|split'):
                    b.run_modules(root, {'EulerLean': set()}, root / 'logs', 1, [sys.executable, str(tool)])

    def test_zero_exit_without_object_is_failure(self):
        b = builder()
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'EulerLean.lean').write_text('-- no object\n')
            logdir = root / 'evidence'
            logdir.mkdir()
            with self.assertRaisesRegex(RuntimeError, 'object'):
                b.run_modules(root, {'EulerLean': set()}, logdir, 1, [sys.executable, '-c', 'pass'])


if __name__ == '__main__':
    unittest.main()

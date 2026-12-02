"""Negative controls for the published release's source/receipt boundary."""
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


def checker():
    path = ROOT / 'scripts/check_release.py'
    if not path.is_file():
        raise AssertionError('Release integrity checker is not implemented')
    spec = importlib.util.spec_from_file_location('check_release', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def receipt_fixture(root):
    (root / 'EulerLean').mkdir()
    (root / 'EulerLean.lean').write_text('import EulerLean.Basic\n')
    (root / 'EulerLean/Basic.lean').write_text('def sample : Nat := 7\n')
    receipts, sources = [], []
    for path, imports in [('EulerLean.lean', ['EulerLean.Basic']),
                          ('EulerLean/Basic.lean', [])]:
        digest = hashlib.sha256((root / path).read_bytes()).hexdigest()
        receipts.append({'path': path, 'original_path': path,
                         'original_sha256': digest, 'export_sha256': digest})
        sources.append({'owner': 'project', 'module': path[:-5].replace('/', '.'),
                        'path': path, 'original_sha256': digest,
                        'export_sha256': digest, 'explicit_imports': imports})
    return {'files': receipts}, {'source_files': sources}


class ReleaseIntegrityTests(unittest.TestCase):
    def test_published_table_resolves_all_fifty_mapped_declarations(self):
        mapping = json.loads((ROOT / 'reports/RESULT_MAP.json').read_text())
        inventory = json.loads((ROOT / 'reports/SOURCE_IMPORT_INVENTORY.json').read_text())
        self.assertEqual(checker().check_result_map(ROOT, mapping, inventory), 50)

    def test_unchanged_source_and_independent_receipts_are_accepted(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            manifest, inventory = receipt_fixture(root)
            self.assertEqual(checker().check_source_receipts(root, manifest, inventory), 2)

    def test_changed_source_is_rejected(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            manifest, inventory = receipt_fixture(root)
            (root / 'EulerLean/Basic.lean').write_text('def sample : Nat := 8\n')
            with self.assertRaisesRegex(ValueError, 'hash|digest|fingerprint'):
                checker().check_source_receipts(root, manifest, inventory)

    def test_rewritten_export_receipt_cannot_hide_source_change(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            manifest, inventory = receipt_fixture(root)
            target = root / 'EulerLean/Basic.lean'
            target.write_text('def sample : Nat := 8\n')
            manifest['files'][1]['export_sha256'] = hashlib.sha256(target.read_bytes()).hexdigest()
            with self.assertRaisesRegex(ValueError, 'independent|receipt|inventory'):
                checker().check_source_receipts(root, manifest, inventory)

    def test_missing_source_is_rejected_before_any_lean_command(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            manifest, inventory = receipt_fixture(root)
            (root / 'EulerLean/Basic.lean').unlink()
            with self.assertRaisesRegex(ValueError, 'Missing|missing'):
                checker().check_source_receipts(root, manifest, inventory)

    def test_duplicate_receipt_is_rejected(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            manifest, inventory = receipt_fixture(root)
            manifest['files'].append(dict(manifest['files'][0]))
            with self.assertRaisesRegex(ValueError, 'Duplicate|duplicate'):
                checker().check_source_receipts(root, manifest, inventory)

    def test_receipt_cannot_read_outside_project(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp) / 'project'
            root.mkdir()
            manifest, inventory = receipt_fixture(root)
            outside = Path(temp) / 'outside.lean'
            outside.write_text('def external : Nat := 1\n')
            manifest['files'][0]['path'] = '../outside.lean'
            with self.assertRaisesRegex(ValueError, 'Unsafe|unsafe|escape|relative'):
                checker().check_source_receipts(root, manifest, inventory)

    def test_symlink_cannot_substitute_for_included_source(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp) / 'project'
            root.mkdir()
            manifest, inventory = receipt_fixture(root)
            target = root / 'EulerLean/Basic.lean'
            outside = Path(temp) / 'outside.lean'
            outside.write_bytes(target.read_bytes())
            target.unlink()
            target.symlink_to(outside)
            with self.assertRaisesRegex(ValueError, 'symlink|Symlink'):
                checker().check_source_receipts(root, manifest, inventory)

    def test_unmanifested_document_symlink_is_rejected(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'docs').mkdir()
            (root / 'docs/unlisted.md').symlink_to('/dev/null')
            with self.assertRaisesRegex(ValueError, 'symlink|Symlink'):
                checker().check_tree_boundary(root)

    def test_new_import_requires_an_included_source(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            receipt_fixture(root)
            (root / 'EulerLean.lean').write_text(
                '/- import EulerLean.Comment -/\n'
                'public meta import all EulerLean.NotIncluded\n')
            with self.assertRaisesRegex(ValueError, 'NotIncluded'):
                checker().local_import_graph(root)

    def test_lock_change_is_rejected_even_without_cached_dependencies(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for name in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']:
                (root / name).write_bytes((ROOT / name).read_bytes())
            (root / 'lean-toolchain').write_text('leanprover/lean4:v4.34.0\n')
            with self.assertRaisesRegex(ValueError, 'lock|toolchain|pin'):
                checker().check_locks(root)

    def test_broken_relative_document_link_is_rejected(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'README.md').write_text('[source](EulerLean/Missing.lean)\n')
            with self.assertRaisesRegex(ValueError, 'link|Missing'):
                checker().check_markdown_links(root, [root / 'README.md'])

    def test_personal_path_in_upload_evidence_is_rejected(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'compiler.log').write_text('/' + 'Users/alice/Documents/private/Source.lean\n')
            with self.assertRaisesRegex(ValueError, 'path|private|personal'):
                checker().check_artifacts(root)


if __name__ == '__main__':
    unittest.main()

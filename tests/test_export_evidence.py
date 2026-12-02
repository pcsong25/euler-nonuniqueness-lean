"""Exported bytes have their own hashes; original receipts and statuses stay honest."""
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


def exporter():
    path = ROOT / 'scripts/export_evidence.py'
    if not path.exists():
        raise AssertionError('The evidence exporter is not implemented')
    spec = importlib.util.spec_from_file_location('export_evidence', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


class ExportEvidenceTests(unittest.TestCase):
    def test_partial_status_and_original_receipts_are_preserved_with_distinct_hashes(self):
        e = exporter()
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / 'raw'
            source.mkdir()
            log = source / 'compile.log'
            log.write_text('/Users/alice/private/project/A.lean: error: compilation failed\n')
            certificate = source / 'build-certificate.json'
            certificate.write_text(json.dumps({'status': 'PARTIAL', 'log_sha256': sha(log), 'log': str(log)}))
            original = certificate.read_bytes()
            target = root / 'public'
            index = e.export_evidence({'local': source}, target)
            published = json.loads((target / 'local/build-certificate.json').read_text())
            self.assertEqual(published['status'], 'PARTIAL')
            self.assertEqual(published['log_sha256'], sha(log))
            self.assertEqual(published['_evidence_export']['hash_reference'], 'original artifacts; exported byte hashes are in EVIDENCE_INDEX.json')
            self.assertEqual(certificate.read_bytes(), original)
            entry = next(row for row in index['files'] if row['path'] == 'local/compile.log')
            self.assertEqual(entry['original_sha256'], sha(log))
            self.assertEqual(entry['exported_sha256'], sha(target / 'local/compile.log'))
            self.assertNotEqual(entry['original_sha256'], entry['exported_sha256'])
            self.assertNotIn('/Users/', (target / 'local/compile.log').read_text())

    def test_explicit_prefix_redaction_covers_generated_audit_sources(self):
        e = exporter()
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / 'raw'
            source.mkdir()
            (source / 'Audit.lean').write_text('IO.FS.writeFile "/private/tmp/hidden-run/inventory.tsv" "text"\n')
            target = root / 'public'
            e.export_evidence({'check': source}, target, [('/private/tmp/hidden-run', '$RUN')])
            text = (target / 'check/Audit.lean').read_text()
            self.assertIn('$RUN/inventory.tsv', text)
            self.assertNotIn('hidden-run', text)

    def test_symlink_evidence_is_rejected_without_reading_target(self):
        e = exporter()
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / 'raw'
            source.mkdir()
            secret = root / 'secret.json'
            secret.write_text('do not read')
            (source / 'link.json').symlink_to(secret)
            with self.assertRaisesRegex(ValueError, 'symlink'):
                e.export_evidence({'check': source}, root / 'public')
            self.assertFalse((root / 'public/EVIDENCE_INDEX.json').exists())

    def test_existing_export_is_never_overwritten(self):
        e = exporter()
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / 'raw'
            source.mkdir()
            output = root / 'public'
            output.mkdir()
            marker = output / 'old.txt'
            marker.write_text('keep')
            with self.assertRaisesRegex(ValueError, 'empty'):
                e.export_evidence({'check': source}, output)
            self.assertEqual(marker.read_text(), 'keep')

    def test_objects_and_git_metadata_are_excluded(self):
        e = exporter()
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / 'raw'
            (source / '.git').mkdir(parents=True)
            (source / '.git/config').write_text('private origin')
            (source / 'module.olean').write_bytes(b'compiled object')
            (source / 'check.log').write_text('observed check\n')
            output = root / 'public'
            index = e.export_evidence({'check': source}, output)
            self.assertFalse((output / 'check/.git').exists())
            self.assertFalse((output / 'check/module.olean').exists())
            self.assertTrue((output / 'check/check.log').exists())
            self.assertEqual(len(index['files']), 1)
            self.assertEqual(len(index['excluded']), 2)


if __name__ == '__main__':
    unittest.main()

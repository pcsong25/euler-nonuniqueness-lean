#!/usr/bin/env python3
"""Copy sanitized textual evidence with distinct original/export byte-hash receipts."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import sys

TEXT_SUFFIXES = {'.json', '.log', '.txt', '.tsv', '.csv', '.lean', '.md'}
EXCLUDED_DIRECTORIES = {'.git', '.lake', '.venv', '__pycache__', 'node_modules', 'packages', 'obj'}
PERSONAL = re.compile(r"/(Users|Volumes|home)/[^/\s\"'<>()[\]{},;:]+(?=/|$)")


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sanitize_text(text, prefixes):
    changes = 0
    for prefix, token in sorted(prefixes, key=lambda item: len(item[0]), reverse=True):
        if not prefix or not token or prefix == '/':
            raise ValueError('Redaction prefixes and tokens must be nonempty; a root-wide prefix is forbidden')
        pattern = re.compile(re.escape(prefix.rstrip('/')) + r"(?=$|/|[\s\"':),\]])")
        text, count = pattern.subn(lambda _: token, text)
        changes += count
    text, count = PERSONAL.subn(lambda match: '$VOLUME' if match[1] == 'Volumes' else '$USER_HOME', text)
    return text, changes + count


def sanitize_json(value, prefixes):
    if isinstance(value, str):
        return sanitize_text(value, prefixes)
    if isinstance(value, list):
        result, changes = [], 0
        for item in value:
            clean, count = sanitize_json(item, prefixes)
            result.append(clean)
            changes += count
        return result, changes
    if isinstance(value, dict):
        result, changes = {}, 0
        for key, item in value.items():
            clean_key, key_count = sanitize_text(key, prefixes)
            if clean_key in result:
                raise ValueError('Redaction would merge distinct JSON keys')
            clean, count = sanitize_json(item, prefixes)
            result[clean_key] = clean
            changes += key_count + count
        return result, changes
    return value, 0


def export_evidence(sources, output, prefixes=()):
    output = Path(output)
    if output.is_symlink() or (output.exists() and any(output.iterdir())):
        raise ValueError('Export output must be new or empty; original exports are never overwritten')
    resolved_sources = {}
    for label, value in sources.items():
        if not re.fullmatch(r'[A-Za-z0-9_-]+', label):
            raise ValueError('Evidence labels must contain only letters, digits, underscore and hyphen')
        path = Path(value)
        if path.is_symlink():
            raise ValueError('Evidence source symlink is forbidden')
        if not path.is_dir():
            raise ValueError('Missing evidence source directory for ' + label)
        source = path.resolve()
        if output.resolve() == source or output.resolve().is_relative_to(source):
            raise ValueError('Export output must be outside every original evidence directory')
        resolved_sources[label] = source
    if not resolved_sources:
        raise ValueError('At least one labeled evidence source is required')
    redactions = list(prefixes) + [(str(path), '$SOURCE_' + label) for label, path in resolved_sources.items()]
    # Validate even when sources have no text files.
    sanitize_text('', redactions)
    output.mkdir(parents=True, exist_ok=True)
    index = {'schema_version': 1, 'operation': 'sanitized_evidence_export',
             'scope': 'Artifact redaction/provenance only; embedded verification statuses are copied unchanged',
             'created_utc': datetime.now(timezone.utc).isoformat(),
             'exporter_sha256': sha_bytes(Path(__file__).read_bytes()),
             'hash_reference': 'Each original_sha256 hashes the unmodified source bytes; each exported_sha256 hashes the actual published bytes',
             'sources': list(resolved_sources), 'redaction_tokens': sorted({token for _, token in redactions}),
             'files': [], 'excluded': []}
    for label, source in resolved_sources.items():
        for directory, children, filenames in os.walk(source, followlinks=False):
            base = Path(directory)
            retained = []
            for name in sorted(children):
                path = base / name
                relative = (Path(label) / path.relative_to(source)).as_posix()
                if name in EXCLUDED_DIRECTORIES:
                    index['excluded'].append({'path': relative, 'reason': 'repository/cache/object directory'})
                elif path.is_symlink():
                    raise ValueError('Evidence symlink is forbidden: ' + relative)
                else:
                    retained.append(name)
            children[:] = retained
            for name in sorted(filenames):
                path = base / name
                relative = (Path(label) / path.relative_to(source)).as_posix()
                if path.is_symlink():
                    raise ValueError('Evidence symlink is forbidden: ' + relative)
                if path.suffix.lower() not in TEXT_SUFFIXES:
                    index['excluded'].append({'path': relative, 'reason': 'not a permitted textual evidence format'})
                    continue
                raw = path.read_bytes()
                try:
                    text = raw.decode('utf-8')
                except UnicodeDecodeError:
                    index['excluded'].append({'path': relative, 'reason': 'not UTF-8 textual evidence'})
                    continue
                if '\0' in text:
                    index['excluded'].append({'path': relative, 'reason': 'binary content'})
                    continue
                original_sha = sha_bytes(raw)
                if path.suffix.lower() == '.json':
                    data = json.loads(text)
                    if not isinstance(data, dict):
                        raise ValueError('JSON evidence must be an object: ' + relative)
                    if '_evidence_export' in data:
                        raise ValueError('Refusing to replace earlier export provenance: ' + relative)
                    clean, changes = sanitize_json(data, redactions)
                    clean['_evidence_export'] = {
                        'original_document_sha256': original_sha,
                        'hash_reference': 'original artifacts; exported byte hashes are in EVIDENCE_INDEX.json',
                        'verification_status_unchanged': True,
                        'raw_verifier_input': False,
                    }
                    exported = (json.dumps(clean, indent=2, sort_keys=True, ensure_ascii=False) + '\n').encode()
                    transformation = 'JSON with explicit original-receipt provenance and path redaction'
                else:
                    clean, changes = sanitize_text(text, redactions)
                    exported = clean.encode()
                    transformation = 'UTF-8 path redaction' if changes else 'unchanged bytes'
                if sha_bytes(path.read_bytes()) != original_sha:
                    raise ValueError('Evidence changed while being exported: ' + relative)
                if PERSONAL.search(exported.decode()):
                    raise ValueError('Personal directory prefix survived redaction: ' + relative)
                target = output / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(exported)
                index['files'].append({'path': relative, 'original_sha256': original_sha,
                                       'exported_sha256': sha_bytes(exported),
                                       'original_bytes': len(raw), 'exported_bytes': len(exported),
                                       'path_redactions': changes, 'bytes_changed': raw != exported,
                                       'transformation': transformation})
    index['export_completed'] = True
    (output / 'EVIDENCE_INDEX.json').write_text(json.dumps(index, indent=2, sort_keys=True) + '\n')
    return index


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', action='append', required=True, metavar='LABEL=DIR')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--redact', action='append', default=[], metavar='PREFIX=TOKEN')
    parser.add_argument('--redact-prefix', action='append', default=[], type=Path,
                        help='Absolute prefix encoded as $PATH_1, $PATH_2, etc.')
    args = parser.parse_args()
    try:
        sources = {}
        for argument in args.source:
            label, separator, path = argument.partition('=')
            if not separator or label in sources:
                raise ValueError('Each --source must have a distinct LABEL=DIR')
            sources[label] = Path(path)
        prefixes = []
        for argument in args.redact:
            prefix, separator, token = argument.rpartition('=')
            if not separator:
                raise ValueError('Each --redact must be PREFIX=TOKEN')
            prefixes.append((prefix, token))
        prefixes.extend((str(path.resolve()), '$PATH_' + str(i)) for i, path in enumerate(args.redact_prefix, 1))
        result = export_evidence(sources, args.output, prefixes)
    except (Exception, KeyboardInterrupt) as error:
        parser.exit(1, f'{type(error).__name__}: {error}\n')
    print(json.dumps({'export_completed': result['export_completed'], 'files': len(result['files']),
                      'changed_files': sum(row['bytes_changed'] for row in result['files'])}))
    return 0


if __name__ == '__main__':
    sys.exit(main())

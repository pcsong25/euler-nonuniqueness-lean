#!/usr/bin/env bash
# Incremental checks for proved leaves. This does not certify Theorem 1.2.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p reports
python3 scripts/trust_scan.py
lake build "$@" 2>&1 | tee reports/last-build.log
lake env lean -j1 EulerLean/Audit/Leaves.lean 2>&1 | tee reports/last-leaf-axioms.log
python3 - <<'PY'
import re
import sys
from pathlib import Path
sys.path.insert(0, 'scripts')
from declaration_inventory import aggregate_inventory
output = Path('reports/last-leaf-axioms.log').read_text()
closures = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
axiom_free = re.findall(r"'([^']+)' does not depend on any axioms", output)
expected = re.findall(r'^#print axioms (\S+)', Path('EulerLean/Audit/Leaves.lean').read_text(), re.M)
modules, entries = aggregate_inventory()
source_names = [entry['name'] for entry in entries]
if sorted(source_names) != sorted(expected):
    missing = sorted(set(source_names) - set(expected))
    extra = sorted(set(expected) - set(source_names))
    raise SystemExit(f'Axiom requests differ from public source inventory: missing={missing}, extra={extra}')
if not closures and not axiom_free:
    raise SystemExit('No declaration axiom closures found.')
actual_names = [name for name, _ in closures] + axiom_free
if sorted(actual_names) != sorted(expected):
    raise SystemExit('Axiom audit output does not cover exactly the requested declarations.')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for _, closure in closures:
    actual = {a.strip() for a in closure.split(',') if a.strip()}
    if actual - allowed:
        raise SystemExit('Unacceptable axioms: ' + repr(actual - allowed))
print(f'Checked {len(actual_names)} declarations: {len(closures)} standard axiom closures, '
      f'{len(axiom_free)} with no axioms.')
PY
echo 'The registered public declarations passed the build and axiom checks.'

#!/usr/bin/env bash
# Run the source, public inventory and exact theorem checks on the locked workspace.
set -euo pipefail
cd "$(dirname "$0")/.."
bash scripts/check.sh
lake env lean -j1 EulerLean/Audit/Main.lean 2>&1 | tee reports/last-axioms.log
python3 - <<'PY'
from pathlib import Path
import re

out = Path("reports/last-axioms.log").read_text()
name = "EulerLean.Euler.theorem12"
if not re.search(rf"^{re.escape(name)} : EulerLean\.Euler\.Theorem12Target$", out, re.M):
    raise SystemExit("Missing the exact proved Theorem12Target.")
matches = re.findall(rf"^'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", out, re.M)
if len(matches) != 1:
    raise SystemExit("Missing or ambiguous transitive axiom output.")
axioms = {a.strip() for a in matches[0].split(",")}
if axioms - {"propext", "Classical.choice", "Quot.sound"}:
    raise SystemExit(f"Unapproved theorem axioms: {sorted(axioms)}")
print("Exact Theorem 1.2 passed the kernel type and transitive axiom checks.")
PY

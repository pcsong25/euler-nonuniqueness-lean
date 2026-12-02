"""Inventory named public Lean declarations in the explicit aggregate imports.

This supplements kernel axiom checks with audit-request coverage. It is not a
Lean parser or a theorem certificate; the compiler checks the scope syntax.
"""
from collections import Counter
from pathlib import Path
import argparse
import json
import re

from trust_scan import code_only


DECL = re.compile(
    r"^\s*(?:@\[[^\]]+\]\s*)?(?:noncomputable\s+)?(?:protected\s+)?"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+([\w.'₀-₉]+)"
)


def declarations(source):
    namespace = []
    scopes = []
    result = []
    for line_number, line in enumerate(code_only(source.read_text()).splitlines(), 1):
        match = re.match(r"^\s*namespace\s+(\S+)", line)
        if match:
            scopes.append(("namespace", len(namespace)))
            namespace.append(match[1])
            continue
        if re.match(r"^\s*(?:noncomputable\s+)?section(?:\s+\S+)?\s*$", line):
            scopes.append(("section", len(namespace)))
            continue
        if re.match(r"^\s*end(?:\s+\S+)?\s*$", line):
            if not scopes:
                raise ValueError(f"Unmatched end at {source}:{line_number}")
            kind, size = scopes.pop()
            if kind == "namespace":
                namespace = namespace[:size]
            continue
        match = DECL.match(line)
        if not match:
            continue
        kind, name = match.groups()
        full_name = (name.removeprefix("_root_.") if name.startswith("_root_.")
                     else ".".join([*namespace, name]))
        result.append({"name": full_name, "kind": "theorem" if kind == "lemma" else kind,
                       "path": str(source), "line": line_number})
    return result


def aggregate_inventory(root=Path(".")):
    modules = re.findall(r"^import (EulerLean\S+)",
                         code_only((root / "EulerLean.lean").read_text()), re.M)
    entries = []
    for module in modules:
        entries.extend(declarations(root / (module.replace(".", "/") + ".lean")))
    return modules, entries


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--names", action="store_true")
    args = parser.parse_args()
    modules, entries = aggregate_inventory()
    if args.names:
        print("\n".join(entry["name"] for entry in entries))
    else:
        print(json.dumps({"modules": len(modules), "declarations": len(entries),
                          "kinds": dict(Counter(entry["kind"] for entry in entries))}, indent=2))

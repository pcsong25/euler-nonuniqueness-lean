# Theorem 1.2 inventory: canonical and aggregate import contexts

On 2026-12-02, the fresh project's aggregate-context audit produced the same
**82,189 distinct declaration names and kinds** as the frozen theorem inventory,
with **19 different module-ownership fields**. There were no added, removed or
kind-changed declarations. All 19 are generated theorems: 15 `eq_1`, one `eq_2`
and three `congr_simp`. Eighteen have project names; the nineteenth is
`Function.Periodic.lift.congr_simp`.

The frozen audit source imports `EulerLean.Euler.Theorem12Actual` and
`Lean.Util.CollectAxioms`. The aggregate audit imports `EulerLean` and
`Lean.Util.CollectAxioms`. Executing the **unchanged frozen audit source against
the same fresh objects** completed with exit 0 and reproduced the entire frozen
TSV **byte-for-byte**, including its module fields:

| Context | Inventory SHA-256 |
|---|---|
| Canonical, 7,090,707 bytes | `c572bf7cd9e6b4574c103cd7b259045aeee1e82138c6c9fb8fdfe5404e838076` |
| Aggregate | `22f5b219df51c8f45fbc40e04fefbfabb77e3f0e01a4a1c8fef9e664ff7b2457` |
| Frozen compressed artifact | `6dc8c5d519188025e41322164cbf7761cc0ecbdaa339d558bb47e0b3f516fbb1` |

Thus changing the import context is sufficient to reproduce these ownership
differences. A build-worker or changed-source explanation is unnecessary for
this observed discrepancy. A source-only DFS estimate did not predict all 19
choices and is not used as the evidence for this conclusion.

## Compiler mechanism and direct expression comparison

The installed pinned Lean 4.33.0 source explicitly supports on-demand equation
and congruence theorems. `Lean/Meta/Eqns.lean` generates equation theorems through
`realizeConst`; `Lean/Meta/CongrTheorems.lean` does the same for `congr_simp`.
`Lean/Environment.lean` permits the same theorem to occur in different modules
when its name, type, universe parameters and theorem metadata agree. Its import
loop assigns `const2ModIdx` with `insertIfNew`, so the returned owner is an
import-context choice among stored copies. The source explicitly says duplicate
theorem proof bodies need not be equal; that compiler rule alone does not prove
their equality here.

The independent [targeted expression receipt](../certificates/evidence/object-context/object-context/TARGETED_EXPR_COMPARISON_RECEIPT.json)
therefore compared all 19 stored declarations directly. The original workspace's
canonical and the fresh project's canonical JSON outputs are identical:
455,495 bytes, SHA-256
`a58a540a5cd83cecc3b7d7ca47ebdb08071a9591aa9ca830aa9a434f5d77175b`.
The fresh aggregate output differs only in those ownership fields. All 19 full
raw `Expr` type and proof-value representations, universe parameters, axiom
sets, and safety/closedness flags agree. This comparison uses derived `Repr`,
including expression metadata, without reduction, alpha-renaming or stripping
metadata; its conclusion does not rely on structural hashes alone.

The [full relocation rows](../certificates/evidence/object-context/object-context/relocations.json.txt)
and [selected object fingerprints](../certificates/evidence/object-context/object-context/OBJECT_PROVENANCE.json)
are retained. The latter includes every available selected public split-object
part. The original probe used current original-workspace objects, whose selected
owners reproduce the frozen inventory; it does not establish that every
original object byte was compiled at the frozen Git revision. Original tracked
production Lean sources had no differences against that revision. This
targeted inspection is separate from full fresh kernel replay.

Installed compiler-source fingerprints used to inspect the mechanism:

| Source | SHA-256 |
|---|---|
| `Lean/Environment.lean` | `ee364e4788ce0560c87f621eeb3c4c3dfec62e8db4e15e099fd80e6adc533b86` |
| `Lean/Meta/Eqns.lean` | `c031884b35f9fab9714ca5bcf1d92bc7d716350a8aaabdf38fb079f5055ea4a0` |
| `Lean/Meta/CongrTheorems.lean` | `2a24eae0954ff67bab815eab23dd595be020c0320086f070bae846947413d2db` |

## Retained release gates

The verifier now runs the exact frozen Scratch audit in its original import
context and requires its complete bytes to equal the decompressed reviewed
inventory. The aggregate audit remains in place for all release roots and all
36 results. Its theorem inventory must have exactly the canonical names and
kinds. Every ownership difference is retained in
`theorem12-module-relocations.json`; applying the complete recorded changes to
the canonical rows must reconstruct the aggregate inventory's exact hash.

The blueprint proof gate additionally requires the canonical hash to match the
actual reviewed compressed/decompressed artifact, the frozen audit-source hash,
and that audit's successful command/log receipt among the executed commands.
It checks the aggregate comparison and relocation receipt fingerprint. No rows
are skipped, no ownership fields are relabeled identical, and no proof mark is
authorized by this investigation alone. The updated checks passed all 66 Python
tests, including adversarial canonical-byte, name/kind, relocation and command
receipt cases. Complete release kernel status remains in its separately
executed certificate.

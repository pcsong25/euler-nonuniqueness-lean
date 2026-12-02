# Trust model

The formal proof is the Lean proof term and its checked dependencies. A certificate records the checks performed on those terms; it is not another proof of Euler nonuniqueness.

The release uses Lean `4.33.0` and the exact public source revisions in `lake-manifest.json`. The first-party source comes from `be1e0bd72a02c235be7976cf669f308792eea52a`. Three comments replace an absolute private checkout path with `LeanPDE`; their original and exported hashes are recorded in [the source manifest](../certificates/SOURCE_MANIFEST.json). No mathematical token was intentionally changed.

## Components and assurance

| Component | Role | How it is checked |
| --- | --- | --- |
| Mathematical definitions and theorem types | Specify the assertion | Human source-to-Lean semantic review, including custom predicates |
| Lean kernel | Checks proof terms against their types | Trusted implementation; fresh replay repeats kernel checking |
| Tactics, elaboration and AI assistance | Construct terms | Their resulting safe proof terms must pass the kernel |
| Imported `.olean` files | Supply declarations and compiled metadata | Exact source pins, matching dependency caches, axiom/body traversal; fresh replay gives additional assurance |
| Public dependency source | Supplies foundational theorems and definitions | Locked revisions and licenses; no private package is required |
| Project build runner | Orders source compilation and records evidence | Reviewed Python, tests, and actual compiler exit codes |
| Dependency traversal | Finds reachable constants in types and bodies | Compared with Lean's `collectAxioms`; opaque bodies explicitly retrieved |
| GitHub Actions | Repeats commands on a separate machine | Logs and checked revision, not badge colour alone |
| Blueprint | Explains mathematical architecture | Declaration existence and semantic approval are separate checks |

The permitted axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`: propositional extensionality, classical choice, and quotient soundness. The observed root axiom sets must equal this set. An additional mathematical axiom, `sorryAx`, or native evaluation axiom causes failure. Axiom-free helper declarations remain acceptable.

`noncomputable` permits classical mathematical constructions; it does not bypass proof checking. Opaque constants are acceptable only with stored checked values. Unsafe or partial declarations reachable from the release roots are rejected by the dependency traversal even though the replay tool itself can skip unsafe implementation declarations.

## Limits

Ordinary compilation checks new project declarations while importing dependency objects. A named `leanchecker` replay rechecks declarations belonging to the selected module against its imported environment. Inspecting every stored dependency body is a different operation from replaying every body into a fresh environment. Reports distinguish these operations explicitly; `--fresh` coverage is claimed only when a successful command and log exist.

The kernel establishes formal derivability. It does not establish that a custom predicate expresses the manuscript's PDE, that the source manuscript has been faithfully transcribed, that the operating system/compiler hardware is flawless, or that the documentation's English claims follow from the types. Those obligations belong to semantic review and reproducibility review.

The independent publication audit has identified a scope qualification for Proposition 4.6. The author has [confirmed its inherited prepared-family and measured-phase scope](../reports/AUTHOR_SCOPE_CLARIFICATION.md). That clarification does not by itself complete the other statement reviews or kernel checks. See [semantic correspondence](SEMANTIC_CORRESPONDENCE.md) and [release readiness](../RELEASE_READINESS_REPORT.md).


The publication tooling also binds split `.olean.server` and `.olean.private` inputs. New compile receipts hash every emitted part; legacy main-only receipts are identified explicitly. Verification snapshots all project, public-cache and toolchain object parts before checking and requires the exact same set and bytes afterward. A successful fresh replay therefore refers to stable recorded kernel inputs. It does not retroactively create compile-time hashes absent from an earlier run.

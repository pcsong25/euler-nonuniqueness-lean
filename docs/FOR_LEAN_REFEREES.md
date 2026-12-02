# Guide for Lean referees

Start with `EulerLean.Euler.theorem12` in [Theorem12Actual.lean](../EulerLean/Euler/Theorem12Actual.lean). Its type is `EulerLean.Euler.Theorem12Target`. Expand that definition in [Definition.lean](../EulerLean/Euler/Definition.lean), then inspect `LagrangianEulerEvolution`, `Theorem12EvolutionConclusions` and `HasPositiveSignedGap`. The theorem introduces only a real exponent `p` and a proof of `1 < p` before constructing its datum and two evolutions.

## Statement hierarchy

The real plane is represented by `ℂ`, with complex volume identified with planar Lebesgue measure. [Plane.lean](../EulerLean/Foundation/Plane.lean) defines the unnormalised kernel. `IsCanonicalVelocity` requires an integrable Biot–Savart convolution and equality with the very velocity used in the trajectory equation and momentum identity. `StrongLpPath` uses genuine `Lp` classes of the same vorticity representative on the closed interval `[0,1]`.

[Flow.lean](../EulerLean/Euler/Flow.lean) specifies measure preservation, measurable almost-everywhere inverses, absolutely continuous trajectories on a common conull set of labels, and the ODE almost everywhere in interior time. `ExactTransport` holds at every closed time. [WeakEquation.lean](../EulerLean/Euler/WeakEquation.lean) specifies the tested momentum equation and divergence. [Definition11Distribution.lean](../EulerLean/Euler/Definition11Distribution.lean) proves equivalence with unrestricted distributional pressure, preserving the supplied velocity and forward/inverse maps and the time-slice vorticity classes.

The positive distinction is not a Boolean tag on solution records. `HasPositiveSignedGap` supplies one smooth compactly supported spatial test, a strictly positive time in `(0,1]`, and a positive signed integral difference. The construction selects `q = max p 3`, fixes one hierarchy scale, takes a finite-cutoff limit, and interpolates to the prescribed `p`.

## Short verification workflow

1. Read [BUILD.md](BUILD.md); install the pinned toolchain and obtain public dependencies and matching Mathlib caches.
2. Inspect the exported source manifest against the frozen revision and verify the comment-only redactions.
3. Run the project source build with an empty project output directory. The direct compiler runner never builds imported dependency sources.
4. Run the four-root verification command from [KERNEL_CERTIFICATE.md](KERNEL_CERTIFICATE.md). Inspect its exit codes, observed axiom sets, root types and dependency inventories.
5. Read the corresponding row in [ALL_36_RESULTS.md](ALL_36_RESULTS.md), and the main theorem section of [SEMANTIC_CORRESPONDENCE.md](SEMANTIC_CORRESPONDENCE.md).

The short path still compiles the complete release source aggregate. It avoids requiring a manual reading of thousands of helper modules. A command that only imports existing objects is not advertised as a fresh source build.

## Complete verification workflow

Reproduce the complete source build, all registered public declaration axiom checks, four release-root traversals, and named module kernel replays. Verify the new theorem closure inventory against the frozen 82,189-row inventory. Inspect the exact elaborated types and expand every custom structure used in the statement. Run the isolated negative controls and the blueprint declaration check. If a fresh-environment replay is recorded, inspect its exact module coverage and logs; it is additional Lean-kernel replay, not an independently implemented kernel.

Use the [trust model](TRUST_MODEL.md) to distinguish imported objects, source compilation, stored-body inspection and fresh replay. [The kernel explanation](KERNEL_CERTIFICATE.md) explains the recorded counts and which evidence supports each claim. [The dependency report](DEPENDENCIES.md) lists all pinned public packages and the committed LeanPDE adaptations. Those adaptations retain original copyright and Apache attribution; the original private library is unnecessary for proof reproduction.

The [36-result table](ALL_36_RESULTS.md) records exact named mappings. It does not turn a historical `AUDITED` label into a new semantic approval. In particular, inspect Proposition 4.6's `AtScale`, `Result`, `SignedContacts`, `Admitted`, and `Prepared` definitions before assessing correspondence with the printed proposition. The main theorem's cascade uses its own constructive finite-shooting chain, rather than depending on the later named `proposition_4_6` wrapper.

## Blueprint checks

The blueprint's `\lean` entries identify declarations. `\uses` records the mathematical architecture, not necessarily the full elaborator import graph. `\leanok` is a semantic completion assertion and must have an approved correspondence record. A name existing in the environment is necessary but insufficient. The public release must not claim an entirely green blueprint while source-scope questions remain open.

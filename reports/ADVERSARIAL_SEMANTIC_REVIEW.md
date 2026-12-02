> Historical initial review. The Proposition 4.6 source-interpretation question below was subsequently resolved by the author: it inherits the prepared Section 6.2 and admitted-phase restrictions. See [the clarification](AUTHOR_SCOPE_CLARIFICATION.md) and the updated [semantic correspondence](../docs/SEMANTIC_CORRESPONDENCE.md). This does not turn the initial read-only review into a full proof-subclosure audit.

# Adversarial semantic review of frozen Euler release

Reviewed source: `be1e0bd72a02c235be7976cf669f308792eea52a`.
Review method: read-only `git show` of frozen source and reports; no Lean build, kernel replay, axiom print, original-file edit, or private-library access. This is a targeted independent statement/proof-assembly review, not a fresh certificate of the entire dependency closure.

## Result

I found no semantic weakening in the expanded Theorem 1.2 target or the Definition 1.1 distribution-pressure equivalence. The supplementary Proposition 4.6 has a material source-scope qualification: its actual continuation/crossing conclusions require measured phase admission and its universal family is the prepared Section 6.2 family. Those restrictions are explicit in Lean and acknowledged in its independent audit. They should not be represented as an unqualified certification of every reading of the printed, separately quantified Proposition 4.6. Whether the manuscript's phrase “active finite step” implicitly imports the page 39 phase hypothesis is an unresolved source interpretation, not a Lean-kernel question. I have not established that the existential main theorem is wrong, that a phase oracle is assumed in its construction, or that any custom axiom is reachable.

## Findings

### H1 — Exact source scope of Proposition 4.6 remains qualified (high for an “all 36 exact results” publication claim)

The printed Proposition 4.6 (PDF p.38; `paper/source-extracted.txt:2542–2547`) states strict improvement and first-stop alternatives on an active finite step, and says quiet-box persistence yields the positive and outgoing crossings before their deadlines. Definition 4.1 on p.29 describes active steps without an explicit phase-admission condition (`source-extracted.txt:1779–1783`). Its active-comparison clause includes a provisional positive lower bound, to be initialized later (`:1821–1841`).

The actual Lean output is narrower than an unconditional reading of that sentence:

* `EulerLean/Patch/BootstrapContinuationOnScale.lean:15–23`: `Result` gives `Continuation`, but the boundary conclusion is under `SignedContacts`; its time-one conclusion requires both `SignedContacts` at every encountered contact and `QuietAt` at every time.
* `EulerLean/Patch/BootstrapClosedStopAlternatives.lean:26–28`: `Continuation` is `earlier regimes -> SignedContacts -> Regime ∧ Reopens`.
* `EulerLean/Patch/BootstrapSeparateStageDeadlines.lean:79–85`: `Both` requires an actual donor, a regime at donor time, and **`Admitted h n te`** before quiet persistence yields either deadline conclusion.
* `EulerLean/Patch/BootstrapSingleStepAdmission.lean:15–17`: `Admitted` is the actual measured relative phase lying in `[psiMinus,psiPlus]` modulo π, with the donor's actual direction and the anchored original quiet phase.
* `EulerLean/Patch/BootstrapOriginalRegimeAtContact.lean:18–21`: `SignedContacts` is the same admission at all active contacts after the entrance allowance.
* `EulerLean/Patch/BootstrapRegimeComparison.lean:38–41`: `Active` itself only requires ordinary index, actual adjacent outgoing option, elapsed time and receiving chart. It does **not** include phase admission.

This is an honest, nontrivial phase-conditioned result. Page 39 explicitly adds precisely this phase hypothesis in Proposition 5.1 (`source-extracted.txt:2636–2655`). Page 38 invokes Proposition 5.6 in its statement and proof, and the positive signed lower bound cannot be expected for every direction; these support the auditors' inherited-hypothesis interpretation. The independent report itself says “prepared finite family on an admitted active step” (`reports/NATIVE_PROPOSITION46_INDEPENDENT_REVIEW.md:3`) and explicitly says simultaneous continuation requires admission at encountered contacts (`:11`). Therefore it does not secretly prove the stronger unqualified assertion.

Unresolved: the release needs a precise source-to-formal statement identifying whether the page 39 hypothesis is part of the exact source Proposition 4.6. The current roots alone do not prove `Prepared ∧ QuietAt everywhere -> SignedContacts everywhere`, nor should that be asserted for arbitrary top rotations. A mathematical reconciliation or an explicitly qualified manuscript-verification claim is required before certifying all 36 literal statements. No source or Lean repair was attempted.

### H2 — Proposition 4.6 is specialized to the prepared Section 6.2 initialization (medium/high, depending on intended source generality)

`EulerLean/Patch/Proposition46.lean:20–24` quantifies its universal result only after `Prepared h C.BRef (r.orbit r.Ta) ψ`. `BootstrapFinitePair.lean:44–48` identifies that preparation with one quiet box vector and a single rotated top configuration. `QuietHierarchyEulerParameterFamily.lean:59–61` fixes all original quiet phases, stable variables and offsets at zero; `TriggeredHierarchyInitialData.lean:41–44` rotates only the finest configuration. This matches the initialization printed on PDF p.68, not arbitrary common lower phases allowed in the separate Proposition 5.1 on p.39. I found no general-initial-phase version of this particular Proposition 4.6 root in the inspected assembly.

This is not vacuous: `BootstrapInitialRegime.lean:17–34` constructs an actual regular finite Euler pair for every quiet parameter and top rotation, and `:48–53` states the realized initial regime. `Proposition46.realize` (`Proposition46.lean:28–36`) consumes the proved `AtScale`, constructs exactly those centers and regular histories, and applies its universal prepared-pair clause. The `valid` premise of `realize` is discharged by `proposition_4_6` at a selected scale; it is not an axiom or standalone proof of unconditioned crossings.

### M1 — Some release prose omits these hypotheses (medium documentation risk)

`reports/BOOTSTRAP_CONTINUATION_ON_THE_SELECTED_SCALE.md:7` says quiet control gives both crossings and that at time one every receiver has both crossings. These conclusions need the admission conditions displayed above. The more careful independent review does state them. The later `reports/MANUSCRIPT_VERIFICATION.md` likewise needs to retain the prepared/admitted scope whenever making an exact-all-results claim.

### M2 — Verification summary is later than the frozen release (low provenance issue)

`reports/MANUSCRIPT_VERIFICATION.md` exists in the current working checkout but **does not exist at frozen commit be1e0bd** (`git show be1e0bd:reports/MANUSCRIPT_VERIFICATION.md` fails). It names be1e0bd as proof revision and reports a later detached clean certificate. It must be treated as later evidence about that revision, rather than a document contained in the certified source snapshot. This alone is not a mathematical error.

## Independently checked positive evidence

* The actual PDF on disk equals the frozen Git blob `5871a910d216f6c9fdb09e94fd4c3f909c660c0d`, SHA-256 `cd8b2f88c5a4be282cc967b8aea80a217043018fedc9aaaf56918a551def52f2`. I used its tracked page extraction; I did not freshly render PDF pages. The source metadata says 92 pages, arXiv:2610.40553v1. PDF p.2 conventional normalization and p.3 normalized kernel are explicitly distinguished by `paper/SOURCE.md`.
* `EulerLean/Euler/Theorem12Actual.lean:36–40` proves the unchanged `Theorem12Target`; `Definition.lean:162–168` expands to every real p>1, one common compactly supported real datum in L1∩Lp, and two evolutions with common signed observation. No extra construction, phase, crossing or convergence hypothesis appears in the main target.
* `Definition.lean:35–40,50–80,84–100,141–157`: actual norm-topology paths, integrable canonical convolution at every closed time, actual Euler/flow fields, local strong L2 continuity, renormalization and all initially finite norms/Casimirs, and one actual real smooth compactly supported test with positive signed gap at one t∈(0,1]. These are not aliases for True.
* `Foundation/Plane.lean:14–17,41–42`: plane=ℂ as real Euclidean plane, perp=i*z, kernel=(normSq z)^(-1) • perp z. No 1/(2π).
* `Euler/Flow.lean:24–30,50–66`: per-time actual measure-preserving inverses; a common conull set of labels has AC trajectories, identity initial map and actual ODE a.e.; exact transport is every closed time, a.e. label.
* `Euler/WeakEquation.lean:44–101`: real derivatives, actual quadratic momentum density plus pressure, explicit local/tested integrability, all smooth compact interior tests, and divergence. No forcing or totalized nonintegrable integral shortcut is present in these definitions.
* `Euler/Definition11Distribution.lean:16–29` keeps literal u/X/Y and per-time vorticity classes. `DistributionPressureSource.lean:23–38,71–75` uses genuine scalar mathlib distributions on the open slab and true spatial divergence tests. The converse `DistributionPressureReconstruction.lean:532–556,585–601` constructs function pressure for the same canonical u from the unrestricted distribution hypothesis; it does not assume the desired pressure conclusion.
* Actual main finite cascade is separate from supplementary Prop46. `Patch/CofinalOriginalAmplification.lean:31–42,64–76` chooses one L before all cutoffs and constructs `Data`, `Initial` and `Selected` via earlier theorems. `OriginalAmplificationFiniteShooting.lean:116–146` retains one `shoot x=x−φ(0)−π/4` through the descent. `OriginalAmplificationTrace.lean:18–38` nests subintervals without changing that shoot; `OriginalAmplificationAdvance.lean:69–99` derives the next admission from a restricted measured phase window. Thus I found no per-step retuning or externally assumed cascade in this inspected assembly.
* `OriginalCommonEulerLimit.lean:15–40` assembles the actual finite-instability hypotheses from constructed families. `OriginalProposition68.lean:22–39` supplies the real common compact disk datum; `Theorem12Actual.lean:23–33` calls it with q=max(p,3); `FiniteInstabilityWitness.lean:40–59` calls Proposition61 compactness and converts to p while retaining the common test and signed gap.

## All 36 ledger mappings

These are location mappings, **not** 36 newly completed independent statement audits. Every frozen ledger row is labelled AUDITED. The four roots and their directly expanded predicates were reviewed in detail above; other rows were located and their existing audits consulted selectively.

| Manuscript result (PDF page) | Frozen declaration/source location |
|---|---|
| Definition 1.1 (3) | `EulerLean.Euler.definition11_iff_distribution_momentum`, `EulerLean/Euler/Definition11Distribution.lean:16` |
| Theorem 1.2 (3) | `EulerLean.Euler.theorem12`, `EulerLean/Euler/Theorem12Actual.lean:36` |
| Proposition 2.1 (12) | `EulerLean.Vortex.proposition_2_1`, `EulerLean/Vortex/Proposition21.lean:50` |
| Proposition 2.2 (14) | `EulerLean.Vortex.proposition_2_2`, `EulerLean/Vortex/Proposition22.lean:204` |
| Lemma 2.3 (16) | `EulerLean.Vortex.lemma_2_3`, `EulerLean/Vortex/Lemma23.lean:76` |
| Proposition 2.4 (17) | `EulerLean.Vortex.proposition_2_4`, `EulerLean/Vortex/Proposition24.lean:148` |
| Lemma 3.1 (22) | `EulerLean.Scales.lemma_3_1`, `EulerLean/Scales/Lemma31.lean:90` |
| Lemma 3.2 (24) | `EulerLean.Patch.lemma_3_2`, `EulerLean/Patch/Lemma32.lean:36` |
| Lemma 3.3 (25) | `EulerLean.Patch.lemma_3_3`, `EulerLean/Patch/Lemma33.lean:36`; finite-budget variant `Lemma33FiniteBudget.lean:22` |
| Lemma 3.4 (26) | `EulerLean.Patch.lemma_3_4`, `EulerLean/Patch/SourceDifferenceEstimate.lean:52`; C1 variant `SourceDifferenceEstimateC1.lean:25` |
| Definition 4.1 (28) | `EulerLean.Patch.Definition41.Regime`, `EulerLean/Patch/Definition41.lean:96` |
| Lemma 4.2 (30) | `EulerLean.Patch.Lemma42Definition41.eventually_all_cutoffs`, `EulerLean/Patch/Lemma42Definition41.lean:189` |
| Proposition 4.3 (33) | `EulerLean.Patch.proposition_4_3`, `EulerLean/Patch/Proposition43.lean:48` |
| Proposition 4.4 (35) | `EulerLean.Patch.proposition_4_4`, `EulerLean/Patch/Proposition44OnRegime.lean:122` |
| Proposition 4.5 (37) | `EulerLean.Patch.Proposition45.eventually_all_cutoffs`, `EulerLean/Patch/Proposition45.lean:14` |
| Proposition 4.6 (38) | `EulerLean.Patch.proposition_4_6` / `Proposition46.realize`, `EulerLean/Patch/Proposition46.lean:40,28` |
| Proposition 5.1 (39) | `EulerLean.Patch.proposition_5_1`, `EulerLean/Patch/Proposition51.lean:104` |
| Proposition 5.2 (40) | `EulerLean.Patch.proposition_5_2_measured`, `EulerLean/Patch/Proposition52Measured.lean:100`; arbitrary-lower-phase zero-impulse variant `:47` |
| Lemma 5.3 (41) | `EulerLean.Patch.lemma_5_3`, `EulerLean/Patch/Lemma53.lean:51`; general `SourceOutgoingPairComparison.exists_constants`, `SourceOutgoingPairComparison.lean:110` |
| Lemma 5.4 (46) | `EulerLean.Patch.lemma_5_4`, `EulerLean/Patch/Lemma54.lean:14` |
| Proposition 5.5 (52) | `EulerLean.Patch.proposition_5_5`, `EulerLean/Patch/Proposition55.lean:117` |
| Proposition 5.6 (55) | `EulerLean.Patch.proposition_5_6`, `EulerLean/Patch/Proposition56.lean:94` |
| Lemma 5.7 (59) | `EulerLean.Patch.lemma_5_7`, `EulerLean/Patch/Lemma57.lean:140` |
| Lemma 5.8 (60) | `EulerLean.Patch.lemma_5_8`, `EulerLean/Patch/Lemma58.lean:44` |
| Lemma 5.9 (61) | `EulerLean.Patch.lemma_5_9`, `EulerLean/Patch/Lemma59.lean:19` |
| Lemma 5.10 (62) | `EulerLean.Patch.lemma_5_10`, `EulerLean/Patch/Lemma510.lean:29`; general phase `Lemma510AtPhase.lean:16` |
| Proposition 6.1 (63) | `EulerLean.Euler.Proposition61.target`, `EulerLean/Euler/Proposition61.lean:105` |
| Lemma 6.2 (63) | `EulerLean.Euler.Lemma62.exists_global`, `EulerLean/Euler/Lemma62.lean:111` |
| Lemma 6.3 (64) | `EulerLean.Euler.SourceVelocityCompactness.exists_limit`, `EulerLean/Euler/SourceVelocityCompactness.lean:94` |
| Lemma 6.4 (65) | `EulerLean.Euler.lemma_6_4`, `EulerLean/Euler/Lemma64.lean:21` |
| Lemma 6.5 (66) | `EulerLean.Euler.lemma_6_5`, `EulerLean/Euler/Lemma65.lean:42` |
| Corollary 6.6 (67) | `EulerLean.Euler.FiniteDiskEulerContinuity.canonical_tags`, `EulerLean/Euler/FiniteDiskEulerContinuity.lean:185`; `FiniteDiskCrossingNeighborhood.local_crossings`, `FiniteDiskCrossingNeighborhood.lean:98` |
| Proposition 6.7 (68) | `EulerLean.Patch.OriginalProposition67Global.exists_family`, `EulerLean/Patch/OriginalProposition67Global.lean:108` |
| Proposition 6.8 (72) | `EulerLean.Patch.OriginalProposition68.exists_instability`, `EulerLean/Patch/OriginalProposition68.lean:22`; `OriginalCommonEulerLimit.exists_family`, `OriginalCommonEulerLimit.lean:15` |
| Lemma 6.9 (72) | `EulerLean.Patch.ShapeStatistic.statistic_formula/statistic_eq_max/permutation_invariant`, `EulerLean/Patch/ShapeStatistic.lean:118,114,155`; `ShapeStatisticBounds.exists_matching_bound`, `ShapeStatisticBounds.lean:236` |
| Proposition 6.10 (73) | `EulerLean.Patch.OriginalFixedEulerObservable.exists_family`, `EulerLean/Patch/OriginalFixedEulerObservable.lean:16` |

## Limits of this review

No fresh Lean type-check, axiom print, transitive-body traversal or private-source audit was authorized/performed. I do not independently affirm 82,189/59,092/79,970/71,669 declaration-closure counts, standard-only axiom leaves, 52/48 opaque-body counts, all 36 source statements, or all Section 7 analytic proofs based on this read-only pass. Those remain supported by existing certificates subject to the parent's independent reproduction. There is no new evidence here of hidden contradiction or a forbidden axiom, but such global absence is not established merely by inspecting the four root statements.

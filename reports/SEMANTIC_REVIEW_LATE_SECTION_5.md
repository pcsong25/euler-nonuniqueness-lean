# Statement review: Lemmas 5.7–5.10

Review object: frozen proof `be1e0bd72a02c235be7976cf669f308792eea52a`, unchanged mathematical tokens in this export, and original PDF SHA-256 `cd8b2f88c5a4be282cc967b8aea80a217043018fedc9aaaf56918a551def52f2`. The primary reviewer directly read the formal statements and critical predicates and visually inspected rendered PDF pages 59–62. Existing audit prose was not treated as the mathematical definition. This is a statement-correspondence review, not a new reading of every proof dependency or a new kernel replay.

## Lemma 5.7 — absolute error, PDF pages 59–60

`EulerLean.Patch.lemma_5_7` in `EulerLean/Patch/Lemma57.lean:140` chooses an error function before the requested accuracy and before every horizon, cutoff, index, pair and crossing. Its supremum over levels tends to zero as the single hierarchy scale increases. A genuine common `Definition41.Regime`, `n<N`, and an actual first positive section yield the actual donor outgoing time, ordering, exact signed difference `hStar`, and absence of an earlier positive hit.

In donor-relative time `s=(t-te)/tau_n`, the statement requires interval integrability and bounds the sum of the integral of `|V|+|A-1|` and the supremum of `|V|+|A-1|+‖offset‖`. The offset is already normalized by `d_n`. This is the printed estimate, rather than an error proportional to the incoming discrepancy. The same crossing has `(U,V,A,offset)` within arbitrary accuracy of `(hStar,0,1,0)` and all four centered normalized centroids close to the same isolated state after matching rotation.

`allowance` and `sup_allowance_tendsto` in the same module show that the error has no dependence on cutoff, chosen history or incoming discrepancy. The allowance proof explicitly establishes the bounds needed for the real supremum, avoiding an interpretation based on an unbounded/default supremum. `on_positive` retains the full physical patch age through `BootstrapCrossingIntegral.eventually_age`.

**Decision:** statement correspondence approved on the source's supplied positive-crossing/common-regime hypotheses. It does not construct that crossing by itself; the source likewise takes the crossing from the joint closure.

## Lemma 5.8 — outgoing arc and transversality, PDF pages 60–61

`EulerLean.Patch.lemma_5_8` in `EulerLean/Patch/Lemma58.lean:44` chooses one section-neighborhood width before accuracy, scale, all cutoffs and levels. For every available stopped prefix after the positive hit it gives uniform closeness to the same rotated isolated configuration and strict distance inside the arc tube. When the tested interval includes the fixed section neighborhood, it supplies a unique first outgoing crossing, elapsed normalized time close to `r.Ta`, and four-centroid discrepancy tending to zero.

The derivative conclusion concerns the stored physical section coordinate: its lower bound is `(d_n²/tau_n)*(gstar/4)`. This is the correct scaling of the quadratic radius coordinate `R`; it is not an unsupported derivative assertion about a substitute trajectory. `Lemma58.physical_jet` proves the change of variables. The crossing is unique on the tested interval and lies strictly before its endpoint.

The native theorem makes interval availability explicit. The source's stronger-sounding continuation language is its local stopped-prefix argument: closeness excludes the tube boundary, and the transverse band forces a hit when that band remains available. Availability through the legitimate stage deadline in the prepared construction is supplied by the joint continuation, specifically `Proposition46.AtScale` and `BootstrapSeparateStageDeadlines.Both`; it must not be erased from the public explanation. The combination uses the very same pair, positive hit and stopped interval. It does not claim a hit beyond an unrelated earlier legitimate shooting stop.

**Decision:** statement correspondence approved for this explicitly explained local stopped-interval formulation and its joint-continuation application. No standalone unconditional future-horizon claim is attributed to `lemma_5_8` alone.

## Lemma 5.9 — absolute outgoing clock, PDF pages 61–62, equation (5.26)

`EulerLean.Patch.lemma_5_9` in `EulerLean/Patch/Lemma59.lean:19` fixes comparison parameters, then `Cz>0` and a discrepancy allowance before the requested error, scale and all indices/cutoffs. It assumes actual common-regime histories, original common lower disks, initially zero signed impulses, the original adjacent-line gap and an actual outgoing section. It constructs the matching donor and positive times and the actual continuous phase/graph data on their interval.

`BootstrapOriginalLowerData.Data` permits a separate real initial angle and physical center at every lower level; it is not merely the zero-phase prepared family. `BootstrapSignedSectionTime.phase` is the actual donor outgoing angle plus the receiver phase at donor time, plus `pi/4`, minus twice the argument of the true line of centers. The admitted representative belongs to the original increasing interval modulo `pi`.

Expanding `BootstrapMeasuredSectionClock.predicted` gives exactly

`r_n*(te/tau_(n+1)) + ell_n/lambda + Ctime - log(H(psi_n))/lambda`,

where `Ctime=(log(hStar)-delay(hStar))/lambda+r.Ta`. The statement pays `2*Cz/(lambda*mStar)*zeta_max + tol`, retaining the incoming `O(zeta)` timing error and an arbitrarily small error uniform in index, cutoff and histories. The quantifier over `zeta_max ∈ [zeta,zeta0]` is the explicit source small-discrepancy condition; the estimate is not asserted for large incoming errors. `mStar ≤ H(psi_n)` supplies the positive logarithmic margin. Absolute donor age remains in the first term, with the printed minus sign on the logarithm.

**Decision:** statement correspondence approved, including the original phase interval, order of choices, time origin and quantitative incoming-discrepancy price.

## Lemma 5.10 — direction, PDF page 62, equation (5.27)

The mapping must include both `EulerLean.Patch.lemma_5_10` (`Lemma510.lean:29`) and `EulerLean.Patch.lemma_5_10_at_phase` (`Lemma510AtPhase.lean:16`). The former treats the actual prepared zero-phase family. The latter restores arbitrary original lower initial angle `phi` with the printed initial chart values; this companion prevents a silent zero-phase specialization of the named source result.

The general conclusion gives a real lift `Theta` of the actual outgoing direction with

`|Theta - (phi - tout/tau_n + phaseShift)| < epsilon`,

and both full four-centroid and source discrepancy errors below `epsilon`. `phaseShift=r.Ta+P(hStar)+arg(baseDirection)` is fixed from the isolated reference before the hierarchy scale and indices. The physical outgoing time `tout` includes the inherited donor age; the `O(zeta)` time perturbation is retained in that time rather than incorrectly replaced by its model prediction.

`BootstrapScatteringDirection.Auxiliary` is an actual isolated forward orbit with nonzero asymptotic dipole velocity and limiting velocity identity. The theorem identifies `Circle.exp Theta` with its `ExitMap.exitDirection`, rather than defining the outgoing angle to be the desired formula. `BootstrapPrimitiveChartHistory.Data` supplies an actual absolutely continuous real phase, reconstructs the same physical axes and pays the derivative/integral error of `theta+s-P(U)` from physical time zero. The general-phase proof handles different real representatives by constructing a nearby lift; it does not assume a globally continuous principal argument. Continuous parameter-family lifts used later are separately supplied by `BootstrapContinuousScattering.original_family`.

**Decision:** statement correspondence approved for the combination of the base and arbitrary-phase declarations, with actual physical time and genuine outgoing direction preserved.

## Review boundary

All four approvals concern mathematical statements and the explicitly described combinations. They do not certify a full independent rereading of analytic subproofs. New compiled type, axiom, closure and replay evidence must still pass separately. This review changed neither the manuscript nor any production Lean statement or proof.

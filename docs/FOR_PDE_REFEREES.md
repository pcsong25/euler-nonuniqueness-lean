# Guide for PDE referees

The central Lean assertion is [`EulerLean.Euler.theorem12`](../EulerLean/Euler/Theorem12Actual.lean#L36), corresponding to [Theorem 1.2 on PDF page 3](https://arxiv.org/pdf/2610.40553v1#page=3). It asserts existence for every finite real `p>1` of one compactly supported real `L¹∩Lᵖ` datum and two canonical, unforced whole-plane Euler evolutions on `[0,1]`, distinguished by one smooth compactly supported signed vorticity observation at a positive time. The datum may depend on `p`.

Start with the actual [`Theorem12Target`](../EulerLean/Euler/Definition.lean#L162) and expand its evolution and observation predicates. The [semantic correspondence guide](SEMANTIC_CORRESPONDENCE.md) records the critical expansions, direct inspection results and remaining limits. This publication does **not** treat a green build as a proof that every named Lean statement has the manuscript's mathematical meaning. The inherited prepared-family and admitted-phase scope of Proposition 4.6 is explicitly documented below and was confirmed by the author.

## Normalization and the solution concept

The real plane is represented by `ℂ`; all differential calculus is over `ℝ`. [`kernel`](../EulerLean/Foundation/Plane.lean#L42) is `x⊥/|x|²`, without `1/(2π)`. The corresponding tested [physical curl identity](../EulerLean/Euler/CanonicalCurl.lean#L151) is `curl u=2πω`. The manuscript's p.2 background conventional normalization is distinguished from the normalized convention introduced on p.3.

The same vorticity representative supplies both strong `Lp` paths, the canonical convolution and exact transport. The same velocity supplies that convolution, the trajectory ODE and the unforced momentum equation. The [flow predicate](../EulerLean/Euler/Flow.lean#L50) orders its quantifiers deliberately: a common conull label set has absolutely continuous trajectories satisfying the ODE a.e. in time, whereas inverse identities and transport hold at each time a.e. in space. The [weak equation](../EulerLean/Euler/WeakEquation.lean) uses genuine smooth compact tests in the open spacetime slab and explicit integrability. Local strong `L²` continuity is a conclusion, not an assumption of a bounded approximation argument silently substituted for it.

[`definition11_iff_distribution_momentum`](../EulerLean/Euler/Definition11Distribution.lean#L16) addresses the pressure convention. It retains the velocity and both flow maps literally and the vorticity class at each closed time. Its source side permits an unrestricted scalar distributional pressure. The converse [constructs a function pressure](../EulerLean/Euler/DistributionPressureReconstruction.lean#L532) for that same canonical velocity. This is an existence equivalence for the pressure convention, not an assertion that every distributional gauge is itself a time function.

## The finite mechanism to inspect

The construction uses `q=max(p,3)`. A single sufficiently large `L` fixes the infinite radius/circulation sequence before any cutoff tends to infinity. The finite disk data consist of four components of signs `(+,+,−,−)` at each scale. A perturbation affects only the finest configuration, and all original transported tags remain in the velocity after their own outgoing sections.

The isolated four-vortex saddle supplies the rate `λ=2√2`. The signed remote second moment produces

\[
H(\psi)=2\bigl(\sqrt2\cos(2\psi)+\sin(2\psi)\bigr).
\]

This is an actual [Lean definition](../EulerLean/Vortex/SignedCoefficient.lean#L23). Its sign matters: the positive crossing argument uses the increasing interval where `H` ranges from `e⁻¹²` to `1`, modulo `π`. The measured [clock law](../EulerLean/Patch/OriginalPhysicalPhaseRestriction.lean#L47) retains `−λ⁻¹ log H`; combining it with the outgoing direction law gives the phase recurrence used to select the next interval of the **original** top rotation.

There are two finite choices. A finite box/no-retraction argument selects quiet initial unstable coordinates. The triggered datum then replaces only the finest four disks with one rotated outgoing-section configuration. The later descent restricts intervals of this original input. Inspect [`CofinalOriginalAmplification.exists_family`](../EulerLean/Patch/CofinalOriginalAmplification.lean#L31), [`OriginalAmplificationFiniteShooting.eventually_select`](../EulerLean/Patch/OriginalAmplificationFiniteShooting.lean#L64), [`OriginalAmplificationAdvance`](../EulerLean/Patch/OriginalAmplificationAdvance.lean#L69) and [`OriginalAmplificationTrace.retain`](../EulerLean/Patch/OriginalAmplificationTrace.lean#L18). The last theorem uses nested intervals and one unchanged `shoot` function. It does not choose a fresh physical phase after each transition.

## Why the technical patch estimates matter

The three Section 7 estimates are not replaced by an assumed concentration field in the final target. Their public entry points are:

| Manuscript | Lean entry point | Mathematical role |
|---|---|---|
| Lemma 3.2 p.24; proof §7.1 pp.75–80 | [`EulerLean.Patch.lemma_3_2`](../EulerLean/Patch/Lemma32.lean#L36) | Concentration in the translating and rotating frame, with a quantified rotation-defect budget; variance/deficit, 24th moment, support and centroid error are outputs. |
| Lemma 3.3 p.25; proof §7.2 pp.80–81 | [`EulerLean.Patch.lemma_3_3`](../EulerLean/Patch/Lemma33.lean#L36) | Neutral-pair concentration with separate control of translation and pair separation, using exterior costs on provisional separation prefixes. |
| Lemma 3.4 pp.26–27; proof §7.3 pp.81–89 | [`EulerLean.Patch.lemma_3_4`](../EulerLean/Patch/SourceDifferenceEstimate.lean#L52) | Relative comparison of two histories from the same original centered disk. Both graphs are constructed; their proportional difference drives far-field and observer error estimates. |

In the third lemma the [input history](../EulerLean/Patch/WienerSourceContract.lean#L22) states transport, original disks, provisional support and smooth exterior control. The [output](../EulerLean/Patch/SourceDifferenceEstimate.lean#L28) contains the analytic graph and Dini estimates. The [physical field conclusion](../EulerLean/Patch/WienerSourceHistoryFields.lean#L23) retains the smaller `η⁴ΔA` observer contribution after cancellation on the same disk. This distinction matters: an absolute `O(η²)` shape error would not by itself pay the much smaller interscale forcing.

The patch ages remain physical ages. The concentration lemmas use `spre+t`, and the hierarchy applies them with the elapsed age inherited at entry. Their support formula contains the `2/9` and `2/5` powers, leading to the hierarchy's `η^(1/45)` bound on its allowed horizon. Passing from chart to arc to pair stage does not reset the age or redefine the tags.

The direct review for these guides inspected the three public statements, transparent history/conclusion predicates and selected assembly. It did not independently reread every energy, moment, contour, Fourier and compact-prefix continuation proof in their subclosures. A referee should distinguish this remaining analytic review work from the existence of a kernel-checked declaration.

## Joint stopping and the Proposition 4.6 qualification

The [common regime](../EulerLean/Patch/Definition41.lean#L96) includes geometry and the signed scalar comparison for the same actual histories on the same horizon. Small-chart, compact-arc and neutral-pair bounds have ordered allowances. The intended continuation excludes an accidental geometric failure at the same first time that the signed comparison is being improved.

The supplementary [`EulerLean.Patch.proposition_4_6`](../EulerLean/Patch/Proposition46.lean#L40), source p.38, constructs a common scale for all cutoffs and all prepared finite data. [`Proposition46.realize`](../EulerLean/Patch/Proposition46.lean#L28) gives actual regular finite Euler histories for each prescribed quiet-box vector and top rotation. Its existence is not an assumed crossing.

Its positive-growth conclusions are conditional. [`Both`](../EulerLean/Patch/BootstrapSeparateStageDeadlines.lean#L79) requires the actual measured donor phase to be [`Admitted`](../EulerLean/Patch/BootstrapSingleStepAdmission.lean#L15), and its [global continuation output](../EulerLean/Patch/BootstrapContinuationOnScale.lean#L15) requires admission at the active contacts in addition to quiet persistence. The prepared family also has the zero lower initial phases of Section 6.2, p.68.

Page 39 explicitly gives the signed phase hypothesis in Proposition 5.1; the p.38 proof invokes the later signed estimate. However, the p.38 standalone statement says quiet persistence yields both crossings without displaying that hypothesis, and the source's preceding active-step description does not explicitly include it. The author has explicitly [confirmed the inherited restrictions](../reports/AUTHOR_SCOPE_CLARIFICATION.md): prepared Section 6.2 initial data and the admitted measured phase of Proposition 5.1 are part of the intended scope. The [semantic guide](SEMANTIC_CORRESPONDENCE.md#proposition-46-inherited-source-scope-clarified-by-the-author) records approval of the expanded statement under precisely that reading. It gives no unconditioned positive-crossing assertion for arbitrary rotations. The clarification resolves source interpretation; it does not alone certify proof correctness. No mathematical source or Lean proof was changed.

This does not by itself invalidate the existential main theorem. Its earlier finite shooting construction separately derives admission on retained intervals of the original parameter and obtains the actual crossings. It does not call the later supplementary root as an extra premise.

## Global finite solutions and the limiting argument

[`EulerLean.Patch.OriginalProposition67Global.exists_family`](../EulerLean/Patch/OriginalProposition67Global.lean#L108), source Proposition 6.7 pp.68–71, fixes one scale before all `N≥1` and supplies both finite amplification and global forward bounded-vorticity extensions. Inspect [`PhysicalData`](../EulerLean/Patch/OriginalProposition67.lean#L27) for the quiet bounds, signed index-zero gap and original physical confinement, and [`GlobalData`](../EulerLean/Patch/OriginalProposition67Global.lean#L45) for the all-horizon PDE/flow laws, extension of the same unit-interval fields, transported support images and signed partition. The expanded [`PhysicalLaws`](../EulerLean/Euler/GlobalBoundedEulerPhysicalLaws.lean#L21) states the unscaled flow, canonical convolution and actual tested PDE on every `(0,T) × ℂ`. Ambient fields defined for real times are not the sole evidence for globality.

As the cutoff grows, translation continuity for finitely many disks and a summable tail produce one common compact datum. The actual [fixed-observable construction](../EulerLean/Patch/OriginalFixedEulerObservable.lean#L16), source Proposition 6.10 pp.73–74, selects a single real smooth compact test on a common subsequence. The observation times have one strictly positive lower bound. [`OriginalCommonEulerLimit.exists_family`](../EulerLean/Patch/OriginalCommonEulerLimit.lean#L15) packages the actual finite hypotheses, rather than supplying an assumed limiting solution.

The compactness argument must preserve exact transport. [`EulerLean.Euler.lemma_6_4`](../EulerLean/Euler/Lemma64.lean#L21), source pp.65–66, constructs and compares genuine Sobolev regular Lagrangian flows. Its [inverse-convergence predicate](../EulerLean/Euler/Compactness.lean#L69) has one sequence index valid for every terminal time in `[0,1]`, for fixed spatial ball and convergence tolerances. This uniformity permits the inverse-composition argument yielding strong time continuity and exact transported vorticity. The [compactness conclusion](../EulerLean/Euler/Compactness.lean#L150) retains both inverse flows, one common extraction, the actual unforced limit and the same positive signed observation.

The final [witness assembly](../EulerLean/Euler/Theorem12Actual.lean#L17) invokes the finite construction at `q=max(p,3)`, applies [`Proposition61`](../EulerLean/Euler/Proposition61.lean#L105), and [converts the exponent](../EulerLean/Euler/FiniteInstabilityWitness.lean#L40) while retaining the fields and common observation. This direct assembly was inspected for these guides. The complete inverse-flow, global bounded-solver and analytic pressure subclosures were not each independently reread in full.

## How to interpret the evidence

A transitive kernel replay and axiom audit answer whether the displayed Lean proposition follows from the permitted foundations, including all imported proof bodies. A semantic review answers whether that proposition says what the manuscript says, with the correct quantifiers, normalization, PDE, time scope and hypotheses. Neither answers the other's question.

The direct source review found no weakening in the expanded Theorem 1.2 target or Definition 1.1 pressure equivalence. It records the author-confirmed Proposition 4.6 qualification and did not independently complete all analytic proof reviews. Use the release's reproducible kernel artifacts for formal trust claims and the actual source declarations for mathematical scope. Historical PASS prose and the 36-row ledger alone do not settle an exact-source claim.

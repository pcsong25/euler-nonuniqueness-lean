# Independent statement review: ten results in Sections 4–5

Reviewed on 2 December 2026 against source revision `be1e0bd72a02c235be7976cf669f308792eea52a` and the supplied 92-page PDF, SHA-256 `cd8b2f88c5a4be282cc967b8aea80a217043018fedc9aaaf56918a551def52f2`.

**Decision: the ten statements below match their displayed manuscript conclusions in the explicitly documented construction/stopped-interval scope.** This decision follows inspection of their quantified Lean declaration signatures and the critical definitions in their conclusions, not just their names or the historical ledger. The qualifications below are part of the decision. In particular, the prepared wrappers are not being advertised as results for arbitrary initial centers, and signed conclusions are not being advertised without the measured-phase condition.

This is a statement correspondence review. It neither repeats the entire imported proof review nor supplies a new kernel certificate. No Lean build or additional Lean worker was started for this review. The source-level types and field expansions were inspected directly; the release verifier's independently generated elaborated-type transcript and kernel evidence remain separate artifacts. Historical review reports were supplementary, not the basis for marking a statement matched.

## Scope and common meanings checked

The PDF statements and formula placement were inspected in rendered pages **30, 33, 35, 37, 39, 40, 41, 46, 52, 53 and 55**; searchable extraction helped locate their continuations. The rendered formulas governed the comparison. All ten root files were compared byte for byte with the frozen Git blobs and the export. Their original/export hashes agree, and their complete fingerprints are in [SOURCE_IMPORT_INVENTORY.json](SOURCE_IMPORT_INVENTORY.json).

`BootstrapFinitePair.Pair` stores two genuine `LagrangianEulerEvolution`s of the signed finite disk data. Its tags pull the original disks back through those evolutions' own inverse maps. Its `reference` is the canonical trajectory from zero. `Definition41.Regime` concerns precisely this pair, one physical horizon in `[0,1]`, the matched isolated orbit, the stage geometry and the provisional comparison on the same tags. These are legitimate hypotheses of the conditional stopped estimates; this review does not infer existence of a regime from them.

The physical patch quantity is the maximum of the actual variance divided by `(dη)²`, the dilated self-energy deficit divided by `η²`, the physical 24th moment divided by `d²⁴[η(1+age)]⁸`, and the actual essential-support radius divided by `d η^(2/9)(1+age)^(2/5)`. Every reviewed application uses **`age = t/τ` from physical zero**, including restarted arc/pair intervals. `BootstrapPatchQuantity.le_iff` identifies these four clauses on the actual compact nonempty supports.

The fixed scalar coefficient is `λ = 2√2`. `SignedCoefficient.H ψ` is exactly `2(√2 cos(2ψ)+sin(2ψ))`. The receiver phase is the donor's measured scattering angle plus the quiet real phase at donor entry, plus `π/4`, minus twice the argument of the actual triggered line of centers. No sign change, phase replacement or per-step choice of a new reference orbit was found in these statements.

Three scope points must remain visible:

* `Prepared` means the prescribed Section 6.2 initial family, not an arbitrary initial-center array. The named Proposition 4.3 and 4.5 wrappers use it. Their initial stable/action/impulse and mean placement are therefore fixed construction data. The mathematical bounds cannot be read as conclusions for arbitrary initial stable variables merely from small-chart membership.
* Proposition 5.1 and 5.6 use the more general `BootstrapOriginalLowerData.Data`, permitting independent real initial angles at the different lower levels. They also require `InitialGap`, the exact prescribed initial mean displacement `Rₙ−Rₙ₊₁`. That is the hierarchy placement used in the page 56 line estimate; it is not a claim for arbitrary translations of each initial configuration. The page 39 standalone prose does not repeat that placement.
* Differential equations and the Lemma 5.4 derivative inequalities are asserted on interval interiors; closed-time integral/supremum conclusions and actual first hits include endpoints. This approval does not add endpoint jets to those differential statements. Lemma 4.2 separately chooses an agreeing extension to define its closed-time material norms.

The [author's recorded clarification](AUTHOR_SCOPE_CLARIFICATION.md) resolves Proposition 4.6's inherited prepared-family and measured-phase context. It is not used to erase the explicit qualifications of the other statements below.

## Per-result decisions

### Lemma 4.2 — approved, including the closed-time extension convention

Root: [`Lemma42Definition41.eventually_all_cutoffs`](../EulerLean/Patch/Lemma42Definition41.lean#L189), PDF page 30, (4.1)–(4.5).

The one sufficiently large `L` precedes every finite cutoff, pair, horizon and index. One extension is chosen before all later stopped regimes. `Lemma42FinitePair.Agrees` identifies its densities a.e. with the original tags at **every closed time**; `fields_agree` identifies the actual fields and centroids. Thus it does not replace the underlying Euler histories. `PreservedHierarchyExteriorCosts.Bounds` explicitly gives the raw finite gradient/Hessian suprema, the sharper predecessor Hessian including the inner term, the material supremum and the four-term physical-clock cost.

The material norm ranges over both branches, all closed times, exactly `{all four,{0,2},{1,3}}` and every member of the observed set. The companion pair retains its patch field. Expanding `HierarchyMaterialFiniteSumBound.sourceSum` gives the three printed terms `Γₖ²/ℓ⁴`, `Γₖ(vₙ+vₖ)/ℓ³`, and `h^βΓₖ/ℓ²` with `ℓ=max(Rₙ,Rₖ)`. `LocalBounds`/`ClosedNonselfExteriorEstimates.At` give the actual iterated spatial derivatives for every order at least one, factorial allowances, and their material derivative along the actual centroid speed on the quarter ball and hence the eighth ball, including the smaller pair balls. No higher-time smoothness is inferred.

### Proposition 4.3 — approved for the prescribed initial construction

Root: [`proposition_4_3`](../EulerLean/Patch/Proposition43.lean#L48), PDF page 33, (4.6) and the stated rotation-defect bound.

Expanding `BootstrapChartConcentration.Bounds` gives all four patch clauses, the stable estimate `C_V(τh^β+η²)`, the action estimate `C_A(h^β+η²/τ)t`, all three physical midpoint powers in (4.6), and the actual mean-frame rotation-defect integral on every closed subprefix. The active output retains the same phase/graph paths and supplies `ActiveData`; its late weighted bounds start at `sEnt`, while the earlier contribution remains a separate full-age integral. No lower sign is imposed on the entrance interval.

The named wrapper fixes an already given comparison tuple. The stronger order required by the manuscript is available from `BootstrapLeadingChartAllowance` and the ordered Proposition 4.4 selector: the concentration allowance depends on the fixed leading `cw,Cw,sEnt` through precisely the printed allowance (4.9), before later adjustable comparison guards and before `L`. Approval uses that ordered companion as well as the wrapper. `Prepared` is an explicit initial-data qualification; an arbitrary initial stable coordinate is not covered by this wrapper.

### Proposition 4.4 — approved on general native stopped regimes

Root: [`proposition_4_4`](../EulerLean/Patch/Proposition44OnRegime.lean#L122), PDF page 35 and the pair conclusions continuing through page 37.

The root selects `K`, one isolated reference, its arc and the concentration allowances before all later comparison guard constants, accuracy, `L`, finite cutoffs and histories. Its arc and pair conclusions do **not** require an additional `Prepared` hypothesis. `ArcOnRegime` expands to the physical `P≤C_arc` bound and a stronger tube margin than the printed `δ_arc`; `CrossingOutput` supplies the actual first outgoing section, a positive physical derivative, state accuracy and normalized flight time within any chosen error of `r.Ta` whenever the necessary physical continuation fits. Since `r.Ta+w<Tplus`, the printed full-arc availability condition implies this condition.

`PairOutput`/`BootstrapNativePairStrict.Improvement` contain the physical patch bound, both positive-minus-negative pair-vector bounds, the doubled longitudinal lower margin, halved upper margin and halved transverse cone on every closed pair query. The additional raw pair output retains the original elapsed age. The stronger strict inequalities imply the displayed weak inequalities and include the initial pair singleton. No outgoing crossing is assumed in place of the asserted crossing on an available arc window.

### Proposition 4.5 — approved for the prescribed initial construction

Root: [`Proposition45.eventually_all_cutoffs`](../EulerLean/Patch/Proposition45.lean#L14), PDF page 37.

`offset` is `χₙ/dₙ`, so its pair-stage bound has exactly the printed `h^(2β−1)Rₙ^(4α)` scaling. The same `L` works before every cutoff and stopped horizon. The conclusion quantifies over both histories for the reference speed and the union of all four actual essential supports, which lies in the **open** ball of radius `δloc Rₙ/2`. It is not merely a closed-carrier or a one-branch statement. The pair-stage impulse is explicitly for the triggered pair stage; the quiet history remains in its reference box and has no pair stage in this regime.

`Prepared` supplies the prescribed zero initial signed impulse and macrocenter placement. The auxiliary numerical margin imposed on `Cχ` is paid by the preceding static parameter selector before `L`; it is not an additional datum assumption. This approval does not generalize confinement to arbitrary independently translated initial configurations.

### Proposition 5.1 — approved with its explicit placement and phase qualifications

Root: [`proposition_5_1`](../EulerLean/Patch/Proposition51.lean#L101), PDF pages 39–40.

`Data` gives exact common lower disks, initial stable variable zero, action one, offset zero and individually quantified initial real angles. `InitiallyZero` supplies every initial signed impulse; `InitialGap` supplies the hierarchy's prescribed adjacent mean displacement. The donor entry is an actual outgoing option of the same pair. `Proposition51.Step` gives retained paths, strict auxiliary comparisons, the real signed equation and rate floor, weighted bounds, and the first positive/outgoing hits before their distinct physical deadlines when the corresponding physical windows are available.

The lower weighted sign in `BootstrapOriginalStepComparison.Prefix` is conditional on the **actual** measured phase lying in the increasing source interval modulo `π`, and on the small measured donor discrepancy, exactly as required by the source. Deadline conclusions already assume the provisional lower guard through `Regime`; they must not be advertised as a phase-free bootstrap producer. `BootstrapObservedStep.Laws` includes the full-age patch estimates, section-shape accuracy, initial-phase direction law and the time law with the original donor clock and **minus** `log H(ψ)/λ`. Its error is `O_(m*) ζ` plus an arbitrary uniform small error. Independent lower-level initial phases are retained.

### Proposition 5.2 — approved using the measured and general companions

Mapped root: [`proposition_5_2_measured`](../EulerLean/Patch/Proposition52Measured.lean#L100); general companions: `proposition_5_2_measured_of_zero` and [`proposition_5_2_of_zero`](../EulerLean/Patch/Proposition52.lean#L58). PDF pages 40–41, (5.3)–(5.5).

The measured wrapper uses the actual scattering coordinate and includes `Prepared`; the companions expose the zero-impulse/general stopped-data formulation. `Expansion` uses the two upper fields at their **own** material means, while `X` is the triggered receiver-minus-donor line. `RemoteGradient.thirdContraction` includes the exact Taylor factor `1/2`. `ReceiverCoefficient.actualMoment` is the signed moment of the fixed isolated orbit, evaluated at `s/r` with the factor `r`; it is not a free tensor hypothesis.

`errorSize` expands to `ζ+η²_donor+r+Aₙ+Bₙ+qdeep+BₙIdeep+(1+σ+vs)/D`, multiplied by the printed sixth power of full receiver age. Both physical receiver balls are quantified independently, and both `D/2≤|X|≤2D` bounds are present. `Impulses` starts at physical zero, identifies the signed physical first moment and proves (5.5) for **every** verified nonnegative exterior-Hessian majorant on that elapsed interval. The adjacent dipole is therefore not replaced by the weaker section discrepancy alone.

### Lemma 5.3 — approved using the general theorem and native realization

Roots: [`SourceOutgoingPairComparison.exists_constants`](../EulerLean/Patch/SourceOutgoingPairComparison.lean#L110) and [`lemma_5_3`](../EulerLean/Patch/Lemma53.lean#L50), PDF page 41, (5.6)–(5.7).

The general theorem has actual canonical transport, both neutral pairs, their variance/carrier/separation controls and true gradient/Hessian bounds on convex neighborhoods containing the component neighborhoods, connecting segments and the actual exterior trajectory. Its two constants precede all physical intervals, circulations, scales, rotations and times. The errors are the maxima of both pair-vector errors and both midpoint errors relative to the same exterior trajectory, with the literal initial four-way maximum.

Expanding its conclusion gives exactly the two `(K+s)^−3`, `(K+s)^−4` Dini rows and both integrated growth estimates. The Dini formulation includes initial time and ties through the maximum; the closed-subinterval integral inequalities and absolute continuity are also explicit. Its `M S≤1` integrated case covers the source's sufficiently small fixed bound. The native root realizes this theorem on the common finite Euler regime with one matched rotation and the actual measured entry discrepancy; the finest entry is explicitly at zero with discrepancy exactly zero. The native specialization alone is not being called the general lemma.

### Lemma 5.4 — approved with the usual interior derivative reading

Root: [`lemma_5_4`](../EulerLean/Patch/Lemma54.lean#L15), PDF page 46, (5.10).

The same retained `Φ,G` work for every donor hit and closed receiver prefix. `coordinateMaximum` is the finite maximum of the centered graph differences in the smaller analytic strip, all shape/phase/normalized-offset differences and receiver-aligned center differences divided by `R_k`; at `n=0` it is the empty maximum zero. `fineMaximum` is the source fine maximum, with `ξ` equal to the offset difference divided by `pₙ`, hence the physical offset difference divided by `dₙpₙ`.

`BootstrapCoarserMaximumTransfer.AtTime` gives the source coarser Dini row with `(rout+τh^β)E_<n`, `p³ E_n`, `p²|ξ|`, `ε(1+t/τ)^4` and `η²`. `BootstrapFineImpulseInequality.Bound` gives the second row with `τh^β|ξ|`, `p²(E_n+E_<n)`, the same quartic source and `p²η²`. These are (5.10) with fixed exterior-envelope constants absorbed into the common numerical constant. Both are on the receiver clock, retain the original physical age and have one `L` before all cutoffs. The named wrapper supplies derivative inequalities on `0<s<S`; this review does not silently strengthen it to endpoint derivative jets.

### Proposition 5.5 — approved, including all three phase columns

Roots: [`proposition_5_5`](../EulerLean/Patch/Proposition55.lean#L116) and `Proposition55.on_paths`, PDF pages 52–53, (5.20)–(5.21).

`Rows` expands into the actual receiver equation, its integrating-factor identity with its original entry discrepancy, both half-rate floors, the signed stable/action/phase derivatives, bounded phase columns and the printed pointwise remainder estimates. `Equation` defines the residual as the actual comparison contribution plus the actual inner-field contribution after subtracting the source forcing. It does not assume an equation certificate as an input to the named theorem.

`Printed`/`BootstrapTriangularPrice.feedback` retain the crucial factor `p²` on **both** quadratic-offset terms, the full `s₀+s` age and the separate `η²` term. The stable sign is `−λ_st ΔV`; the real phase derivative has all `G_U ΔU+G_V ΔV+G_A ΔA` columns. Expanding `phaseTerms` confirmed that its first component is the **whole** phase remainder, including the upper-field term; the second component only records that upper term separately. Thus the printed bound is not accidentally omitting the inner source. The theorem works for every already retained path satisfying `At`, and the named chooser supplies one such path before all entries/prefixes.

### Proposition 5.6 — approved with the same placement and phase qualifications as Proposition 5.1

Root: [`proposition_5_6`](../EulerLean/Patch/Proposition56.lean#L91), PDF page 55, (5.22)–(5.24).

`Remainder` gives true integrability and the weighted absolute residual bound, not only a signed integral. `ReceiverRemainderLedger.terms` has all ten displayed terms, including the unmultiplied deep impulse `Ideep`, `η²_donor` and `η²_receiver/ε`; `previous` is `r_(n−1)` and is zero at index zero. A fixed exponent `2` is a valid fixed choice of the printed `M_loss`. The theorem gives the actual `sup_n δₙ→0` before all cutoffs.

`WeightedAuxiliary` is the attained supremum of the **sum of five physical errors at one time**, so (5.24) is not substituted by an unrelated collection of proxy bounds. `StrictAuxiliaryGuards.Bounds` also provides the separate auxiliary and angular norms and the unweighted impulse bound `M[(ε+η²)(1+S)^5+Bₙ(1+S)^4 h*]`, arbitrarily small at one common large scale. `Prefix` gives the strict weighted upper/lower improvements, with the lower sign retaining phase admission and small entry discrepancy. `Step` gives actual first positive and outgoing hits when their available windows fit. The same paths and same pair support all these clauses; no stage clock resets the physical initial discrepancy.

## Decision boundaries for the release

The source conclusions, source powers, phase signs, physical clocks, quantifier order and the explicitly listed companion formulations above were checked. No additional source mismatch was observed in those ten conditional statements. The approval is **in the documented prescribed-construction scope**, not an assertion of broader arbitrary-initial-history versions of prepared wrappers. In particular, the exact initial adjacent placement used by Proposition 5.1/5.6 remains an explicit formal hypothesis even though its construction context is implicit in the standalone page 39 wording.

This file supplies ten independent statement decisions only. It does not mark Proposition 4.6, the other manuscript nodes, the final certificate or CI green; it does not claim the entire transitive proof source was re-read, and it does not replace actual elaborated type/kernel execution evidence. The parent release review must integrate these qualified decisions explicitly rather than infer them from the number of declarations checked.

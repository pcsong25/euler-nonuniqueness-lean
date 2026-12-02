import EulerLean.Euler.IntervalContinuousFlow
import EulerLean.Patch.SourceCompactLabelGeometry
import EulerLean.Patch.ClippedScalarRadius

/-!
# Actual original-time essential-label scalar and clipped-radius regularity

Source: the characteristic support argument, PDF page 80. The genuine
continuous Osgood representative is identified with the given physical
RLF on one conull set of labels before all times. The true initial
density-measure supports give the nonempty compact label sets. Actual
transport upgrades stopped essential geometry to ALL those labels.

The actual centroid paths and primitive of merely AC Omega supply the
AC finite-dimensional parameter. A genuine smooth even power is AC on
every essential label, including center visits. Its positive clip is
also AC. ONE conull time set precedes all components, essential labels,
positive clip sizes and barrier levels; strict excursions have the
actual physical-radius material derivative. No all-label geometry,
parameter regularity, maximum AC or radius ODE is an input.

The bounded continuous prescribed field and its actual Osgood modulus,
stopped support and separation remain honest hypotheses. This module
does not construct an arbitrary-time Euler evolution or improve support.
-/

noncomputable section
namespace EulerLean.Patch.IntervalSourceLabelRegularity

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
  AdaptedParameterScalar AdaptedRateDecomposition SupportRadiusMaterialRate
  SourceEssentialSupport CompactLabelScalarMaximum ClippedScalarRadius
open scoped ENNReal Topology

theorem label_regularity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T r ell R U A C : ℝ} (hT : 0 < T) (hell : 0 < ell) (hrl : r ≤ ell / 16)
    (hRr : R < r) (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C)
    (hrange : 1 + 2 * U * T ≤ A)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ))
    (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
      ‖u t x - u t y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (ε : ι → ℝ) {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) :
    let Z := IntervalContinuousFlow.forward T u
    let W := IntervalContinuousFlow.inverse T u
    let a := parameterPath (centers μ) (TransportedSupportRadiusRate.angle Ω) Ω
    let M := fun i t x => scalar ε i P (a t, Z t x)
    Continuous (fun p : Icc (0 : ℝ) T × Plane => Z p.1 p.2) ∧
      (∀ x, ContDiff ℝ 1 (fun t => Z t x)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasDerivAt (fun s => Z s x) (u t (Z t x)) t) ∧
      Flow.IsInvertibleRegularLagrangianFlowOn T u Z W ∧
      (∀ᵐ x ∂(volume : Measure Plane), ∀ t ∈ Icc (0 : ℝ) T, X t x = Z t x) ∧
      (∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) Z) ∧
      AbsolutelyContinuousOnInterval a 0 T ∧
      (∀ i, IsCompact (essentialSupport (μ₀ i)) ∧ (essentialSupport (μ₀ i)).Nonempty ∧
        (∀ᵐ x ∂(volume : Measure Plane), x ∉ essentialSupport (μ₀ i) → μ₀ i x = 0) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ essentialSupport (μ₀ i),
          Z t x ∈ Metric.closedBall (centers μ i t) R ∧ (a t, Z t x) ∈ domain i univ) ∧
        IsCompact (tube a Z T (essentialSupport (μ₀ i))) ∧
        (∀ x ∈ essentialSupport (μ₀ i), AbsolutelyContinuousOnInterval (fun t => M i t x) 0 T) ∧
        (∀ δ > 0, ∀ x ∈ essentialSupport (μ₀ i),
          AbsolutelyContinuousOnInterval (fun t => clippedRoot δ (M i t x)) 0 T)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i, ∀ x ∈ essentialSupport (μ₀ i),
        HasDerivAt (fun s => M i s x)
          (fderiv ℝ (scalar ε i P) (a t, Z t x) (deriv a t, u t (Z t x))) t ∧
        ∀ δ > 0, ∀ B : ℝ, δ ≤ B → B < clippedRoot δ (M i t x) →
          HasDerivAt (fun s => clippedRoot δ (M i s x))
            (fderiv ℝ (physicalRadius ε i P) (a t, Z t x) (deriv a t, u t (Z t x))) t) := by
  let Z := IntervalContinuousFlow.forward T u
  let W := IntervalContinuousFlow.inverse T u
  let a := parameterPath (centers μ) (TransportedSupportRadiusRate.angle Ω) Ω
  let M := fun i t x => scalar ε i P (a t, Z t x)
  have hZ := IntervalContinuousFlow.continuous_forward_inverse hT hU hA hC hrange hu hspeed hmod
  have hClassical (x : Plane) : ContDiff ℝ 1 (fun t => Z t x) :=
    IntervalContinuousFlow.contDiff_forward hT hU hA hC hrange hu hspeed hmod x
  have hODE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
      HasDerivAt (fun s => Z s x) (u t (Z t x)) t :=
    IntervalContinuousFlow.hasDerivAt_forward hT hU hA hC hrange hu hspeed hmod ht x
  have hflowZ : Flow.IsInvertibleRegularLagrangianFlowOn T u Z W :=
    IntervalContinuousFlow.regularLagrangianFlow hT hU hA hC hrange hu hspeed hmod hflow
  have htransportZ (i : ι) : Flow.ExactTransportOn T (μ i) (μ₀ i) Z :=
    IntervalContinuousFlow.exactTransport_forward hT hU hA hC hrange hu hspeed hmod hflow (htransport i)
  have hZjoint : ContinuousOn (Function.uncurry Z) (Icc (0 : ℝ) T ×ˢ univ) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hZ.1.comp (show Continuous (fun p : Icc (0 : ℝ) T ×ˢ (univ : Set Plane) =>
      ((⟨p.1.1, p.2.1⟩ : Icc (0 : ℝ) T), p.1.2)) by fun_prop)
  have huAE : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict, Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hGeometry := SourceCompactLabelGeometry.geometry hT hell hrl hRr hflowZ htransportZ
    h1 hpos hmass hc hμ huAE hU hspeed hZjoint hs hsep hΩ
  have ha : AbsolutelyContinuousOnInterval a 0 T := hGeometry.1
  have hP3 : ContDiff ℝ 3 P := hP.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
  have hScalarAC (i : ι) : ∀ x ∈ essentialSupport (μ₀ i),
      AbsolutelyContinuousOnInterval (fun t => M i t x) 0 T := by
    have hKi := hGeometry.2 i
    have hXK := hZjoint.mono (prod_mono_right (subset_univ (essentialSupport (μ₀ i))))
    have hAC (x : Plane) (_ : x ∈ essentialSupport (μ₀ i)) :
        AbsolutelyContinuousOnInterval (fun t => Z t x) 0 T :=
      (hClassical x).contDiffOn.absolutelyContinuousOnInterval
    have hJet : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        ∀ x ∈ essentialSupport (μ₀ i), HasDerivAt (fun s => Z s x) (u t (Z t x)) t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact fun x _ => hODE t (Ioo_subset_Icc_self ht) x
    obtain ⟨_, _, _, hACScalar, _, _⟩ := exists_uniform_control hT hKi.1 hKi.2.1 ha hXK hAC hJet hU
      (fun t ht x _ => hspeed t ht (Z t x)) (isOpen_domain i isOpen_univ)
      (contDiffOn_scalar ε i isOpen_univ hP3.contDiffOn)
      (fun t ht x hx => (hKi.2.2.2.1 t ht x hx).2)
    exact hACScalar
  refine ⟨hZ.1, hClassical, hODE, hflowZ,
    IntervalContinuousFlow.flow_eq_forward hT hU hA hC hrange hu hspeed hmod hflow,
    htransportZ, ha, ?_, ?_⟩
  · intro i
    have hKi := hGeometry.2 i
    exact ⟨hKi.1, hKi.2.1, hKi.2.2.1, hKi.2.2.2.1, hKi.2.2.2.2, hScalarAC i,
      fun δ hδ x hx => absolutelyContinuous_clippedRoot hT.le hδ (hScalarAC i x hx)⟩
  · have hda : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt a (deriv a t) t := by
      filter_upwards [ha.boundedVariationOn.ae_differentiableAt_of_mem_uIcc.filter_mono
        (ae_mono Measure.restrict_le_self), ae_restrict_mem measurableSet_Ioo] with t ht htm
      exact (ht (by simpa only [uIcc_of_le hT.le] using Ioo_subset_Icc_self htm)).hasDerivAt
    filter_upwards [hda, ae_restrict_mem measurableSet_Ioo] with t hta htm
    intro i x hx
    have ht : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htm
    have hd := ((hGeometry.2 i).2.2.2.1 t ht x hx).2
    have hγ := hODE t ht x
    have hScalarD : DifferentiableAt ℝ (scalar ε i P) (a t, Z t x) :=
      ((contDiffOn_scalar ε i isOpen_univ hP3.contDiffOn).contDiffAt
      ((isOpen_domain i isOpen_univ).mem_nhds hd)).differentiableAt (by norm_num)
    refine ⟨?_, ?_⟩
    · simpa only [M, Function.comp_def] using hScalarD.hasFDerivAt.comp_hasDerivAt t (hta.prodMk hγ)
    intro δ hδ B hδB hB
    apply hasDerivAt_clipped_physicalRadius ε i hδ hta hγ hδB hB
    · intro j hj
      exact (hd.2.2 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).1
    · intro j hj
      exact (hd.2.2 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).2
    · exact hP3.contDiffAt
    · exact hP3.contDiffAt

end EulerLean.Patch.IntervalSourceLabelRegularity

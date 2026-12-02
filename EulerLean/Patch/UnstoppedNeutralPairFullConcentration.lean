import EulerLean.Patch.StoppedNeutralPairFullConcentration
import EulerLean.Patch.NeutralPairStopGeometry
import EulerLean.Patch.SourceSupportRadiusContinuity
import EulerLean.Euler.IntervalContinuousFlow
import EulerLean.Euler.IntervalFlowRestriction
import EulerLean.Foundation.StrictCoupledSupportStop

/-!
# Actual simultaneous removal of the neutral-pair support/separation stop

Source: Lemma3.3 and Section7.2, PDF pp.25 and 80--81. The genuine
whole-interval essential-label radius and actual separation monitor are
continuous without future geometry assumptions. The IVT/compact-minimum
first contact supplies strict past bounds and weak endpoint bounds on
ONE unchanged interval. The actual stopped PDE assembly improves BOTH.

The numeric exterior bounds are required only on prefixes whose past
separation is strict, precisely the source's pre-first-failure usage.
No whole-interval totalized integral is used to infer local integrability.
On the actual stopped prefix, genuine local field regularity and weak
positive separation derive all coefficient L1 certificates internally.
All density/velocity/maps/exterior/point directions are original functions;
no equality of separately selected continuous representatives is needed.
Positive time and qualitative global-field inputs remain explicit.
-/

noncomputable section
namespace EulerLean.Patch.UnstoppedNeutralPairFullConcentration

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics SourceEssentialSupport SourceSupportRadiusContinuity
open scoped ENNReal Topology

theorem exists_constants {r ellMinus ellPlus A₀ Cinit : ℝ} (hr : 0 < r) (hMinus : 0 < ellMinus)
    (hOrder : ellMinus ≤ ellPlus) (hrl : r ≤ ellMinus / 32) (hA₀ : 0 ≤ A₀) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R < r ∧ R ≤ ellMinus / 32 ∧ ∃ δ₀ > 0, δ₀ ≤ 1 ∧
      ∃ η₀ > 0, η₀ < 1 ∧ η₀ < R ∧ ∃ C ≥ 1,
      C * (ellPlus + η₀ ^ 2) * δ₀ ≤ ellMinus / 4 ∧
      ∀ {η δ T spre : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hδ : 0 < δ) (_hδδ : δ ≤ δ₀) (_hT : 0 < T)
        (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
    (μ : Fin 2 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
    (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
    (_hinit24 : ∀ i, (∫ x : Plane, μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) ≤
      Cinit * (η * (1 + spre)) ^ 8)
    (_hinitSupport : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, μ₀ i y • y)
        (Cinit * SupportScale.polynomialRadius η spre) → μ₀ i x = 0)
    (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ))
    {U Ao Co : ℝ} (_hU : 0 ≤ U) (_hAo : 0 < Ao) (_hCo : 0 ≤ Co)
    (_hRange : 1 + 2 * U * T ≤ Ao)
    (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (_hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ Ao →
      ‖u t x - u t y‖ ≤ Co * Osgood.osgoodModulus Ao ‖x - y‖)
    (_hinitSep : ellMinus ≤ ‖separation μ 0‖ ∧ ‖separation μ 0‖ ≤ ellPlus)
    (V : ℝ → Plane → Plane)
    (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity strengths μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    (_hcheck : ∀ τ ∈ Icc (0 : ℝ) T,
      (∀ t ∈ Ico (0 : ℝ) τ, ellMinus / 2 < ‖separation μ t‖ ∧ ‖separation μ t‖ < 2 * ellPlus) →
        (∀ t ∈ Icc (0 : ℝ) τ, NeutralPairSourceNorms.spatialNorm r (centers μ) V t ≤ A₀) ∧
        (∫ t in 0..τ, NeutralPairSourceNorms.budget r (centers μ) V t) ≤ δ),
      (∀ t ∈ Icc (0 : ℝ) T,
        (∀ i, 0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) ∧
          variance (μ i t) + deficit η (μ i t) ≤ C * η ^ 2 ∧
          Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
          0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
          (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤ C * (η * (1 + spre + t)) ^ 8 ∧
          (∀ᵐ x ∂(volume : Measure Plane),
            x ∉ Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) → μ i t x = 0) ∧
          SourceEssentialSupport.essentialSupport (μ i t) ⊆
            Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) ∧
          C * SupportScale.polynomialRadius η (spre + t) < R / 2 ∧
          (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) (R / 2) → μ i t x = 0)) ∧
        ‖separation μ t - separation μ 0‖ ≤ C * (ellPlus + η ^ 2) * δ ∧
        C * (ellPlus + η ^ 2) * δ ≤ ellMinus / 4 ∧
        ellMinus / 2 < ‖separation μ t‖ ∧ ‖separation μ t‖ < 2 * ellPlus) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
        HasDerivAt (centers μ i) (centroidRate (μ i) u t) t ∧
        ‖deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity strengths (centers μ) V t i‖ ≤
          C * η ^ 2 * (1 + NeutralPairSourceNorms.hessianNorm r (centers μ) V t)) := by
  obtain ⟨R, hR, hRr, hRl, δ₀, hδ₀, hδ01, ηs, hηs, hηs1, hηsR, C, hC, hUniform, hStopped⟩ :=
    StoppedNeutralPairFullConcentration.exists_constants hr hMinus hOrder hrl hA₀ hCinit
  obtain ⟨ηi, hηi, _, hInitialSmall⟩ := SupportScale.exists_threshold hCinit hR
  let η₀ := min ηs ηi
  have hη₀ : 0 < η₀ := lt_min hηs hηi
  have hUniform' : C * (ellPlus + η₀ ^ 2) * δ₀ ≤ ellMinus / 4 := by
    have hsq : η₀ ^ 2 ≤ ηs ^ 2 := pow_le_pow_left₀ hη₀.le (min_le_left _ _) 2
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) (zero_le_one.trans hC)) hδ₀.le).trans hUniform
  refine ⟨R, hR, hRr, hRl, δ₀, hδ₀, hδ01, η₀, hη₀,
    (min_le_left _ _).trans_lt hηs1, (min_le_left _ _).trans_lt hηsR, C, hC, hUniform', ?_⟩
  intro η δ T spre hη hηη hδ hδδ hT hpre htime μ μ₀ u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo
    hRange hspeed hmod hinitSep V hfield S hS hV hdiv hTube hcheck
  have hηstop : η < ηs := hηη.trans_le (min_le_left _ _)
  have hηinitial : η < ηi := hηη.trans_le (min_le_right _ _)
  have hPlus : 0 < ellPlus := hMinus.trans_le hOrder
  have huAE : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict, Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  let Z := IntervalContinuousFlow.forward T u
  let W := IntervalContinuousFlow.inverse T u
  have hZcont := IntervalContinuousFlow.continuous_forward_inverse hT hU hAo hCo hRange hu hspeed hmod
  have hflowZ : Flow.IsInvertibleRegularLagrangianFlowOn T u Z W :=
    IntervalContinuousFlow.regularLagrangianFlow hT hU hAo hCo hRange hu hspeed hmod hflow
  have htransportZ (i : Fin 2) : Flow.ExactTransportOn T (μ i) (μ₀ i) Z :=
    IntervalContinuousFlow.exactTransport_forward hT hU hAo hCo hRange hu hspeed hmod hflow (htransport i)
  have hZjoint : ContinuousOn (Function.uncurry Z) (Icc (0 : ℝ) T ×ˢ univ) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hZcont.1.comp (show Continuous (fun p : Icc (0 : ℝ) T ×ˢ (univ : Set Plane) =>
      ((⟨p.1.1, p.2.1⟩ : Icc (0 : ℝ) T), p.1.2)) by fun_prop)
  have hb (i : Fin 2) : AbsolutelyContinuousOnInterval (centers μ i) 0 T :=
    (IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
      (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) huAE hU hspeed).2.1
  have hProperties := source_properties hT.le hflowZ htransportZ h1 hpos hmass hc hZjoint (centers μ) hb
  let σ := rawRadius μ₀ Z (centers μ)
  have hσcontinuous : ContinuousOn σ (Icc (0 : ℝ) T) := hProperties.1
  let g (t : ℝ) := NeutralPairStopGeometry.monitor ellMinus ellPlus (separation μ t)
  have hgContinuous : ContinuousOn g (Icc (0 : ℝ) T) :=
    NeutralPairStopGeometry.continuousOn_of_ac hT.le hb ellMinus ellPlus
  have hgInitial : g 0 < 1 :=
    (NeutralPairStopGeometry.nonpos_of_initial hMinus hPlus hinitSep).trans_lt zero_lt_one
  have hσInitial : σ 0 < R := by
    have hpoly : 0 ≤ SupportScale.polynomialRadius η spre := by
      unfold SupportScale.polynomialRadius
      exact mul_nonneg (Real.rpow_nonneg hη.le _) (Real.rpow_nonneg (by linarith only [hpre]) _)
    have hne (i : Fin 2) : (essentialSupport (μ₀ i)).Nonempty :=
      nonempty_essentialSupport (h1 i) (hpos i) (hmass i)
    have hbound : σ 0 ≤ Cinit * SupportScale.polynomialRadius η spre := by
      apply rawRadius_le_of_all_labels (mul_nonneg hCinit hpoly) hne
      intro i x hx
      have hK := support_subset_closed (h1 i).aestronglyMeasurable Metric.isClosed_closedBall (hinitSupport i)
      have hZ0 : Z 0 x = x := IntervalContinuousFlow.forward_zero hT hU hAo hCo hRange hu hspeed hmod x
      have hc0 : centers μ i 0 = ∫ y : Plane, μ₀ i y • y :=
        IntervalCentroidTransport.centroid_initial hT.le hflow (htransport i)
      rw [hZ0, hc0]
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hK hx
    exact hbound.trans_lt (hInitialSmall η hη hηinitial spre hpre (by linarith only [htime, hT.le]))
  have himprove (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) T)
      (hpast : ∀ t ∈ Ico (0 : ℝ) τ, σ t < R ∧ g t < 1)
      (hend : σ τ ≤ R ∧ g τ ≤ 1) : σ τ ≤ R / 2 ∧ g τ ≤ (1 : ℝ) / 2 := by
    have hscope (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans hτ.2⟩
    have hclosed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) : σ t ≤ R ∧ g t ≤ 1 := by
      rcases lt_or_eq_of_le ht.2 with hlt | heq
      · exact ⟨(hpast t ⟨ht.1, hlt⟩).1.le, (hpast t ⟨ht.1, hlt⟩).2.le⟩
      · simpa only [heq] using hend
    have hsupport (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) :
        ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0 :=
      (hProperties.2.2.2 t (hscope t ht) R hR.le).mp (hclosed t ht).1
    have hsepτ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) :
        ellMinus / 2 ≤ ‖separation μ t‖ ∧ ‖separation μ t‖ ≤ 2 * ellPlus :=
      (NeutralPairStopGeometry.le_one_iff hMinus hPlus _).mp (hclosed t ht).2
    have hnumeric := hcheck τ ⟨hτ.1.le, hτ.2⟩ (fun t ht =>
      (NeutralPairStopGeometry.lt_one_iff hMinus hPlus _).mp (hpast t ht).2)
    have hresult := hStopped hη hηstop hδ hδδ hτ.1 hpre (by linarith only [htime, hτ.2]) μ μ₀
      (hflow.restrict hτ.1.le hτ.2) (fun i => (htransport i).restrict hτ.2)
      h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport
      (fun i => IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ i) hτ.2)
      (IntervalFlowRestriction.continuousOn_spacetime_restrict hu hτ.2)
      hU hAo hCo (by nlinarith only [hRange, mul_le_mul_of_nonneg_left hτ.2 hU])
      (IntervalFlowRestriction.speed_restrict hspeed hτ.2)
      (IntervalFlowRestriction.osgood_modulus_restrict hmod hτ.2)
      hsupport hsepτ hinitSep V (fun t ht => hfield t (hscope t ht)) hS hV hdiv
      (fun t ht => hTube t (hscope t ht)) hnumeric.1 hnumeric.2
    obtain ⟨hpatches, hgap, hcap, _, _⟩ := hresult.1 τ ⟨hτ.1.le, le_rfl⟩
    constructor
    · apply (hProperties.2.2.2 τ ⟨hτ.1.le, hτ.2⟩ (R / 2) (half_pos hR).le).mpr
      intro i
      obtain ⟨_, _, _, _, _, _, _, _, _, hh⟩ := hpatches i
      exact hh
    · exact NeutralPairStopGeometry.le_half_of_quarter_gap hMinus hOrder hinitSep (hgap.trans hcap)
  have hNoContact : ∀ t ∈ Icc (0 : ℝ) T, σ t < R ∧ g t < 1 :=
    CoupledSupportStop.lt_of_strict_past_improvement hT.le hR zero_lt_one
      hσcontinuous hgContinuous hσInitial hgInitial himprove
  have hWholeSupport (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0 :=
    (hProperties.2.2.2 t ht R hR.le).mp (hNoContact t ht).1.le
  have hWholeSep (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ellMinus / 2 ≤ ‖separation μ t‖ ∧ ‖separation μ t‖ ≤ 2 * ellPlus :=
    (NeutralPairStopGeometry.le_one_iff hMinus hPlus _).mp (hNoContact t ht).2.le
  have hnumeric := hcheck T ⟨hT.le, le_rfl⟩ (fun t ht =>
    (NeutralPairStopGeometry.lt_one_iff hMinus hPlus _).mp (hNoContact t ⟨ht.1, ht.2.le⟩).2)
  exact hStopped hη hηstop hδ hδδ hT hpre htime μ μ₀ hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu hU hAo hCo hRange hspeed hmod
    hWholeSupport hWholeSep hinitSep V hfield hS hV hdiv hTube hnumeric.1 hnumeric.2

end EulerLean.Patch.UnstoppedNeutralPairFullConcentration

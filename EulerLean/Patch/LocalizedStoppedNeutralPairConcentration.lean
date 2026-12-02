import EulerLean.Patch.StoppedNeutralPairFullConcentration
import EulerLean.Patch.StoppedExteriorFlowLocalization
import EulerLean.Patch.NeutralPairNormLocalization

/-!
# Stopped neutral-pair concentration for the original rough physical flow

The original field needs no global continuity, bounded speed, joint
measurability or Osgood certificate. Actual transport and stopped carriers
construct continuous centroids, a genuine compact exterior stream and ONE
canonical auxiliary MP flow transporting the SAME current densities.

The child concentration estimate uses radius r/2. Open-neighborhood germ
agreement compares its actual A/B/H with the ORIGINAL exterior norms at
radius r. Both genuine temporal budget integrabilities precede integral
monotonicity. The final centroid jets and errors refer to the ORIGINAL
physical velocity: weighted velocity rows agree AE at EVERY physical
time, with genuine integrability derived from the auxiliary bounded flow.
The stopped carrier, separation and source local exterior hypotheses
remain explicit. No unstopped or full named Lemma3.3 claim is made.
-/

noncomputable section
namespace EulerLean.Patch.LocalizedStoppedNeutralPairConcentration

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics
open scoped ENNReal Topology

/-- A genuine continuous bounded physical slice gives an integrable
weighted velocity row for every L1 density. -/
theorem integrable_weighted_row {T U t : ℝ} {f : Plane → ℝ} {v : ℝ → Plane → Plane}
    (hf : Integrable f volume)
    (hv : ContinuousOn (Function.uncurry v) (Icc (0 : ℝ) T ×ˢ univ))
    (hspeed : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖v s x‖ ≤ U)
    (ht : t ∈ Icc (0 : ℝ) T) : Integrable (fun x : Plane => f x • v t x) volume := by
  have hm : ContinuousOn (fun x : Plane => (t, x)) (univ : Set Plane) :=
    continuousOn_const.prodMk continuousOn_id
  have hs : ContinuousOn (fun x : Plane => v t x) (univ : Set Plane) :=
    hv.comp hm (fun x _ => ⟨ht, mem_univ x⟩)
  exact hf.smul_bdd U (continuousOn_univ.mp hs).aestronglyMeasurable
    (Eventually.of_forall (hspeed t ht))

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
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centroid (μ i) t) R → μ i t x = 0)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ellMinus / 2 ≤ ‖separation μ t‖ ∧ ‖separation μ t‖ ≤ 2 * ellPlus)
    (_hinitSep : ellMinus ≤ ‖separation μ 0‖ ∧ ‖separation μ 0‖ ≤ ellPlus)
    (V : ℝ → Plane → Plane)
    (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity strengths μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, NeutralPairSourceNorms.spatialNorm r (centers μ) V t ≤ A₀)
    (_hbudget : (∫ t in 0..T, NeutralPairSourceNorms.budget r (centers μ) V t) ≤ δ),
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
  have hr' : 0 < r / 2 := half_pos hr
  obtain ⟨R, hR, hRr, hRl, δ₀, hδ₀, hδ01, η₀, hη₀, hη01, hη0R,
      C, hC, hQuarter, hMain⟩ :=
    StoppedNeutralPairFullConcentration.exists_constants hr' hMinus hOrder
      (by linarith only [hrl, hr]) hA₀ hCinit
  refine ⟨R, hR, hRr.trans (half_lt_self hr), hRl, δ₀, hδ₀, hδ01,
    η₀, hη₀, hη01, hη0R, C, hC, hQuarter, ?_⟩
  intro η δ T spre hη hηη hδ hδδ hT hpre htime μ μ₀ u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hs hsep hinitSep
    V hfield S hS hV hdiv hTube hsup hbudget
  have hsepAll : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j : Fin 2, i ≠ j →
      ellMinus / 2 ≤ ‖centers μ i t - centers μ j t‖ := by
    intro t ht i j hij
    exact NeutralPairSourceNorms.pair_separation (fun t ht => (hsep t ht).1) t ht i j hij.symm
  have hTubeSet : ClusterSupportTube.tube (centers μ) T (2 * r) ⊆ S := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have hm := (ClusterSupportTube.mem_componentTube_iff (centers μ) i T (2 * r) p).mp hi
    exact hTube p.1 hm.1 i p.2 hm.2
  obtain ⟨Pe, N, hPe, hcPe, hN, hTubeN, hNS, heq,
      Z, Q, haux, htr, _, huAux, U, hU, Ao, hAo, Co, hCo, hRange, hspeed, hmod⟩ :=
    StoppedExteriorFlowLocalization.exists_localized_flow hT hR.le
      (hRr.le.trans (half_le_self hr.le)) hr (half_pos hMinus)
      (by linarith only [hrl]) strengths hflow htransport h1 hTop hpos hmass
      (fun i => (hμ i).aemeasurable) hs hsepAll hS hV hdiv hTubeSet hfield
  let ρ := ClusterCompactStreamVorticity.vorticity strengths μ Pe
  let v : ℝ → Plane → Plane := fun t => canonicalVelocity (ρ t)
  let W : ℝ → Plane → Plane := fun t x => StreamTestDerivatives.streamTest Pe (t, x)
  have hW : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry W) :=
    StreamTestDerivatives.contDiff_streamTest hPe
  have huAux' : ContinuousOn (Function.uncurry v) (Icc (0 : ℝ) T ×ˢ univ) := by
    have hv : Function.uncurry v = fun p : ℝ × Plane =>
        canonicalVelocity (ClusterCompactStreamVorticity.vorticity strengths μ Pe p.1) p.2 := by
      funext p
      rcases p with ⟨t, x⟩
      rfl
    rw [hv]
    exact huAux
  have hEqWV : EqOn (Function.uncurry W) (Function.uncurry V) N := by
    have hw : Function.uncurry W = StreamTestDerivatives.streamTest Pe := by
      funext p
      rcases p with ⟨t, x⟩
      rfl
    rw [hw]
    exact heq
  have hauxField (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
      v t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity strengths μ t) x + W t x :=
    (ClusterCompactStreamVorticity.canonicalVelocity_at strengths hflow htransport h1 hTop hPe hcPe ht x).2
  have hWAe : AEStronglyMeasurable (Function.uncurry v)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict, Measure.restrict_univ] using
      huAux'.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hsmall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) (x : Plane)
      (hx : x ∈ Metric.closedBall (centers μ i t) (2 * (r / 2))) : (t, x) ∈ N := by
    apply hTubeN (ClusterSupportTube.mem_tube (centers μ) i ht _)
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hx
  have hnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
    NeutralPairNormLocalization.norms_le hr' (half_le_self hr.le) hN hEqWV
      (hsmall t ht) hS hV (hTube t ht)
  obtain ⟨_, _, _, _, _, _, hBudgetV, _⟩ :=
    NeutralPairSourceNorms.coefficient_certificates hr hT (half_pos hMinus) haux htr
      (fun i => memLp_one_iff_integrable.mp (h1 i)) hc hμ hWAe hU hspeed
      (fun t ht => (hsep t ht).1) hS hV hTube
  have hWTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin 2, ∀ x : Plane,
      x ∈ Metric.closedBall (centers μ i t) (2 * (r / 2)) → (t, x) ∈ (univ : Set (ℝ × Plane)) :=
    fun _ _ _ _ _ => mem_univ _
  obtain ⟨_, _, _, _, _, _, hBudgetW, _⟩ :=
    NeutralPairSourceNorms.coefficient_certificates hr' hT (half_pos hMinus) haux htr
      (fun i => memLp_one_iff_integrable.mp (h1 i)) hc hμ hWAe hU hspeed
      (fun t ht => (hsep t ht).1) isOpen_univ hW.contDiffOn hWTube
  have hBudgetSmall : (∫ t in 0..T, NeutralPairSourceNorms.budget (r / 2) (centers μ) W t) ≤ δ := by
    have hh := intervalIntegral.integral_mono_ae_restrict hT.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hBudgetW)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hBudgetV)
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => (hnorm t ht).2.2.2)
    exact hh.trans hbudget
  have hWdiv : ∀ p ∈ (univ : Set (ℝ × Plane)),
      LinearMap.trace ℝ Plane (fderiv ℝ (W p.1) p.2).toLinearMap = 0 := by
    intro p _
    exact ConvectionIntegration.trace_fderiv_streamTest
      (hPe.comp (contDiff_const.prodMk contDiff_id)) p.2
  have hFull := hMain hη hηη hδ hδδ hT hpre htime μ μ₀ haux htr
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ
    huAux' hU hAo hCo hRange.le hspeed hmod hs hsep hinitSep W hauxField
    isOpen_univ hW.contDiffOn hWdiv hWTube
    (fun t ht => (hnorm t ht).1.trans (hsup t ht)) hBudgetSmall
  have hcenter (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) :
      W t (centers μ i t) = V t (centers μ i t) :=
    heq (hTubeN (ClusterSupportTube.centers_mem_tube (centers μ) hr.le ht i))
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) :
      PrescribedExteriorTransport.sourcePointVelocity strengths (centers μ) W t i =
        PrescribedExteriorTransport.sourcePointVelocity strengths (centers μ) V t i := by
    rw [NeutralPairSourceNorms.sourcePointVelocity_eq,
      NeutralPairSourceNorms.sourcePointVelocity_eq, hcenter t ht i]
  have hrate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) :
      Integrable (fun x : Plane => μ i t x • u t x) volume ∧
        centroidRate (μ i) u t = centroidRate (μ i) v t := by
    have hrow : (fun x : Plane => μ i t x • u t x) =ᵐ[volume] fun x => μ i t x • v t x := by
      filter_upwards [hs t ht i] with x hx
      by_cases hz : μ i t x = 0
      · simp only [hz, zero_smul]
      · have hin : x ∈ Metric.closedBall (centers μ i t) R := by_contra fun ho => hz (hx ho)
        have hp : (t, x) ∈ N := hTubeN (ClusterSupportTube.mem_tube (centers μ) i ht
          (Metric.closedBall_subset_closedBall (hRr.le.trans (half_le_self hr.le)) hin))
        have hwv : W t x = V t x := hEqWV hp
        rw [hfield t ht x, hauxField t ht x, hwv]
    have hCur : Integrable (μ i t) volume := memLp_one_iff_integrable.mp
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at haux (htr i) (h1 i) t ht).1
    have hrowAux : Integrable (fun x : Plane => μ i t x • v t x) volume :=
      integrable_weighted_row hCur huAux' hspeed ht
    exact ⟨hrowAux.congr hrow.symm, integral_congr_ae hrow⟩
  refine ⟨hFull.1, ?_⟩
  filter_upwards [hFull.2, ae_restrict_mem measurableSet_Ioo] with t ht htm
  have htcc := Ioo_subset_Icc_self htm
  intro i
  refine ⟨?_, ?_⟩
  · rw [(hrate t htcc i).2]
    exact (ht i).1
  · have hh := (ht i).2
    rw [hpoint t htcc i] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hnorm t htcc).2.2.1)
      (mul_nonneg (zero_le_one.trans hC) (sq_nonneg η)))

end EulerLean.Patch.LocalizedStoppedNeutralPairConcentration

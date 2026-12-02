import EulerLean.Patch.LiteralNormFullConcentration
import EulerLean.Patch.StoppedExteriorFlowLocalization
import EulerLean.Patch.SourceNormLocalization
import EulerLean.Patch.LocalizedStoppedNeutralPairConcentration

/-!
# Actual general concentration from a stopped original rough flow

Source: Lemma3.2, PDF page24. Actual carriers construct ONE compact-stream
canonical auxiliary flow transporting the SAME densities. The original
field needs no global continuity, speed or Osgood certificate. The child
estimate uses r/2, while its open receiving r-tubes lie in the actual
neighborhood where the compact exterior equals the original exterior.

The full literal budget retains the SAME arithmetic mean, its literal
derivative, Omega and Omega'. Point velocities and the actual NNReal
frame defect agree exactly. Both budget L1 certificates precede integral
comparison. No integral of |Omega| is added; the true selected-A rotation
cost remains the one in the proved physical moment estimate.

One strictly enlarged constant and smaller threshold precede ALL data.
True open essential support and a half-radius carrier follow from actual
closed carriers with a strict radius margin. Weighted velocity row
integrability and equality restore every final centroid jet to the
ORIGINAL velocity. Positive time and the honest stopped carrier remain
explicit; no full named Lemma3.2 certification is asserted.
-/

noncomputable section
namespace EulerLean.Patch.LocalizedStoppedSourceConcentration

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem exists_constants {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R = r / 4 ∧ R < r / 2 ∧ ∃ η₀ > 0, η₀ < 1 ∧ ∃ C ≥ 1,
      ∀ {η T spre : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
        (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (_hε : ∀ i, ε i ^ 2 = 1) (_hεsum : ∑ i, ε i = 0)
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
      x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (V : ℝ → Plane → Plane) (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    {Ω : ℝ → ℝ} (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T,
      SourceExteriorNormIdentification.spatialNorm (2 * r) (centers μ) V t + |Ω t| ≤ C0)
    (_hbudget : (∫ t in 0..T, LiteralNormSourceSupport.budget r ε μ V Ω t) ≤ C0),
      (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
        0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) ∧
        variance (μ i t) + deficit η (μ i t) ≤ C * η ^ 2 ∧
        Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
        0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
        (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤ C * (η * (1 + spre + t)) ^ 8 ∧
        (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) → μ i t x = 0) ∧
        C * SupportScale.polynomialRadius η (spre + t) ≤
          C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) ∧
        C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) < R / 2 ∧
        SourceEssentialSupport.essentialSupport (μ i t) ⊆
          Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) ∧
        C * SupportScale.polynomialRadius η (spre + t) < R / 2 ∧
        (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ i t) (R / 2) → μ i t x = 0)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
        HasDerivAt (centers μ i) (centroidRate (μ i) u t) t ∧
        ‖deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i‖ ≤
          C * η ^ 2 * (1 + SourceExteriorNormIdentification.hessianNorm (2 * r) (centers μ) V t)) := by
  have hr' : 0 < r / 2 := half_pos hr
  obtain ⟨ηp, hηp, hηp1, Cp, hCp, hFull⟩ :=
    LiteralNormFullConcentration.exists_constants (ι := ι) hr' hell
      (by linarith only [hrl, hr]) hC0 hCinit
  let R := r / 4
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRr : R < r / 2 := by dsimp only [R]; linarith only [hr]
  have hRlarge : R ≤ r := hRr.le.trans (half_le_self hr.le)
  let C := 1 + Cp + Cinit
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [hCp, hCinit]
  have hCpC : Cp < C := by dsimp only [C]; linarith only [hCinit]
  obtain ⟨δ, hδ, hδsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((SupportScale.tendsto_smallPower_zero C).eventually_lt_const (half_pos hR))
  let η₀ := min ηp (δ / 2)
  have hη₀ : 0 < η₀ := lt_min hηp (half_pos hδ)
  have hη01 : η₀ < 1 := (min_le_left _ _).trans_lt hηp1
  refine ⟨R, hR, rfl, hRr, η₀, hη₀, hη01, C, hC, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ hε hεsum u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hs hsep V hfield
    S hS hV hdiv hTube Ω hΩ hsup hbudget
  have hηp' : η < ηp := hηη.trans_le (min_le_left _ _)
  have hηδ : η < δ := hηη.trans ((min_le_right _ _).trans_lt (half_lt_self hδ))
  have hη1 : η ≤ 1 := hηp'.le.trans hηp1.le
  have hOuter : C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) < R / 2 :=
    hδsmall ⟨hη, hηδ⟩
  have hPoly (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      C * SupportScale.polynomialRadius η (spre + t) ≤
        C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (SupportScale.polynomialRadius_le hη hη1 (by linarith only [hpre, ht.1])
        (by linarith only [htime, ht.2])) (zero_le_one.trans hC)
  have hPolyPos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      0 < SupportScale.polynomialRadius η (spre + t) := by
    unfold SupportScale.polynomialRadius
    exact mul_pos (Real.rpow_pos_of_pos hη _)
      (Real.rpow_pos_of_pos (by linarith only [hpre, ht.1]) _)
  have hTubeSet : ClusterSupportTube.tube (centers μ) T (2 * r) ⊆ S := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have hm := (ClusterSupportTube.mem_componentTube_iff (centers μ) i T (2 * r) p).mp hi
    exact hTube p.1 hm.1 i p.2 hm.2
  obtain ⟨Pe, N, hPe, hcPe, hN, hTubeN, _, heq,
      Z, Q, haux, htr, _, huAux, U, hU, Ao, hAo, Co, hCo, hRange, hspeed, hmod⟩ :=
    StoppedExteriorFlowLocalization.exists_localized_flow hT hR.le hRlarge hr hell hrl ε
      hflow htransport h1 hTop hpos hmass (fun i => (hμ i).aemeasurable) hs
      (fun t ht i j hij => hsep t ht i j hij.symm) hS hV hdiv hTubeSet hfield
  let ρ := ClusterCompactStreamVorticity.vorticity ε μ Pe
  let v : ℝ → Plane → Plane := fun t => canonicalVelocity (ρ t)
  let W : ℝ → Plane → Plane := fun t x => StreamTestDerivatives.streamTest Pe (t, x)
  have hW : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry W) := StreamTestDerivatives.contDiff_streamTest hPe
  have huAux' : ContinuousOn (Function.uncurry v) (Icc (0 : ℝ) T ×ˢ univ) := by
    have hv : Function.uncurry v = fun p : ℝ × Plane =>
        canonicalVelocity (ClusterCompactStreamVorticity.vorticity ε μ Pe p.1) p.2 := by
      funext p; rcases p with ⟨t, x⟩; rfl
    rw [hv]
    exact huAux
  have hEqWV : EqOn (Function.uncurry W) (Function.uncurry V) N := by
    have hw : Function.uncurry W = StreamTestDerivatives.streamTest Pe := by
      funext p; rcases p with ⟨t, x⟩; rfl
    rw [hw]
    exact heq
  have hauxField (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
      v t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + W t x :=
    (ClusterCompactStreamVorticity.canonicalVelocity_at ε hflow htransport h1 hTop hPe hcPe ht x).2
  have hvAE : AEStronglyMeasurable (Function.uncurry v)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict, Measure.restrict_univ] using
      huAux'.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hsmall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (x : Plane)
      (hx : x ∈ Metric.closedBall (centers μ i t) (2 * (r / 2))) : (t, x) ∈ N := by
    apply hTubeN (ClusterSupportTube.mem_tube (centers μ) i ht _)
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hx
  have hnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
    SourceNormLocalization.norms_le ε (by positivity : 0 < 2 * (r / 2))
      (by linarith only [hr] : 2 * (r / 2) ≤ 2 * r) hN hEqWV (hsmall t ht) hS hV (hTube t ht)
  have hcenter (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      W t (centers μ i t) = V t (centers μ i t) :=
    heq (hTubeN (ClusterSupportTube.centers_mem_tube (centers μ) hr.le ht i))
  have hDefect (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
    SourceNormLocalization.sourceDefect_congr ε μ (SourceMeanCenter.center μ)
      (deriv (SourceMeanCenter.center μ)) Ω (hcenter t ht)
  have hBudgetLe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      LiteralNormSourceSupport.budget (r / 2) ε μ W Ω t ≤ LiteralNormSourceSupport.budget r ε μ V Ω t := by
    have hnV := SourceExteriorNormIdentification.norms_nonneg (2 * r) ε (centers μ) V t
    have hnW := SourceExteriorNormIdentification.norms_nonneg (2 * (r / 2)) ε (centers μ) W t
    have h := hnorm t ht
    dsimp only [LiteralNormSourceSupport.budget, RotationCost.budget]
    rw [hDefect t ht]
    nlinarith only [h.1, h.2.1, h.2.2, hnW.2.2, hnV.2.2]
  obtain ⟨_, _, _, _, _, _, _, _, _, hBudgetV⟩ :=
    LiteralNormUnstoppedSupport.coefficient_certificates hr hT hell ε haux htr
      (fun i => memLp_one_iff_integrable.mp (h1 i)) hc hμ hvAE hU hspeed hsep hS hV hTube hΩ
  have hWTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : ι, ∀ x : Plane,
      x ∈ Metric.closedBall (centers μ i t) (2 * (r / 2)) → (t, x) ∈ (univ : Set (ℝ × Plane)) :=
    fun _ _ _ _ _ => mem_univ _
  obtain ⟨_, _, _, _, _, _, _, _, _, hBudgetW⟩ :=
    LiteralNormUnstoppedSupport.coefficient_certificates hr' hT hell ε haux htr
      (fun i => memLp_one_iff_integrable.mp (h1 i)) hc hμ hvAE hU hspeed hsep
      isOpen_univ hW.contDiffOn hWTube hΩ
  have hBudgetSmall : (∫ t in 0..T, LiteralNormSourceSupport.budget (r / 2) ε μ W Ω t) ≤ C0 := by
    exact (intervalIntegral.integral_mono_ae_restrict hT.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hBudgetW)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hBudgetV)
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hBudgetLe t ht)).trans hbudget
  have hWdiv : ∀ p ∈ (univ : Set (ℝ × Plane)),
      LinearMap.trace ℝ Plane (fderiv ℝ (W p.1) p.2).toLinearMap = 0 := by
    intro p _
    exact ConvectionIntegration.trace_fderiv_streamTest
      (hPe.comp (contDiff_const.prodMk contDiff_id)) p.2
  have hMain := hFull hη hηp' hT hpre htime ε μ μ₀ hε hεsum haux htr
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ huAux'
    hU hAo hCo hRange.le hspeed hmod hsep W hauxField isOpen_univ hW.contDiffOn hWdiv hWTube hΩ
    (fun t ht => (add_le_add (hnorm t ht).1 le_rfl).trans (hsup t ht)) hBudgetSmall
  have hrate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      Integrable (fun x : Plane => μ i t x • u t x) volume ∧
        centroidRate (μ i) u t = centroidRate (μ i) v t := by
    have hrow : (fun x : Plane => μ i t x • u t x) =ᵐ[volume] fun x => μ i t x • v t x := by
      filter_upwards [hs t ht i] with x hx
      by_cases hz : μ i t x = 0
      · simp only [hz, zero_smul]
      · have hin : x ∈ Metric.closedBall (centers μ i t) R := by_contra fun ho => hz (hx ho)
        have hp : (t, x) ∈ N := hTubeN (ClusterSupportTube.mem_tube (centers μ) i ht
          (Metric.closedBall_subset_closedBall hRlarge hin))
        have hwv : W t x = V t x := hEqWV hp
        rw [hfield t ht x, hauxField t ht x, hwv]
    have hCur : Integrable (μ i t) volume := memLp_one_iff_integrable.mp
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at haux (htr i) (h1 i) t ht).1
    have hrowAux : Integrable (fun x : Plane => μ i t x • v t x) volume :=
      LocalizedStoppedNeutralPairConcentration.integrable_weighted_row hCur huAux' hspeed ht
    exact ⟨hrowAux.congr hrow.symm, integral_congr_ae hrow⟩
  constructor
  · intro t ht i
    obtain ⟨hI, hD, hID, hi24, hM0, hM24, hOldSupport, _, _⟩ := hMain.1 t ht i
    have hstrict : Cp * SupportScale.polynomialRadius η (spre + t) <
        C * SupportScale.polynomialRadius η (spre + t) :=
      mul_lt_mul_of_pos_right hCpC (hPolyPos t ht)
    have hm : AEStronglyMeasurable (μ i t) volume :=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at haux (htr i) (h1 i) t ht).1.aestronglyMeasurable
    have hEss := SourceEssentialSupport.support_subset_closed hm Metric.isClosed_closedBall hOldSupport
    refine ⟨hI, hD, hID.trans (mul_le_mul_of_nonneg_right hCpC.le (sq_nonneg η)), hi24, hM0,
      hM24.trans (mul_le_mul_of_nonneg_right hCpC.le (by positivity)), ?_, hPoly t ht,
      hOuter, ?_, (hPoly t ht).trans_lt hOuter, ?_⟩
    · filter_upwards [hOldSupport] with x hx
      exact fun hout => hx (fun hin => hout (Metric.closedBall_subset_closedBall hstrict.le hin))
    · intro x hx
      exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hEss hx)).trans_lt hstrict)
    · filter_upwards [hOldSupport] with x hx
      exact fun hout => hx (fun hin => hout (Metric.closedBall_subset_closedBall
        (hstrict.le.trans ((hPoly t ht).trans_lt hOuter).le) hin))
  · filter_upwards [hMain.2, ae_restrict_mem measurableSet_Ioo] with t ht htm
    have htcc := Ioo_subset_Icc_self htm
    intro i
    refine ⟨?_, ?_⟩
    · rw [(hrate t htcc i).2]
      exact (ht i).1
    · have hh := (ht i).2
      rw [SourceNormLocalization.sourcePointVelocity_congr ε (hcenter t htcc)] at hh
      apply hh.trans
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right hCpC.le (sq_nonneg η)
      · exact add_le_add le_rfl (hnorm t htcc).2.2
      · have hn := SourceExteriorNormIdentification.norms_nonneg (2 * (r / 2)) ε (centers μ) W t
        linarith only [hn.2.2]
      · exact mul_nonneg (zero_le_one.trans hC) (sq_nonneg η)

end EulerLean.Patch.LocalizedStoppedSourceConcentration

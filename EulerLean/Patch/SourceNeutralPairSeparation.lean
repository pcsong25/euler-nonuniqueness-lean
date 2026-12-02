import EulerLean.Patch.SourceNeutralPairVariance
import EulerLean.Patch.NeutralPairSeparation

/-!
# Actual given-exterior neutral-pair separation improvement

Source: Section7.2, PDF pp.80--81. One stopped radius, small integrated
budget threshold, core threshold and constant precede ALL original-time
transported data. The given exterior field constructs the true pair
energy/deficit concentration through SourceNeutralPairVariance. Actual
centroid transport and mutual cancellation then give a genuine vector
FTC and a displacement bound that strictly improves both stopped
separation inequalities. No scalar stream, compact tube, time-neighborhood,
variance law, centroid jet, displacement or hitting-time certificate is
supplied. The same stopped support and separation remain hypotheses;
their simultaneous removal and full Lemma3.3 are separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.SourceNeutralPairSeparation

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics
open scoped ENNReal Topology

theorem exists_constants {r ellMinus ellPlus A₀ Cinit : ℝ} (hr : 0 < r) (hMinus : 0 < ellMinus)
    (hOrder : ellMinus ≤ ellPlus) (hrl : r ≤ ellMinus / 8) (hA₀ : 0 ≤ A₀) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R < r ∧ R ≤ ellMinus / 32 ∧ ∃ δ > 0, δ ≤ 1 ∧
      ∃ η₀ > 0, η₀ < 1 ∧ η₀ < R ∧ ∃ C > 0,
      ∀ {η T : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
    (μ : Fin 2 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
    (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
    (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (_hU : 0 ≤ U) (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centroid (μ i) t) R → μ i t x = 0)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ellMinus / 2 ≤ ‖separation μ t‖ ∧ ‖separation μ t‖ ≤ 2 * ellPlus)
    (_hinitSep : ellMinus ≤ ‖separation μ 0‖ ∧ ‖separation μ 0‖ ≤ ellPlus)
    (V : ℝ → Plane → Plane)
    (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity strengths μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    (A B H : ℝ → ℝ)
    (_hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hH : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t)
    (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t ≤ A₀)
    (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r →
      ‖fderiv ℝ (V t) x‖ ≤ A t)
    (_hDB : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j x, ‖x - centroid (μ j) t‖ < 2 * r →
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (-kernel (separation μ t) + V t (centroid (μ i) t)) (t, x)‖ ≤ B t)
    (_hDH : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r →
      ‖fderiv ℝ (fderiv ℝ (V t)) x‖ ≤ H t)
    (_hcross : ∀ t ∈ Icc (0 : ℝ) T,
      ‖V t (centroid (μ 0) t) - V t (centroid (μ 1) t)‖ ≤ A t * ‖separation μ t‖)
    (_hbudgeti : Integrable (NeutralPairVarianceConcentration.budget A B H)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hbudget : (∫ t in 0..T, NeutralPairVarianceConcentration.budget A B H t) ≤ δ),
      (∀ i, AbsolutelyContinuousOnInterval (centroid (μ i)) 0 T) ∧
      AbsolutelyContinuousOnInterval (separation μ) 0 T ∧
      Integrable (differenceRate μ V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        (∀ i, HasDerivAt (centroid (μ i)) (pairRate μ V i t) t) ∧
          HasDerivAt (separation μ) (differenceRate μ V t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        separation μ t - separation μ 0 = ∫ s in 0..t, differenceRate μ V s ∧
        ‖separation μ t - separation μ 0‖ ≤ C * (ellPlus + η ^ 2) * δ ∧
        ellMinus / 2 < ‖separation μ t‖ ∧ ‖separation μ t‖ < 2 * ellPlus ∧
        (∑ i, (variance (μ i t) + deficit η (μ i t))) ≤ C * η ^ 2 ∧
        ∀ i, 0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) := by
  have hPlus : 0 ≤ ellPlus := hMinus.le.trans hOrder
  obtain ⟨R, hR, hRr, hRl, δv, hδv, hδv1, η₀, hη₀, hη01, hη0R, Cv, hCv, hVariance⟩ :=
    SourceNeutralPairVariance.exists_constants (show 0 < r / 4 by positivity) (half_pos hMinus)
      (by linarith only [hrl]) hA₀ hCinit
  have hRr' : R < r := hRr.trans (by linarith only [hr])
  have hR32 : R ≤ ellMinus / 32 := by convert! hRl using 1; ring
  let δs := ellMinus / (8 * (1 + 2 * ellPlus + Cv))
  have hδs : 0 < δs := by dsimp only [δs]; positivity
  let δ := min δv δs
  have hδ : 0 < δ := lt_min hδv hδs
  refine ⟨R, hR, hRr', hR32, δ, hδ, (min_le_left _ _).trans hδv1,
    η₀, hη₀, hη01, hη0R, 2 + Cv, by linarith only [hCv], ?_⟩
  intro η T hη hηη hT μ μ₀ u X Y hflow htransport h1 hTop hpos hheight hmass hc hinit
    hμ hu U hU hspeed hs hsep hinitSep V hfield S hS hV hdiv hTube
    A B H hA hB hH hA0 hB0 hH0 hsup hDA hDB hDH hcross hbudgeti hbudget
  have hVary := hVariance hη hηη hT μ μ₀ hflow htransport h1 hTop hpos hheight hmass hc hinit
    hμ hu hU hspeed hs (fun t ht => (hsep t ht).1) V hfield hS hV hdiv
    (fun t ht i x hx => hTube t ht i x (Metric.closedBall_subset_closedBall (by linarith only [hr]) hx))
    A B H hA hB hA0 hB0 hH0 hsup
    (fun t ht i x hx => hDA t ht i x (by linarith only [hx, hr]))
    (fun t ht i j x hx => hDB t ht i j x (by linarith only [hx, hr]))
    hcross hbudgeti (hbudget.trans (min_le_left _ _))
  have hvar (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : variance (μ 0 t) + variance (μ 1 t) ≤ Cv * η ^ 2 := by
    have hh := (hVary t ht).1
    have hd0 := ((hVary t ht).2 0).2
    have hd1 := ((hVary t ht).2 1).2
    simp only [Fin.sum_univ_two] at hh
    linarith only [hh, hd0, hd1]
  have hcost := NeutralPairSeparation.cost_from_budget hT.le hA hH hA0 hB0 hH0 hbudgeti hbudget
  have hfield' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
      u t x = canonicalVelocity (fun y => μ 0 t y - μ 1 t y) x + V t x := by
    simpa only [ClusterVarianceDynamics.clusterVorticity, vorticity_eq] using hfield t ht x
  have hVslice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) (x : Plane)
      (hx : ‖x - centroid (μ i) t‖ < 2 * R) : ContDiffAt ℝ 2 (V t) x := by
    have hm : (t, x) ∈ S := hTube t ht i x (by
      rw [Metric.mem_closedBall, dist_eq_norm]
      change ‖x - centroid (μ i) t‖ ≤ 2 * r
      linarith only [hx, hRr'])
    exact ((hV.contDiffAt (hS.mem_nhds hm)).comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hd := NeutralPairSeparation.displacement_of_variance hT hR hMinus hPlus
    (hR32.trans (by linarith only [hMinus])) hCv.le hflow htransport h1 hTop hpos hmass hc
    hμ hu hU hspeed hfield' hs hsep hvar A H hA0 hH0 hcost.1
    ((hcost.2 T ⟨hT.le, le_rfl⟩).2) hVslice
    (fun t ht i x hx => hDH t ht i x (by linarith only [hx, hRr'])) hcross
  refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, fun t ht => ?_⟩
  have hg := (hd.2.2.2.2 t ht).2
  have hη1 : η ≤ 1 := hηη.le.trans hη01.le
  have hηsq : η ^ 2 ≤ 1 := by nlinarith only [hη.le, hη1]
  have hsmall : ‖separation μ t - separation μ 0‖ ≤ ellMinus / 8 := by
    calc
      _ ≤ (2 * ellPlus + Cv * η ^ 2) * δ := hg
      _ ≤ (1 + 2 * ellPlus + Cv) * δ := by
        apply mul_le_mul_of_nonneg_right _ hδ.le
        nlinarith only [mul_le_mul_of_nonneg_left hηsq hCv.le]
      _ ≤ (1 + 2 * ellPlus + Cv) * δs :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ellMinus / 8 := by dsimp only [δs]; field_simp
  have hlo : ‖separation μ 0‖ - ‖separation μ t‖ ≤ ‖separation μ t - separation μ 0‖ := by
    simpa only [norm_sub_rev] using norm_sub_norm_le (separation μ 0) (separation μ t)
  have hhi := norm_sub_norm_le (separation μ t) (separation μ 0)
  refine ⟨(hd.2.2.2.2 t ht).1, ?_, by linarith only [hsmall, hlo, hinitSep.1, hMinus],
    by linarith only [hsmall, hhi, hinitSep.2, hMinus, hOrder], ?_, (hVary t ht).2⟩
  · exact hg.trans (mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_nonneg hCv.le hPlus, sq_nonneg η]) hδ.le)
  · exact (hVary t ht).1.trans (mul_le_mul_of_nonneg_right (by linarith only [hCv]) (sq_nonneg η))

end EulerLean.Patch.SourceNeutralPairSeparation

import EulerLean.Patch.CorrectedEnergyStatic

/-!
# Actual pair-distance variance identity about the actual centroid

Source: Section 7.1, PDF pp.75--76. The center and variance are the existing
actual integrals `CorrectedEnergyStatic.center/variance`. Unit mass derives
the zero centered first moment. Absolute integrability of every weighted
vector/scalar and product inner term precedes Fubini and expansion. No
probability-variance identity or centering condition is assumed.
-/

noncomputable section
namespace EulerLean.Patch.PairVariance

open Set Filter MeasureTheory CorrectedEnergyStatic CenteredDensityEstimate
open scoped ENNReal

def pairSquaredDensity (μ : Plane → ℝ) (q : Plane × Plane) : ℝ :=
  μ q.1 * μ q.2 * ‖q.1 - q.2‖ ^ 2

/-- Actual first/second moments are integrable under genuine bounded compact
support, about any fixed point; in particular about the literal centroid. -/
theorem integrable_centered_moments {μ : Plane → ℝ} (hTop : MemLp μ ⊤ volume)
    {d : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall d R → μ x = 0)
    (b : Plane) : Integrable μ volume ∧ Integrable (fun x => μ x • (x - b)) volume ∧
      Integrable (fun x => μ x * ‖x - b‖ ^ 2) volume := by
  refine ⟨?_, integrable_weighted hTop hs (continuous_id.sub continuous_const).continuousOn, ?_⟩
  · simpa only [smul_eq_mul, mul_one] using
      (integrable_weighted hTop hs (f := fun _ => (1 : ℝ)) continuousOn_const)
  · exact integrable_weighted hTop hs
      (((continuous_id.sub continuous_const).norm.pow 2).continuousOn)

/-- The physical pair second moment is EXACTLY twice the actual unit-mass
variance. All displayed integrals are certified integrable before the identity. -/
theorem pair_variance_identity {μ : Plane → ℝ} (hTop : MemLp μ ⊤ volume)
    (hmass : (∫ x : Plane, μ x) = 1) {d : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall d R → μ x = 0) :
    Integrable (fun x : Plane => μ x • (x - center μ)) volume ∧
      Integrable (fun x : Plane => μ x * ‖x - center μ‖ ^ 2) volume ∧
      Integrable (pairSquaredDensity μ) (volume.prod volume) ∧
      (∫ q : Plane × Plane, pairSquaredDensity μ q ∂(volume.prod volume)) = 2 * variance μ := by
  let b := center μ
  let V : Plane → Plane := fun x => μ x • (x - b)
  let G : Plane × Plane → ℝ := fun q => inner ℝ (V q.1) (V q.2)
  obtain ⟨hμ, hV, hq⟩ := integrable_centered_moments hTop hs b
  have hzero : (∫ x : Plane, V x) = 0 := by
    simpa only [V, b, CorrectedEnergyStatic.center] using first_moment_centroid hTop hs hmass
  have hGm : AEStronglyMeasurable G (volume.prod volume) :=
    continuous_inner.comp_aestronglyMeasurable
      (hV.aestronglyMeasurable.comp_fst.prodMk hV.aestronglyMeasurable.comp_snd)
  have hG : Integrable G (volume.prod volume) :=
    (hV.norm.mul_prod hV.norm).mono' hGm (Eventually.of_forall fun q => norm_inner_le_norm _ _)
  have hGzero : (∫ q : Plane × Plane, G q ∂(volume.prod volume)) = 0 := by
    rw [integral_prod _ hG]
    have hrow (x : Plane) : (∫ y : Plane, G (x, y)) = 0 := by
      calc
        _ = (innerSL ℝ (V x)) (∫ y : Plane, V y) :=
          (innerSL ℝ (V x)).integral_comp_comm hV
        _ = 0 := by rw [hzero, map_zero]
    simp only [hrow, integral_zero]
  have hLeft := hq.mul_prod hμ
  have hRight := hμ.mul_prod hq
  have hpoint (q : Plane × Plane) : pairSquaredDensity μ q =
      (μ q.1 * ‖q.1 - b‖ ^ 2) * μ q.2 + μ q.1 * (μ q.2 * ‖q.2 - b‖ ^ 2) - 2 * G q := by
    have hn : ‖q.1 - q.2‖ ^ 2 =
        ‖q.1 - b‖ ^ 2 - 2 * inner ℝ (q.1 - b) (q.2 - b) + ‖q.2 - b‖ ^ 2 := by
      calc
        _ = ‖(q.1 - b) - (q.2 - b)‖ ^ 2 := by
          apply congrArg (fun z : Plane => ‖z‖ ^ 2)
          abel
        _ = _ := norm_sub_sq_real _ _
    dsimp only [pairSquaredDensity, G, V]
    rw [real_inner_smul_left, real_inner_smul_right, hn]
    ring
  have hExpr := (hLeft.add hRight).sub (hG.const_mul 2)
  have hPair : Integrable (pairSquaredDensity μ) (volume.prod volume) :=
    hExpr.congr (Eventually.of_forall fun q => (hpoint q).symm)
  refine ⟨hV, hq, hPair, ?_⟩
  have he := integral_congr_ae (μ := (volume : Measure Plane).prod volume)
    (Eventually.of_forall hpoint)
  have hs1 := integral_add hLeft hRight
  have hs2 := integral_sub (hLeft.add hRight) (hG.const_mul 2)
  dsimp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2
  rw [he, hs2, hs1, integral_const_mul, hGzero, mul_zero, sub_zero,
    integral_prod_mul (fun x : Plane => μ x * ‖x - b‖ ^ 2) μ,
    integral_prod_mul μ (fun x : Plane => μ x * ‖x - b‖ ^ 2), hmass, mul_one, one_mul]
  change variance μ + variance μ = 2 * variance μ
  ring

end EulerLean.Patch.PairVariance

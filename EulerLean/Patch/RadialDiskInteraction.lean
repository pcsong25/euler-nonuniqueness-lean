import EulerLean.Patch.BallConvolutionOrder
import EulerLean.Patch.DiskBathtub

/-!
# Actual disk bound for radial decreasing densities

Two genuine linear disk comparisons, with a true mixed Fubini identity
between them, bound the nonlinear ball interaction of a radial density.
Obtaining a radial competitor from a general density remains separate.
-/

noncomputable section

namespace EulerLean.Patch.RadialDiskInteraction

open Set Filter MeasureTheory BallConvolutionOrder
open scoped ENNReal

theorem integrable_mixed {μ ν : Plane → ℝ} (hμ : MemLp μ 1 volume)
    (hν : MemLp ν 1 volume) (r : ℝ) :
    Integrable (fun q : Plane × Plane => weight r q.1 q.2 * μ q.1 * ν q.2) (volume.prod volume) := by
  have hi := ((memLp_one_iff_integrable.mp hμ).mul_prod
    (memLp_one_iff_integrable.mp hν)).indicator (DistanceDistribution.measurableSet_pairSet r)
  apply hi.congr
  exact Eventually.of_forall fun q => by
    by_cases hq : q ∈ DistanceDistribution.pairSet r
    · have hdist : dist q.1 q.2 < r := by simpa only [DistanceDistribution.pairSet, mem_ofPred_eq, dist_eq_norm] using hq
      simp only [indicator_of_mem hq, weight, if_pos hdist, one_mul]
    · have hdist : ¬dist q.1 q.2 < r := by simpa only [DistanceDistribution.pairSet, mem_ofPred_eq, dist_eq_norm] using hq
      simp only [indicator_of_notMem hq, weight, if_neg hdist, zero_mul]

theorem mixed_integral {μ ν : Plane → ℝ} (hμ : MemLp μ 1 volume)
    (hν : MemLp ν 1 volume) (r : ℝ) :
    Integrable (fun x => μ x * average ν r x) volume ∧
      (∫ x : Plane, μ x * average ν r x) = ∫ x : Plane, ν x * average μ r x := by
  have hi := integrable_mixed hμ hν r
  have hj := integrable_mixed hν hμ r
  have heq (x : Plane) : (∫ y : Plane, weight r x y * μ x * ν y) = μ x * average ν r x := by
    unfold BallConvolutionOrder.average
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have heq' (x : Plane) : (∫ y : Plane, weight r x y * ν x * μ y) = ν x * average μ r x := by
    unfold BallConvolutionOrder.average
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  refine ⟨hi.integral_prod_left.congr (Eventually.of_forall heq), ?_⟩
  calc
    _ = ∫ x : Plane, ∫ y : Plane, weight r x y * μ x * ν y :=
      integral_congr_ae (Eventually.of_forall fun x => (heq x).symm)
    _ = ∫ y : Plane, ∫ x : Plane, weight r x y * μ x * ν y := integral_integral_swap hi
    _ = ∫ x : Plane, ∫ y : Plane, weight r x y * ν x * μ y := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun y => by
        simp only [weight, dist_comm y x]
        ring)
    _ = _ := integral_congr_ae (Eventually.of_forall heq')

theorem distanceMass_eq_average {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) (r : ℝ) :
    DistanceDistribution.distanceMass μ r = ∫ x : Plane, μ x * average μ r x := by
  have heq : DistanceDistribution.pairDensity μ r =
      fun q : Plane × Plane => weight r q.1 q.2 * μ q.1 * μ q.2 := by
    funext q
    by_cases hq : ‖q.1 - q.2‖ < r
    · simp [DistanceDistribution.pairDensity, DistanceDistribution.pairSet, weight, dist_eq_norm, hq]
    · simp [DistanceDistribution.pairDensity, DistanceDistribution.pairSet, weight, dist_eq_norm, hq]
  rw [DistanceDistribution.distanceMass, heq, integral_prod _ (integrable_mixed hμ hμ r)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    unfold BallConvolutionOrder.average
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)

theorem disk_order (η : ℝ) (x y : Plane) (hxy : ‖x‖ ≤ ‖y‖) :
    DiskDensity.density η y ≤ DiskDensity.density η x := by
  by_cases hy : y ∈ Metric.ball (0 : Plane) η
  · have hx : x ∈ Metric.ball (0 : Plane) η := by
      simp only [Metric.mem_ball, dist_zero_right] at hy ⊢
      exact hxy.trans_lt hy
    rw [DiskDensity.density_of_mem hx, DiskDensity.density_of_mem hy]
  · rw [DiskDensity.density_of_notMem hy]
    exact DiskDensity.density_nonneg η x

theorem distanceMass_le_disk {η : ℝ} (hη : 0 < η) {μ : Plane → ℝ}
    (hμ : MemLp μ 1 volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x)
    (hbound : ∀ᵐ x ∂(volume : Measure Plane), μ x ≤ (Real.pi * η ^ 2)⁻¹)
    (hmass : (∫ x : Plane, μ x) = 1)
    (horder : ∀ x y : Plane, ‖x‖ ≤ ‖y‖ → μ y ≤ μ x) (r : ℝ) :
    DistanceDistribution.distanceMass μ r ≤ DistanceDistribution.distanceMass (DiskDensity.density η) r := by
  have hd := DiskDensity.memLp_density η 1
  have hfirst := DiskBathtub.integral_le_disk hη hμ hpos hbound hmass
    (continuous_average hμ r).aestronglyMeasurable
    (fun x => by simpa only [Real.norm_eq_abs] using abs_average_le hμ r x)
    (fun x y hxy => antitone_of_norm_le hμ horder r hxy)
  have hsecond := DiskBathtub.integral_le_disk hη hμ hpos hbound hmass
    (continuous_average hd r).aestronglyMeasurable
    (fun x => by simpa only [Real.norm_eq_abs] using abs_average_le hd r x)
    (fun x y hxy => antitone_of_norm_le hd (disk_order η) r hxy)
  rw [distanceMass_eq_average hμ r, distanceMass_eq_average hd r]
  exact hfirst.2.2.trans (((mixed_integral hd hμ r).2).trans_le hsecond.2.2)

end EulerLean.Patch.RadialDiskInteraction

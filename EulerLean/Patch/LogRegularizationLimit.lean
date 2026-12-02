import EulerLean.Patch.LogEnergyLayerCake
import EulerLean.Patch.LogPotentialGradient

/-!
# Genuine fixed-density logarithmic energy regularization limit

The regularized and singular energies are actual absolutely integrable
pair densities. A stationary product majorant and the genuine null
diagonal justify the limit; no material energy law is assumed.
-/

noncomputable section

namespace EulerLean.Patch.LogRegularizationLimit

open Set Filter MeasureTheory Measure LogPotentialGradient LogEnergyIntegrability
open scoped ENNReal Topology

def density (ε : ℝ) (ω : Plane → ℝ) (q : Plane × Plane) : ℝ :=
  (ω q.1 * ω q.2) * regularizedLog ε (q.1 - q.2)

def energy (ε : ℝ) (ω : Plane → ℝ) : ℝ := ∫ q : Plane × Plane, density ε ω q ∂(volume.prod volume)

theorem integrable_density {ω : Plane → ℝ} (h1 : MemLp ω 1 volume) {R ε : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → ω x = 0)
    (hε : 0 < ε) : Integrable (density ε ω) (volume.prod volume) := by
  let S := 2 * max R 0
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) S).exists_bound_of_continuousOn
    (contDiff_regularizedLog hε).continuous.continuousOn
  have hω := memLp_one_iff_integrable.mp h1
  have hm : AEStronglyMeasurable (density ε ω) (volume.prod volume) :=
    (h1.aestronglyMeasurable.comp_fst.mul h1.aestronglyMeasurable.comp_snd).mul
      ((contDiff_regularizedLog hε).continuous.measurable.comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  apply ((hω.norm.mul_prod hω.norm).const_mul C).mono' hm
  filter_upwards [quasiMeasurePreserving_fst.ae hs, quasiMeasurePreserving_snd.ae hs] with q hx hy
  by_cases hz : ω q.1 * ω q.2 = 0
  · simp only [density, hz, zero_mul, norm_zero]
    have heq : ‖ω q.1‖ * ‖ω q.2‖ = 0 := by rw [← norm_mul, hz, norm_zero]
    rw [heq, mul_zero]
  have hxR : ‖q.1‖ ≤ R := by
    by_contra hn
    exact (mul_ne_zero_iff.mp hz).1 (hx (by simpa only [Metric.mem_closedBall, dist_zero_right] using hn))
  have hyR : ‖q.2‖ ≤ R := by
    by_contra hn
    exact (mul_ne_zero_iff.mp hz).2 (hy (by simpa only [Metric.mem_closedBall, dist_zero_right] using hn))
  have hqS : q.1 - q.2 ∈ Metric.closedBall (0 : Plane) S := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (norm_sub_le _ _).trans (by dsimp [S]; linarith [le_max_left R 0])
  rw [density, norm_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hC _ hqS)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_comm _ _)

theorem tendsto_energy {ω : Plane → ℝ} (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume)
    {R : ℝ} (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → ω x = 0)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => energy (ε n) ω) atTop (𝓝 (-selfEnergy ω)) := by
  have hi := integrable_log_interaction h1 hTop hs
  have hω := memLp_one_iff_integrable.mp h1
  have hmajor := hi.norm.add ((hω.norm.mul_prod hω.norm).const_mul (Real.log 2 / 2))
  have ht : Tendsto (fun n => energy (ε n) ω) atTop
      (𝓝 (∫ q : Plane × Plane, logKernel (q.1 - q.2) * ω q.1 * ω q.2 ∂(volume.prod volume))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun q : Plane × Plane => ‖logKernel (q.1 - q.2) * ω q.1 * ω q.2‖ +
        (Real.log 2 / 2) * (‖ω q.1‖ * ‖ω q.2‖))
    · exact Eventually.of_forall fun n => (integrable_density h1 hs (hεpos n)).aestronglyMeasurable
    · filter_upwards [hε.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
      filter_upwards [LogEnergyLayerCake.ae_off_diagonal] with q hq
      have hb := abs_regularizedLog_le (hεpos n) hn.le (sub_ne_zero.mpr hq)
      rw [density, norm_mul, norm_mul, Real.norm_eq_abs (regularizedLog _ _)]
      have hh := mul_le_mul_of_nonneg_left hb (mul_nonneg (norm_nonneg (ω q.1)) (norm_nonneg (ω q.2)))
      simpa only [norm_mul, Real.norm_eq_abs, mul_add, mul_comm, mul_left_comm, mul_assoc] using hh
    · exact hmajor
    · filter_upwards [LogEnergyLayerCake.ae_off_diagonal] with q hq
      have ht := (tendsto_regularizedLog hε (sub_ne_zero.mpr hq)).const_mul (ω q.1 * ω q.2)
      simpa only [density, mul_assoc, mul_left_comm, mul_comm] using ht
  simpa only [selfEnergy, neg_neg] using ht

end EulerLean.Patch.LogRegularizationLimit

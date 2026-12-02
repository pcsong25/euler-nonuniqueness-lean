import EulerLean.Patch.LogEnergyIntegrability
import EulerLean.Patch.DiskDensity
import EulerLean.Euler.KernelTransportStability

/-!
# Actual pair-distance distributions of nonnegative unit-mass densities

Source: Section 7.1, PDF p.75. All product integrabilities are proved from
the actual L1 density before Fubini. The L-infinity norm yields the true
small-radius pi*r^2 bound; essential support yields eventual mass one.
No symmetric-decreasing rearrangement inequality or energy deficit sign
is assumed or asserted.
-/

noncomputable section

namespace EulerLean.Patch.DistanceDistribution

open Set Filter MeasureTheory Measure
open scoped ENNReal Topology

def pairSet (r : ℝ) : Set (Plane × Plane) := {q | ‖q.1 - q.2‖ < r}

def pairDensity (μ : Plane → ℝ) (r : ℝ) : Plane × Plane → ℝ :=
  (pairSet r).indicator (fun q => μ q.1 * μ q.2)

def distanceMass (μ : Plane → ℝ) (r : ℝ) : ℝ :=
  ∫ q : Plane × Plane, pairDensity μ r q ∂(volume.prod volume)

theorem measurableSet_pairSet (r : ℝ) : MeasurableSet (pairSet r) :=
  (continuous_fst.sub continuous_snd).norm.measurable measurableSet_Iio

theorem integrable_pairDensity {μ : Plane → ℝ} (h1 : MemLp μ 1 volume) (r : ℝ) :
    Integrable (pairDensity μ r) (volume.prod volume) :=
  ((memLp_one_iff_integrable.mp h1).mul_prod (memLp_one_iff_integrable.mp h1)).indicator
    (measurableSet_pairSet r)

theorem ae_pair_nonneg {μ : Plane → ℝ} (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x) :
    ∀ᵐ q : Plane × Plane ∂(volume.prod volume), 0 ≤ μ q.1 * μ q.2 := by
  filter_upwards [quasiMeasurePreserving_fst.ae h0, quasiMeasurePreserving_snd.ae h0] with q hx hy
  exact mul_nonneg hx hy

theorem ae_pairDensity_nonneg {μ : Plane → ℝ} (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x) (r : ℝ) :
    ∀ᵐ q : Plane × Plane ∂(volume.prod volume), 0 ≤ pairDensity μ r q := by
  filter_upwards [ae_pair_nonneg h0] with q hq
  by_cases h : q ∈ pairSet r
  · simpa only [pairDensity, indicator_of_mem h] using hq
  · simp only [pairDensity, indicator_of_notMem h, le_refl]

theorem distanceMass_nonneg {μ : Plane → ℝ} (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x) (r : ℝ) :
    0 ≤ distanceMass μ r := integral_nonneg_of_ae (ae_pairDensity_nonneg h0 r)

theorem distanceMass_le_one {μ : Plane → ℝ} (h1 : MemLp μ 1 volume)
    (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1) (r : ℝ) :
    distanceMass μ r ≤ 1 := by
  have hi := memLp_one_iff_integrable.mp h1
  have hb : distanceMass μ r ≤ ∫ q : Plane × Plane, μ q.1 * μ q.2 ∂(volume.prod volume) := by
    apply integral_mono_ae (integrable_pairDensity h1 r) (hi.mul_prod hi)
    filter_upwards [ae_pair_nonneg h0] with q hq
    by_cases h : q ∈ pairSet r
    · simp only [pairDensity, indicator_of_mem h, le_refl]
    · simpa only [pairDensity, indicator_of_notMem h] using hq
  simpa only [integral_prod_mul, hmass, one_mul] using hb

theorem distanceMass_mono {μ : Plane → ℝ} (h1 : MemLp μ 1 volume)
    (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x) : Monotone (distanceMass μ) := by
  intro r s hrs
  apply integral_mono_ae (integrable_pairDensity h1 r) (integrable_pairDensity h1 s)
  filter_upwards [ae_pair_nonneg h0] with q hq
  by_cases hr : q ∈ pairSet r
  · have hs : q ∈ pairSet s := lt_of_lt_of_le hr hrs
    simp only [pairDensity, indicator_of_mem hr, indicator_of_mem hs, le_refl]
  · by_cases hs : q ∈ pairSet s
    · simpa only [pairDensity, indicator_of_notMem hr, indicator_of_mem hs] using hq
    · simp only [pairDensity, indicator_of_notMem hr, indicator_of_notMem hs, le_refl]

theorem measurable_distanceMass {μ : Plane → ℝ} (h1 : MemLp μ 1 volume)
    (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x) : Measurable (distanceMass μ) :=
  (distanceMass_mono h1 h0).measurable

theorem distanceMass_eq_zero_of_nonpos (μ : Plane → ℝ) {r : ℝ} (hr : r ≤ 0) :
    distanceMass μ r = 0 := by
  have hs : pairSet r = ∅ := by
    ext q
    simp only [pairSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact not_lt.mpr ((norm_nonneg _).trans' hr)
  simp only [distanceMass, pairDensity, hs, indicator_empty, integral_zero]

theorem pairDensity_apply (μ : Plane → ℝ) (r : ℝ) (x y : Plane) :
    pairDensity μ r (x, y) = μ x *
      ((Metric.ball (0 : Plane) r).indicator (fun _ => (1 : ℝ)) (x - y) * μ y) := by
  by_cases h : ‖x - y‖ < r
  · have hq : (x, y) ∈ pairSet r := h
    have hz : x - y ∈ Metric.ball (0 : Plane) r := by simpa only [Metric.mem_ball, dist_zero_right] using h
    simp only [pairDensity, indicator_of_mem hq, indicator_of_mem hz, one_mul]
  · have hq : (x, y) ∉ pairSet r := h
    have hz : x - y ∉ Metric.ball (0 : Plane) r := by simpa only [Metric.mem_ball, dist_zero_right] using h
    simp only [pairDensity, indicator_of_notMem hq, indicator_of_notMem hz, zero_mul, mul_zero]

/-- Actual weighted integration against the translated ball uses the
proved finite essential supremum, rather than a pointwise bound oracle. -/
theorem distanceMass_le_small_radius {μ : Plane → ℝ} (h1 : MemLp μ 1 volume)
    (hTop : MemLp μ ⊤ volume) (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x)
    (hmass : (∫ x : Plane, μ x) = 1) {r : ℝ} (hr : 0 < r) :
    distanceMass μ r ≤ Real.pi * r ^ 2 * (eLpNorm μ ⊤ volume).toReal := by
  let g : Plane → ℝ := (Metric.ball (0 : Plane) r).indicator (fun _ => 1)
  let C := (eLpNorm μ ⊤ volume).toReal
  have hg : Integrable g volume :=
    (integrableOn_const measure_ball_ne_top : IntegrableOn (fun _ : Plane => (1 : ℝ)) (Metric.ball 0 r) volume)
      |>.integrable_indicator measurableSet_ball
  have hg0 (z : Plane) : 0 ≤ g z := indicator_nonneg (fun _ _ => zero_le_one) z
  have hinner (x : Plane) := Euler.KernelTransportStability.weighted_comp_integrable_and_le
    ((volume : Measure Plane).measurePreserving_sub_left x) hTop hg hg0
  have hgi : (∫ z : Plane, g z) = Real.pi * r ^ 2 := by
    change (∫ z : Plane, (Metric.ball (0 : Plane) r).indicator (fun _ => (1 : ℝ)) z) = _
    rw [integral_indicator measurableSet_ball, setIntegral_const, Measure.real, smul_eq_mul, mul_one]
    exact DiskDensity.volume_ball_toReal hr
  have heq (x : Plane) : (∫ y : Plane, pairDensity μ r (x, y)) =
      μ x * ∫ y : Plane, ‖μ y‖ * g (x - y) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h0] with y hy
    rw [pairDensity_apply, Real.norm_of_nonneg hy]
    ring
  have hi := (integrable_pairDensity h1 r).integral_prod_left
  have hm : Integrable (fun x : Plane => μ x * (C * (Real.pi * r ^ 2))) volume :=
    (memLp_one_iff_integrable.mp h1).mul_const _
  calc
    distanceMass μ r = ∫ x : Plane, μ x * ∫ y : Plane, ‖μ y‖ * g (x - y) := by
      rw [distanceMass, integral_prod _ (integrable_pairDensity h1 r)]
      exact integral_congr_ae (Eventually.of_forall heq)
    _ ≤ ∫ x : Plane, μ x * (C * (Real.pi * r ^ 2)) := by
      apply integral_mono_ae (by simpa only [heq] using hi) hm
      filter_upwards [h0] with x hx
      exact mul_le_mul_of_nonneg_left (by simpa only [hgi] using (hinner x).2) hx
    _ = _ := by rw [integral_mul_const, hmass, one_mul]; ring

theorem distanceMass_eq_one_of_ae_distance {μ : Plane → ℝ} (h1 : MemLp μ 1 volume)
    (hmass : (∫ x : Plane, μ x) = 1) {r : ℝ}
    (hdist : ∀ᵐ q : Plane × Plane ∂(volume.prod volume), μ q.1 * μ q.2 ≠ 0 → ‖q.1 - q.2‖ < r) :
    distanceMass μ r = 1 := by
  have heq : pairDensity μ r =ᵐ[volume.prod volume] fun q => μ q.1 * μ q.2 := by
    filter_upwards [hdist] with q hq
    by_cases hz : μ q.1 * μ q.2 = 0
    · by_cases hm : q ∈ pairSet r
      · simp only [pairDensity, indicator_of_mem hm, hz]
      · simp only [pairDensity, indicator_of_notMem hm, hz]
    · exact indicator_of_mem (show q ∈ pairSet r from hq hz) _
  have hi := memLp_one_iff_integrable.mp h1
  rw [distanceMass, integral_congr_ae heq, integral_prod _ (hi.mul_prod hi)]
  simp_rw [integral_const_mul]
  rw [integral_mul_const, hmass, one_mul]

/-- Beyond the actual compact essential-support diameter the pair mass
is exactly one. No pointwise support of the chosen density is asserted. -/
theorem distanceMass_eq_one_of_support {μ : Plane → ℝ} (h1 : MemLp μ 1 volume)
    (hmass : (∫ x : Plane, μ x) = 1) {R r : ℝ}
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    (hr : 2 * R < r) : distanceMass μ r = 1 := by
  apply distanceMass_eq_one_of_ae_distance h1 hmass
  filter_upwards [quasiMeasurePreserving_fst.ae hsupport, quasiMeasurePreserving_snd.ae hsupport] with q hx hy
  intro hz
  have hx0 : μ q.1 ≠ 0 := (mul_ne_zero_iff.mp hz).1
  have hy0 : μ q.2 ≠ 0 := (mul_ne_zero_iff.mp hz).2
  have hxR : ‖q.1‖ ≤ R := by
    have hm : q.1 ∈ Metric.closedBall (0 : Plane) R := by_contra fun hn => hx0 (hx hn)
    simpa only [Metric.mem_closedBall, dist_zero_right] using hm
  have hyR : ‖q.2‖ ≤ R := by
    have hm : q.2 ∈ Metric.closedBall (0 : Plane) R := by_contra fun hn => hy0 (hy hn)
    simpa only [Metric.mem_closedBall, dist_zero_right] using hm
  exact ((norm_sub_le _ _).trans (by linarith)).trans_lt hr

theorem distanceMass_disk_eq_one {η r : ℝ} (hη : 0 < η) (hr : 2 * η ≤ r) :
    distanceMass (DiskDensity.density η) r = 1 := by
  apply distanceMass_eq_one_of_ae_distance (DiskDensity.memLp_density η 1) (DiskDensity.integral_density hη)
  exact Eventually.of_forall fun q hq => by
    have hx : q.1 ∈ Metric.ball (0 : Plane) η := by
      by_contra hn
      exact hq (by rw [DiskDensity.density_of_notMem hn, zero_mul])
    have hy : q.2 ∈ Metric.ball (0 : Plane) η := by
      by_contra hn
      exact hq (by rw [DiskDensity.density_of_notMem hn, mul_zero])
    have hxη : ‖q.1‖ < η := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hyη : ‖q.2‖ < η := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    exact (norm_sub_le _ _).trans_lt (by linarith)

end EulerLean.Patch.DistanceDistribution

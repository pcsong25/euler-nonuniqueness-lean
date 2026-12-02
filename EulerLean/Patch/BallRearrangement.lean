import EulerLean.Patch.PolarizationMaximizer
import EulerLean.Patch.DensityMollification
import EulerLean.Patch.RadialDiskInteraction
import EulerLean.Patch.LogEnergyLayerCake

/-!
# Actual ball-kernel rearrangement and logarithmic deficit sign

Source: Section7.1, page75. An actual compact inward-polarization maximum
gives a radial competitor with the SAME mass and exact height. The proved
radial disk comparison bounds its ball interaction. Genuine compact smooth
approximations and actual L1 stability then pass the inequality to the
original bounded measurable density. No rearrangement or limiting
competitor is assumed. The signed layer-cake identity gives the deficit
sign only after the actual ball comparison has been established.
-/

noncomputable section

namespace EulerLean.Patch.BallRearrangement

open Set Filter MeasureTheory DistanceDistribution
open scoped ENNReal NNReal Topology

theorem distanceMass_le_disk_lipschitz {η : ℝ} (hη : 0 < η)
    {μ : Plane → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K μ)
    (h0 : ∀ x, 0 ≤ μ x) (hM : ∀ x, μ x ≤ (Real.pi * η ^ 2)⁻¹) {R : ℝ}
    (hs : ∀ x, x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    (hmass : (∫ x : Plane, μ x) = 1) (r : ℝ) :
    distanceMass μ r ≤ distanceMass (DiskDensity.density η) r := by
  obtain ⟨f, _, hfclass, hf1, hfmass, hdom, _, _, horder⟩ :=
    PolarizationMaximizer.exists_radial_dominator_of_support hLip h0 hM hs
  exact (hdom r).trans (RadialDiskInteraction.distanceMass_le_disk hη hf1
    (Eventually.of_forall fun x => (hfclass.2.1 x).1)
    (Eventually.of_forall fun x => (hfclass.2.1 x).2) (hfmass.trans hmass) horder r)

theorem norm_one_eq_one {μ : Plane → ℝ} (h1 : MemLp μ 1 volume)
    (h0 : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1) :
    (eLpNorm μ 1 volume).toReal = 1 := by
  rw [← Euler.integral_norm_vorticity_eq_eLpNorm_one_toReal h1, ← hmass]
  exact integral_congr_ae (h0.mono fun x hx => Real.norm_of_nonneg hx)

/-- Genuine ball-kernel comparison for the original bounded measurable
probability density, even without being given an equimeasurability oracle. -/
theorem distanceMass_le_disk {η : ℝ} (hη : 0 < η) {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume)
    (h0 : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x)
    (hM : ∀ᵐ x ∂(volume : Measure Plane), μ x ≤ (Real.pi * η ^ 2)⁻¹)
    (hmass : (∫ x : Plane, μ x) = 1) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    (r : ℝ) : distanceMass μ r ≤ distanceMass (DiskDensity.density η) r := by
  have hb := h0.and hM
  let f := DensityMollification.density μ
  have hfnorm (n : ℕ) : (eLpNorm (f n) 1 volume).toReal = 1 :=
    norm_one_eq_one (DensityMollification.memLp_one_density h1 n)
      (Eventually.of_forall fun x => (DensityMollification.nonneg_le h1 hb n x).1)
      ((DensityMollification.integral_density h1 n).trans hmass)
  have hμnorm := norm_one_eq_one h1 h0 hmass
  have hle (n : ℕ) : distanceMass (f n) r ≤ distanceMass (DiskDensity.density η) r := by
    obtain ⟨K, hK⟩ := DensityMollification.exists_lipschitz_density h1 hs n
    have hsfn : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) (max R 0 + 2) → f n x = 0 := by
      intro x hx
      by_contra hn
      exact hx (Metric.ball_subset_closedBall
        ((DensityMollification.tsupport_density_subset hs n) (subset_tsupport (f n) hn)))
    exact distanceMass_le_disk_lipschitz hη hK
      (fun x => (DensityMollification.nonneg_le h1 hb n x).1)
      (fun x => (DensityMollification.nonneg_le h1 hb n x).2) hsfn
      ((DensityMollification.integral_density h1 n).trans hmass) r
  have hbound (n : ℕ) : ‖distanceMass (f n) r - distanceMass μ r‖ ≤
      2 * (eLpNorm (fun x => f n x - μ x) 1 volume).toReal := by
    have hh := PolarizationStability.abs_distanceMass_sub_le (DensityMollification.memLp_one_density h1 n) h1 r
    change |distanceMass (f n) r - distanceMass μ r| ≤
      ((eLpNorm (f n) 1 volume).toReal + (eLpNorm μ 1 volume).toReal) *
        (eLpNorm (fun x => f n x - μ x) 1 volume).toReal at hh
    simpa only [Real.norm_eq_abs, hfnorm n, hμnorm, one_add_one_eq_two] using hh
  have hzero : Tendsto (fun n => distanceMass (f n) r - distanceMass μ r) atTop (𝓝 0) := by
    apply squeeze_zero_norm hbound
    simpa only [mul_zero] using (DensityMollification.tendsto_eLpNorm_sub_one h1 hs hb).const_mul 2
  have hlim : Tendsto (fun n => distanceMass (f n) r) atTop (𝓝 (distanceMass μ r)) := by
    simpa only [sub_add_cancel, zero_add] using hzero.add_const (distanceMass μ r)
  exact le_of_tendsto hlim (Eventually.of_forall hle)

/-- The source logarithmic deficit has its actual nonnegative sign.
The height bound derives boundedness; true rearrangement is proved before
the nonnegative signed layer integral is used. -/
theorem deficit_nonneg {η : ℝ} (hη : 0 < η) {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume)
    (h0 : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x)
    (hM : ∀ᵐ x ∂(volume : Measure Plane), μ x ≤ (Real.pi * η ^ 2)⁻¹)
    (hmass : (∫ x : Plane, μ x) = 1) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) :
    0 ≤ LogEnergyIntegrability.selfEnergy (DiskDensity.density η) - LogEnergyIntegrability.selfEnergy μ := by
  have hTop : MemLp μ ⊤ volume := memLp_top_of_bound h1.aestronglyMeasurable
    ((Real.pi * η ^ 2)⁻¹) ((h0.and hM).mono fun x hx => by
      simpa only [Real.norm_of_nonneg hx.1] using hx.2)
  have he := LogEnergyLayerCake.disk_deficit_eq_layer_integral hη h1 hTop h0 hmass hs
  rw [he.2]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact div_nonneg (sub_nonneg.mpr (distanceMass_le_disk hη h1 h0 hM hmass hs r)) hr.le

end EulerLean.Patch.BallRearrangement

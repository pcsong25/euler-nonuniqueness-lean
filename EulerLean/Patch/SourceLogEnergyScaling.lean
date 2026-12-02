import EulerLean.Euler.CanonicalSpatialRescaling
import EulerLean.Patch.CorrectedEnergyStatic
import EulerLean.Patch.LogEnergyLayerCake

/-!
# Actual logarithmic energy and deficit under source normalization (3.11)

The component probability density has factor d^2 and circulation divisor
one. Genuine physical and normalized product log integrability precede
the two-variable change of variables. The log identity is used only off
the genuine null diagonal. Since selfEnergy has a MINUS sign, its shift
is PLUS log d for unit mass. The reference disk has the SAME shift, so
the actual source deficit is invariant. No energy identity is an input.
-/

noncomputable section
namespace EulerLean.Patch.SourceLogEnergyScaling
open Set Filter MeasureTheory Euler CanonicalSpatialRescaling
open LogEnergyIntegrability CorrectedEnergyStatic
open scoped ENNReal

private theorem pair_dilation {d : ℝ} (hd : 0 < d) {F : Plane × Plane → ℝ}
    (hF : Integrable F (volume.prod volume)) :
    Integrable (fun q : Plane × Plane => d^4 * F (d • q)) (volume.prod volume) ∧
      (∫ q : Plane × Plane, d^4 * F (d • q) ∂(volume.prod volume)) =
        ∫ q : Plane × Plane, F q ∂(volume.prod volume) := by
  refine ⟨(hF.comp_smul hd.ne').const_mul _, ?_⟩
  rw [integral_const_mul]
  have hdim : Module.finrank ℝ (Plane × Plane) = 4 := by
    rw [Module.finrank_prod, Complex.finrank_real_complex]
  have hh := (volume.prod volume : Measure (Plane × Plane)).integral_comp_smul_of_nonneg F d
    (hR := hd.le)
  rw [hdim, smul_eq_mul] at hh
  rw [hh, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 hd.ne'), one_mul]

/-- This logarithm identity intentionally excludes the singular origin. -/
theorem logKernel_dilation {d : ℝ} (hd : 0 < d) {z : Plane} (hz : z ≠ 0) :
    logKernel (d • z) = Real.log d + logKernel z := by
  rw [logKernel, norm_smul, Real.norm_of_nonneg hd.le,
    Real.log_mul hd.ne' (norm_ne_zero_iff.mpr hz)]
  rfl

/-- Actual finite carrier data supply both product L1 certificates before
the energy shift. The identity is valid even for signed finite densities. -/
theorem selfEnergy_dilation {d : ℝ} (hd : 0 < d) {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume) {b : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b R → μ x = 0) :
    Integrable (fun q : Plane × Plane => logKernel (q.1-q.2)*μ q.1*μ q.2) (volume.prod volume) ∧
      Integrable (fun q : Plane × Plane => logKernel (q.1-q.2)*density d 1 μ q.1*density d 1 μ q.2)
        (volume.prod volume) ∧
      selfEnergy (density d 1 μ) = selfEnergy μ + Real.log d * (∫ x : Plane, μ x)^2 := by
  have hsOpen : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball b (R+1) → μ x = 0 := by
    filter_upwards [hs] with x hx
    intro hn
    exact hx (fun hc => hn (Metric.closedBall_subset_ball (by linarith) hc))
  have hs0 := LogarithmicTaylor.ae_support_origin hsOpen
  have hLog := integrable_log_interaction h1 hTop hs0
  have hμ : Integrable μ volume := memLp_one_iff_integrable.mp h1
  have hMass := hμ.mul_prod hμ
  let J : Plane × Plane → ℝ := fun q =>
    logKernel (q.1-q.2)*μ q.1*μ q.2-Real.log d*(μ q.1*μ q.2)
  have hJ : Integrable J (volume.prod volume) := hLog.sub (hMass.const_mul (Real.log d))
  have hPair := pair_dilation hd hJ
  have hEq : (fun q : Plane × Plane =>
      logKernel (q.1-q.2)*density d 1 μ q.1*density d 1 μ q.2) =ᵐ[volume.prod volume]
      (fun q => d^4 * J (d • q)) := by
    filter_upwards [LogEnergyLayerCake.ae_off_diagonal] with q hq
    have hh := logKernel_dilation hd (sub_ne_zero.mpr hq)
    rw [smul_sub] at hh
    change logKernel (q.1-q.2)*(d^2/1*μ (d • q.1))*(d^2/1*μ (d • q.2)) =
      d^4*(logKernel (d • q.1-d • q.2)*μ (d • q.1)*μ (d • q.2)-
        Real.log d*(μ (d • q.1)*μ (d • q.2)))
    rw [hh]
    ring
  have hNorm : Integrable (fun q : Plane × Plane =>
      logKernel (q.1-q.2)*density d 1 μ q.1*density d 1 μ q.2) (volume.prod volume) :=
    hPair.1.congr hEq.symm
  have hIntegral : (∫ q : Plane × Plane,
      logKernel (q.1-q.2)*density d 1 μ q.1*density d 1 μ q.2 ∂(volume.prod volume)) =
      (∫ q : Plane × Plane, logKernel (q.1-q.2)*μ q.1*μ q.2 ∂(volume.prod volume))-
        Real.log d*(∫ x : Plane, μ x)^2 := by
    rw [integral_congr_ae hEq, hPair.2]
    dsimp only [J]
    rw [integral_sub hLog (hMass.const_mul _), integral_const_mul, integral_prod_mul]
    ring
  refine ⟨hLog, hNorm, ?_⟩
  unfold selfEnergy
  rw [hIntegral]
  ring

/-- The actual normalized reference disk, pointwise including its boundary. -/
theorem disk_density {d a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    density d 1 (DiskDensity.density a) = DiskDensity.density (a/d) := by
  funext y
  have hball : d • y ∈ Metric.ball (0 : Plane) a ↔ y ∈ Metric.ball (0 : Plane) (a/d) := by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hd.le]
    constructor
    · intro h
      exact (lt_div_iff₀ hd).2 (by nlinarith)
    · intro h
      have hh := (lt_div_iff₀ hd).1 h
      nlinarith
  by_cases hy : y ∈ Metric.ball (0 : Plane) (a/d)
  · rw [density, DiskDensity.density_of_mem (hball.mpr hy), DiskDensity.density_of_mem hy]
    field_simp
  · rw [density, DiskDensity.density_of_notMem (mt hball.mp hy), DiskDensity.density_of_notMem hy,
      mul_zero]

/-- Unit mass cancels the SAME genuine logarithmic shift in both terms
of the literal source deficit; all four product rows are integrable. -/
theorem deficit_dilation {d a : ℝ} (hd : 0 < d) (ha : 0 < a) {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hmass : (∫ x : Plane, μ x) = 1) {b : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b R → μ x = 0) :
    Integrable (fun q : Plane × Plane => logKernel (q.1-q.2)*μ q.1*μ q.2) (volume.prod volume) ∧
      Integrable (fun q : Plane × Plane => logKernel (q.1-q.2)*density d 1 μ q.1*density d 1 μ q.2)
        (volume.prod volume) ∧
      Integrable (fun q : Plane × Plane =>
        logKernel (q.1-q.2)*DiskDensity.density a q.1*DiskDensity.density a q.2) (volume.prod volume) ∧
      Integrable (fun q : Plane × Plane =>
        logKernel (q.1-q.2)*DiskDensity.density (a/d) q.1*DiskDensity.density (a/d) q.2)
        (volume.prod volume) ∧
      CorrectedEnergyStatic.deficit (a/d) (density d 1 μ) = CorrectedEnergyStatic.deficit a μ := by
  have hμ := selfEnergy_dilation hd h1 hTop hs
  have hDisk := selfEnergy_dilation hd (DiskDensity.memLp_density a 1)
    (DiskDensity.memLp_density a ⊤) (b := (0 : Plane)) (R := a)
    (Eventually.of_forall fun x hx => DiskDensity.density_of_notMem
      (fun hn => hx (Metric.ball_subset_closedBall hn)))
  rw [disk_density hd ha] at hDisk
  refine ⟨hμ.1, hμ.2.1, hDisk.1, hDisk.2.1, ?_⟩
  unfold CorrectedEnergyStatic.deficit
  rw [hμ.2.2, hDisk.2.2, hmass, DiskDensity.integral_density ha]
  ring

end EulerLean.Patch.SourceLogEnergyScaling

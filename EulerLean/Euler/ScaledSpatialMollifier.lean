import EulerLean.Euler.SpatialLpScaling
import EulerLean.Euler.MollifierApproximation
import EulerLean.Euler.MollifiedEulerLpTime

/-!
# Exact two-dimensional scaling of the spatial mollifier

Source: the inverse smoothing-radius coefficient used before (6.7), PDF p.65.
The actual kernel is rho_epsilon(x)=epsilon^(-2) rho(epsilon^(-1) x).
The real chain rule identifies its actual directional derivative; the
two-dimensional Lebesgue dilation and genuine finite L1 certificates give
the exact derivative norm epsilon^(-1) times the original derivative norm.

A fixed actual normalized smooth positive unit-ball bump supplies a mollifier
for EVERY positive radius. The last theorem substitutes the exact scaling
into the already proved actual L3 time increment estimate. No time derivative,
spatial approximation error or final one-half modulus is assumed or asserted.
-/

noncomputable section
namespace EulerLean.Euler.ScaledSpatialMollifier

open Set Filter MeasureTheory CompactLabelTransport BoundedEulerTimeAverages
open SmoothedResidual MollifiedEulerLpTime
open scoped ENNReal Topology

def scale (ε : ℝ) (ρ : Plane → ℝ) (x : Plane) : ℝ :=
  (ε ^ 2)⁻¹ * ρ (ε⁻¹ • x)

theorem scale_eq_density (ε : ℝ) (ρ : Plane → ℝ) :
    scale ε ρ = CanonicalSpatialRescaling.density ε⁻¹ 1 ρ := by
  funext x
  simp only [scale, CanonicalSpatialRescaling.density, div_one, inv_pow]

theorem contDiff_scale {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (scale ε ρ) := by
  unfold scale
  fun_prop

theorem hasCompactSupport_scale {ε : ℝ} (hε : 0 < ε) {ρ : Plane → ℝ}
    (hc : HasCompactSupport ρ) : HasCompactSupport (scale ε ρ) :=
  (hc.comp_smul (inv_ne_zero hε.ne')).mul_left

theorem scale_nonneg {ρ : Plane → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (ε : ℝ) (x : Plane) :
    0 ≤ scale ε ρ x := mul_nonneg (inv_nonneg.mpr (sq_nonneg ε)) (hρ _)

theorem integral_scale {ε : ℝ} (hε : 0 < ε) {ρ : Plane → ℝ} (hρ : Integrable ρ volume) :
    Integrable (scale ε ρ) volume ∧ (∫ x, scale ε ρ x) = ∫ x, ρ x := by
  rw [scale_eq_density]
  simpa only [inv_one, one_mul] using
    CanonicalSpatialRescaling.integral_density (inv_pos.mpr hε) 1 hρ

theorem norm_one_scale {ε : ℝ} (hε : 0 < ε) {ρ : Plane → ℝ} (hρ : MemLp ρ 1 volume) :
    MemLp (scale ε ρ) 1 volume ∧ (eLpNorm (scale ε ρ) 1 volume).toReal = (eLpNorm ρ 1 volume).toReal := by
  rw [scale_eq_density]
  simpa only [SpatialLpScaling.normFactor_one (inv_pos.mpr hε), inv_one, one_mul] using
    SpatialLpScaling.finite_real_norm (inv_pos.mpr hε) zero_lt_one hρ

/-- The actual Frechet derivative, before evaluation or norm conversion. -/
theorem hasFDerivAt_scale {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (ε : ℝ) (x : Plane) :
    HasFDerivAt (scale ε ρ)
      ((ε ^ 2)⁻¹ • (fderiv ℝ ρ (ε⁻¹ • x)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ Plane)) x := by
  exact (((hρ.differentiable (by simp)) (ε⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul ε⁻¹)).const_mul (ε ^ 2)⁻¹

/-- The derivative is the SAME planar density dilation with divisor epsilon. -/
theorem directionalKernel_scale {ε : ℝ} (hε : 0 < ε) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (v : Plane) :
    directionalKernel (scale ε ρ) v =
      CanonicalSpatialRescaling.density ε⁻¹ ε (directionalKernel ρ v) := by
  funext x
  rw [directionalKernel, (hasFDerivAt_scale hρ ε x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, CanonicalSpatialRescaling.density,
    directionalKernel]
  field_simp

/-- Actual finite L1 membership accompanies the exact inverse-radius norm. -/
theorem norm_one_directionalKernel_scale {ε : ℝ} (hε : 0 < ε) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (v : Plane) :
    MemLp (directionalKernel (scale ε ρ) v) 1 volume ∧
      (eLpNorm (directionalKernel (scale ε ρ) v) 1 volume).toReal =
        ε⁻¹ * (eLpNorm (directionalKernel ρ v) 1 volume).toReal := by
  have hm : MemLp (directionalKernel ρ v) 1 volume :=
    (contDiff_directionalKernel hρ v).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_directionalKernel hc v)
  rw [directionalKernel_scale hε hρ v]
  simpa only [SpatialLpScaling.normFactor_one (inv_pos.mpr hε)] using
    SpatialLpScaling.finite_real_norm (inv_pos.mpr hε) hε hm

theorem tsupport_scale_subset {ε : ℝ} (hε : 0 < ε) {ρ : Plane → ℝ}
    (hs : tsupport ρ ⊆ Metric.closedBall (0 : Plane) 1) :
    tsupport (scale ε ρ) ⊆ Metric.closedBall (0 : Plane) ε := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hp : ρ (ε⁻¹ • x) ≠ 0 := fun he => hx (by simp only [scale, he, mul_zero])
  have hb := hs (subset_tsupport ρ (Function.mem_support.mpr hp))
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le] at hb
  have hd : ‖x‖ / ε ≤ 1 := by simpa only [div_eq_mul_inv, mul_comm] using hb
  simpa only [Metric.mem_closedBall, dist_zero_right, one_mul] using (div_le_iff₀ hε).mp hd

theorem derivativeL1Bound_scale {ε : ℝ} (hε : 0 < ε) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    derivativeL1Bound (scale ε ρ) = ε⁻¹ * derivativeL1Bound ρ := by
  unfold derivativeL1Bound
  rw [(norm_one_directionalKernel_scale hε hρ hc 1).2,
    (norm_one_directionalKernel_scale hε hρ hc Complex.I).2, mul_add]

theorem incrementConstant_scale {ε : ℝ} (hε : 0 < ε) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (q M R : ℝ) :
    incrementConstant q M R (scale ε ρ) = ε⁻¹ * incrementConstant q M R ρ := by
  unfold incrementConstant
  rw [derivativeL1Bound_scale hε hρ hc, mul_assoc]

def mollifier (ε : ℝ) : Plane → ℝ := scale ε (MollifierApproximation.mollifier 0)

/-- An actual normalized nonnegative compact smooth mollifier at every
positive radius, with the physical two-dimensional normalization. -/
theorem mollifier_properties {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifier ε) ∧ HasCompactSupport (mollifier ε) ∧
      (∀ x, 0 ≤ mollifier ε x) ∧ Integrable (mollifier ε) volume ∧
      (∫ x, mollifier ε x) = 1 ∧ tsupport (mollifier ε) ⊆ Metric.closedBall (0 : Plane) ε := by
  have hi := integral_scale hε (MollifierApproximation.integrable_mollifier 0)
  refine ⟨contDiff_scale (MollifierApproximation.contDiff_mollifier 0) ε,
    hasCompactSupport_scale hε (MollifierApproximation.hasCompactSupport_mollifier 0),
    scale_nonneg (MollifierApproximation.mollifier_nonneg 0) ε, hi.1,
    hi.2.trans (MollifierApproximation.integral_mollifier 0), ?_⟩
  apply tsupport_scale_subset hε
  rw [MollifierApproximation.tsupport_mollifier]
  norm_num [MollifierApproximation.radius]

/-- Substitution of the exact radius scaling into the actual constructed
L3 increment bound; no smoothed time derivative is assumed. -/
theorem constructed_scaled_increment_bound {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) {R : ℝ}
    (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    {P : ℝ → Plane → ℝ} (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P)
    {q M : ℝ} (hq : 2 < q)
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    {ε : ℝ} (hε : 0 < ε) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    MemLp (fun x => CompactConvolutionLp.convolve (scale ε ρ) (BoundedEulerFlow.field w₀ R X t) x -
      CompactConvolutionLp.convolve (scale ε ρ) (BoundedEulerFlow.field w₀ R X s) x) 3 volume ∧
      (eLpNorm (fun x => CompactConvolutionLp.convolve (scale ε ρ) (BoundedEulerFlow.field w₀ R X t) x -
        CompactConvolutionLp.convolve (scale ε ρ) (BoundedEulerFlow.field w₀ R X s) x) 3 volume).toReal ≤
        (|t - s| / ε) * incrementConstant q M R ρ := by
  have h := constructed_increment_bound_all h1 hTop hsupport hX hP hq hM
    (contDiff_scale hρ ε) (hasCompactSupport_scale hε hc) hs ht
  rw [incrementConstant_scale hε hρ hc] at h
  exact ⟨h.1, h.2.trans_eq (by rw [div_eq_mul_inv, mul_assoc])⟩

end EulerLean.Euler.ScaledSpatialMollifier

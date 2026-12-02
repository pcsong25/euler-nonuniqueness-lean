import EulerLean.Euler.SmoothL1LqApproximation
import EulerLean.Euler.RieszLpBounds
import EulerLean.Euler.ConvectionIntegration

/-!
# The actual canonical velocity has the constructed weak Jacobian

A genuine single smooth compact approximation converges in L1 and Lq,
q>2, hence in L2. The original canonical velocities converge uniformly by
the actual convolution estimate. The actual bounded L2 gradient operator
converges in L2. Compact-test integration by parts then passes to the limit.
No global L2 velocity, zero mean, compact datum or supplied weak derivative
is assumed. The physical kernel and its origin contribution are unchanged.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalWeakGradient
open Set Filter MeasureTheory RieszGradientL2 ContinuousLinearMap
open scoped ENNReal Topology

/-- The actual compact-test definition of a weak spatial Jacobian. -/
def IsWeakJacobian (u : Plane → Plane) (J : Plane → Plane →L[ℝ] Plane) : Prop :=
  ∀ (ψ : Plane → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → ∀ v : Plane,
    Integrable (fun x => ψ x • J x v) volume ∧
      Integrable (fun x => fderiv ℝ ψ x v • u x) volume ∧
      (∫ x : Plane, ψ x • J x v) = -(∫ x : Plane, fderiv ℝ ψ x v • u x)

def testPair (ψ : Plane → ℝ) (hψ : MemLp ψ 2 volume) (v : Plane) : OperatorL2 →L[ℝ] Plane :=
  ((lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).lpPairing volume 2 2 (hψ.toLp ψ)).comp
    ((ContinuousLinearMap.apply ℝ Plane v).compLpL 2 volume)

theorem integrable_testPair (ψ : Plane → ℝ) (hψ : MemLp ψ 2 volume) (v : Plane) (J : OperatorL2) :
    Integrable (fun x : Plane => ψ x • J x v) volume := by
  have hJ : MemLp (fun x : Plane => J x v) 2 volume :=
    (ContinuousLinearMap.apply ℝ Plane v).comp_memLp J
  exact (TimeConvolutionFubini.integral_norm_smul_le hJ hψ).1

theorem testPair_eq_integral (ψ : Plane → ℝ) (hψ : MemLp ψ 2 volume) (v : Plane) (J : OperatorL2) :
    testPair ψ hψ v J = ∫ x : Plane, ψ x • J x v := by
  rw [testPair, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hψ.coeFn_toLp, (ContinuousLinearMap.apply ℝ Plane v).coeFn_compLpL J] with x hx hJ
  rw [hx, hJ]
  rfl

theorem smooth_ibp {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hcρ : HasCompactSupport ρ)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) (v : Plane)
    (hρ2 : MemLp ρ 2 volume) :
    (∫ x : Plane, ψ x • (applyFunction hρ2 : Plane → Plane →L[ℝ] Plane) x v) =
      -(∫ x : Plane, fderiv ℝ ψ x v • canonicalVelocity ρ x) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (canonicalVelocity ρ) := RegularizedKernel.contDiff_regularized hρ hcρ
  have hDu := (hu.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hDψ := (hψ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hi₁ : Integrable (fun x : Plane => fderiv ℝ ψ x v • canonicalVelocity ρ x) volume :=
    (hDψ.smul hu.continuous).integrable_of_hasCompactSupport (hcψ.fderiv_apply ℝ v).smul_right
  have hi₂ : Integrable (fun x : Plane => ψ x • fderiv ℝ (canonicalVelocity ρ) x v) volume :=
    (hψ.continuous.smul hDu).integrable_of_hasCompactSupport hcψ.smul_right
  have hi₀ : Integrable (fun x : Plane => ψ x • canonicalVelocity ρ x) volume :=
    (hψ.continuous.smul hu.continuous).integrable_of_hasCompactSupport hcψ.smul_right
  calc
    _ = ∫ x : Plane, ψ x • fderiv ℝ (canonicalVelocity ρ) x v := by
      apply integral_congr_ae
      filter_upwards [applyFunction_smooth_ae hρ hcρ] with x hx
      rw [hx]
    _ = _ := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hi₁ hi₂ hi₀
      (fun x _ => (hψ.differentiable (by simp)) x) (fun x _ => (hu.differentiable (by simp)) x)

theorem integrable_canonical_test {q : ℝ} (hq : 2 < q) {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hqq : MemLp ω (ENNReal.ofReal q) volume)
    {k : Plane → ℝ} (hk : MemLp k 1 volume) :
    Integrable (fun x : Plane => k x • canonicalVelocity ω x) volume :=
  (TimeConvolutionFubini.integral_norm_smul_le (memLp_top_canonicalVelocity hq h1 hqq) hk).1

theorem canonical_test_tendsto {q : ℝ} (hq : 2 < q) {ω : Plane → ℝ} {g : ℕ → Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hqq : MemLp ω (ENNReal.ofReal q) volume)
    (hg1 : ∀ n, MemLp (g n) 1 volume) (hgq : ∀ n, MemLp (g n) (ENNReal.ofReal q) volume)
    (hlim1 : Tendsto (fun n => (eLpNorm (g n - ω) 1 volume).toReal) atTop (𝓝 0))
    (hlimq : Tendsto (fun n => (eLpNorm (g n - ω) (ENNReal.ofReal q) volume).toReal) atTop (𝓝 0))
    {k : Plane → ℝ} (hk : MemLp k 1 volume) :
    Tendsto (fun n => ∫ x : Plane, k x • canonicalVelocity (g n) x) atTop
      (𝓝 (∫ x : Plane, k x • canonicalVelocity ω x)) := by
  let E : ℕ → ℝ := fun n => canonicalVelocityBoundConstant q *
    ((eLpNorm (g n - ω) 1 volume).toReal + (eLpNorm (g n - ω) (ENNReal.ofReal q) volume).toReal)
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [E, add_zero, mul_zero] using (hlim1.add hlimq).const_mul (canonicalVelocityBoundConstant q)
  have hpoint (n : ℕ) (x : Plane) : ‖canonicalVelocity (g n) x - canonicalVelocity ω x‖ ≤ E n :=
    norm_canonicalVelocity_sub_le hq (hg1 n) (hgq n) h1 hqq x
  have hi (n : ℕ) := integrable_canonical_test hq (hg1 n) (hgq n) hk
  have hi0 := integrable_canonical_test hq h1 hqq hk
  have hdiff (n : ℕ) : Integrable (fun x : Plane =>
      k x • (canonicalVelocity (g n) x - canonicalVelocity ω x)) volume := by
    apply ((hi n).sub hi0).congr
    filter_upwards [] with x
    exact (smul_sub (k x) (canonicalVelocity (g n) x) (canonicalVelocity ω x)).symm
  have hb (n : ℕ) :
      dist (∫ x : Plane, k x • canonicalVelocity (g n) x) (∫ x : Plane, k x • canonicalVelocity ω x) ≤
        (∫ x : Plane, ‖k x‖) * E n := by
    rw [dist_eq_norm, ← integral_sub (hi n) hi0]
    simp_rw [← smul_sub]
    calc
      _ ≤ ∫ x : Plane, ‖k x • (canonicalVelocity (g n) x - canonicalVelocity ω x)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x : Plane, ‖k x‖ * E n :=
        integral_mono_ae (hdiff n).norm ((memLp_one_iff_integrable.mp hk).norm.mul_const _)
          (Eventually.of_forall fun x => by
            change ‖k x • (canonicalVelocity (g n) x - canonicalVelocity ω x)‖ ≤ ‖k x‖ * E n
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (hpoint n x) (norm_nonneg _))
      _ = _ := integral_mul_const _ _
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) hb (by
    simpa only [mul_zero] using hE.const_mul (∫ x : Plane, ‖k x‖))

theorem canonical_weak_jacobian {q : ℝ} (hq : 2 < q) {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hqq : MemLp ω (ENNReal.ofReal q) volume) :
    IsWeakJacobian (canonicalVelocity ω)
      (applyFunction (SmoothL1LqApproximation.memLp_two hq h1 hqq) : Plane → Plane →L[ℝ] Plane) := by
  obtain ⟨g, hg1, hgq, hg2, hgs, hgc, hlim1, hlimq, hlim2⟩ :=
    SmoothL1LqApproximation.exists_smooth_sequence hq h1 hqq
  have hT := (operator.continuous.tendsto ((SmoothL1LqApproximation.memLp_two hq h1 hqq).toLp ω)).comp hlim2
  have hErr1 : Tendsto (fun n => (eLpNorm (g n - ω) 1 volume).toReal) atTop (𝓝 0) := by
    simpa only [eLpNorm_sub_comm] using hlim1
  have hErrq : Tendsto (fun n => (eLpNorm (g n - ω) (ENNReal.ofReal q) volume).toReal) atTop (𝓝 0) := by
    simpa only [eLpNorm_sub_comm] using hlimq
  intro ψ hψ hcψ v
  have hψ2 : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hcψ
  have hDψ : Continuous (fun x : Plane => fderiv ℝ ψ x v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hk : MemLp (fun x : Plane => fderiv ℝ ψ x v) 1 volume :=
    hDψ.memLp_of_hasCompactSupport (hcψ.fderiv_apply ℝ v)
  refine ⟨integrable_testPair ψ hψ2 v _, integrable_canonical_test hq h1 hqq hk, ?_⟩
  have hLeft := ((testPair ψ hψ2 v).continuous.tendsto
    (applyFunction (SmoothL1LqApproximation.memLp_two hq h1 hqq))).comp hT
  have hLeft' : Tendsto (fun n => ∫ x : Plane, ψ x •
      (applyFunction (hg2 n) : Plane → Plane →L[ℝ] Plane) x v) atTop
      (𝓝 (∫ x : Plane, ψ x •
        (applyFunction (SmoothL1LqApproximation.memLp_two hq h1 hqq) : Plane → Plane →L[ℝ] Plane) x v)) := by
    simpa only [Function.comp_def, testPair_eq_integral, applyFunction] using hLeft
  have hRight := canonical_test_tendsto hq h1 hqq hg1 hgq hErr1 hErrq hk
  have heq : (fun n => ∫ x : Plane, ψ x • (applyFunction (hg2 n) : Plane → Plane →L[ℝ] Plane) x v) =
      (fun n => -(∫ x : Plane, fderiv ℝ ψ x v • canonicalVelocity (g n) x)) :=
    funext fun n => smooth_ibp (hgs n) (hgc n) hψ hcψ v (hg2 n)
  rw [heq] at hLeft'
  exact tendsto_nhds_unique hLeft' hRight.neg

theorem canonical_weak_jacobian_linear_bound {q : ℝ} (hq : 3 ≤ q) {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hqq : MemLp ω (ENNReal.ofReal q) volume) :
    let h2 := SmoothL1LqApproximation.memLp_two (by linarith : 2 < q) h1 hqq
    IsWeakJacobian (canonicalVelocity ω) (applyFunction h2 : Plane → Plane →L[ℝ] Plane) ∧
      MemLp (applyFunction h2 : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal q) volume ∧
      (eLpNorm (applyFunction h2 : Plane → Plane →L[ℝ] Plane) (ENNReal.ofReal q) volume).toReal ≤
        RieszLpBounds.largeQConstant * q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal := by
  exact ⟨canonical_weak_jacobian (by linarith) h1 hqq,
    RieszLpBounds.operator_linear_bound hq _ hqq⟩

end EulerLean.Euler.CanonicalWeakGradient

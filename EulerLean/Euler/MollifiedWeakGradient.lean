import EulerLean.Euler.CanonicalWeakGradient
import EulerLean.Euler.ConvolutionDirectionalDerivative
import EulerLean.Euler.TensorMomentumTests
import EulerLean.Euler.ScaledSpatialMollifier

/-!
# Spatial convolution of the actual weak Jacobian

Source: the Sobolev spatial approximation step preceding (6.7), PDF p.65.
Reflected compact smooth scalar tests put the genuine weak-Jacobian identity
on the actual convolution kernel. Operator-valued kernel integrability is
proved before evaluation commutes with the Bochner integral. Thus the actual
Frechet derivative of rho*u is rho*J, with no assigned derivative premise.

Young's inequality then bounds this genuine smooth derivative in Lq. For
the original canonical velocity every weak-Jacobian/Lq input is discharged
by the already proved physical Riesz-gradient theorem. The normalized
positive radius-epsilon mollifier has a derivative bound independent of
epsilon and of any vorticity infinity norm. This does not yet assert the
translation estimate or spatial epsilon approximation error.
-/

noncomputable section
namespace EulerLean.Euler.MollifiedWeakGradient

open Set Filter MeasureTheory CompactConvolutionLp CanonicalWeakGradient
open scoped ENNReal Topology Convolution

theorem integrable_reflected_jacobian {J : Plane → Plane →L[ℝ] Plane} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hJ : MemLp J p volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun y => ρ (x - y) • J y) volume := by
  have hi := ((volume : Measure Plane).measurePreserving_sub_left x).integrable_comp_of_integrable
    (integrable_integrand hp hJ hρ hc x)
  simpa only [Function.comp_def, sub_sub_cancel] using hi

/-- The minus sign in the derivative of the reflected test cancels the
weak integration-by-parts sign. Both tested integrals are genuine. -/
theorem reflected_weak_identity {u : Plane → Plane} {J : Plane → Plane →L[ℝ] Plane}
    (hweak : IsWeakJacobian u J) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x v : Plane) :
    Integrable (fun y => ρ (x - y) • J y v) volume ∧
      Integrable (fun y => fderiv ℝ ρ (x - y) v • u y) volume ∧
      (∫ y, ρ (x - y) • J y v) = ∫ y, fderiv ℝ ρ (x - y) v • u y := by
  have ht := hweak (TensorMomentumTests.reflectedKernel ρ x)
    (TensorMomentumTests.contDiff_reflectedKernel hρ x)
    (TensorMomentumTests.hasCompactSupport_reflectedKernel hc x) v
  have hD (y : Plane) : fderiv ℝ (TensorMomentumTests.reflectedKernel ρ x) y v =
      -(fderiv ℝ ρ (x - y) v) := by
    rw [TensorMomentumTests.fderiv_reflectedKernel hρ]
    rfl
  refine ⟨ht.1, ?_, ?_⟩
  · have hi := ht.2.1.neg
    apply hi.congr
    filter_upwards with y
    simp only [Pi.neg_apply, hD, neg_smul, neg_neg]
  · simpa only [TensorMomentumTests.reflectedKernel, hD, neg_smul, integral_neg, neg_neg] using ht.2.2

theorem fderiv_convolve_eq {u : Plane → Plane} {J : Plane → Plane →L[ℝ] Plane}
    (hweak : IsWeakJacobian u J) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hu : MemLp u p volume)
    (hr : 1 ≤ r) (hJ : MemLp J r volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    fderiv ℝ (convolve ρ u) x = convolve ρ J x := by
  have hi := integrable_reflected_jacobian hr hJ hρ hc x
  have hconv : convolve ρ J x = ∫ y, ρ (x - y) • J y := by
    simp only [convolve, convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
  ext v
  rw [ConvolutionDirectionalDerivative.fderiv_convolve_apply hp hu hρ hc x v,
    hconv, ContinuousLinearMap.integral_apply hi]
  simp only [smul_apply]
  simpa only [convolve, convolution_eq_swap, ContinuousLinearMap.lsmul_apply,
    ConvolutionDirectionalDerivative.directionalKernel] using
    (reflected_weak_identity hweak hρ hc x v).2.2.symm

theorem hasFDerivAt_convolve {u : Plane → Plane} {J : Plane → Plane →L[ℝ] Plane}
    (hweak : IsWeakJacobian u J) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hu : MemLp u p volume)
    (hr : 1 ≤ r) (hJ : MemLp J r volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    HasFDerivAt (convolve ρ u) (convolve ρ J x) x := by
  have hd := ((contDiff_convolve hp hu hρ hc).differentiable (by simp) x).hasFDerivAt
  rwa [fderiv_convolve_eq hweak hp hu hr hJ hρ hc x] at hd

/-- Actual weak-Jacobian convolution and Young supply derivative membership
and its finite real norm, without a derivative-membership input. -/
theorem memLp_fderiv_convolve_and_bound {u : Plane → Plane} {J : Plane → Plane →L[ℝ] Plane}
    (hweak : IsWeakJacobian u J) {p : ℝ≥0∞} (hp : 1 ≤ p) (hu : MemLp u p volume)
    {q : ℝ} (hq : 1 ≤ q) (hJ : MemLp J (ENNReal.ofReal q) volume)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    MemLp (fderiv ℝ (convolve ρ u)) (ENNReal.ofReal q) volume ∧
      (eLpNorm (fderiv ℝ (convolve ρ u)) (ENNReal.ofReal q) volume).toReal ≤
        (eLpNorm ρ 1 volume).toReal * (eLpNorm J (ENNReal.ofReal q) volume).toReal := by
  have hq' : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have heq : fderiv ℝ (convolve ρ u) = convolve ρ J :=
    funext fun x => fderiv_convolve_eq hweak hp hu hq' hJ hρ hc x
  rw [heq]
  exact ⟨memLp_convolve hq hJ hρ hc, norm_convolve_le hq hJ hρ hc⟩

/-- Every Jacobian and norm premise is derived for the ORIGINAL canonical
velocity from true L1/Lq vorticity, q>=3. No vorticity L∞ or support input. -/
theorem canonical_gradient_bound {q : ℝ} (hq : 3 ≤ q) {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hqq : MemLp ω (ENNReal.ofReal q) volume)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    MemLp (fderiv ℝ (convolve ρ (canonicalVelocity ω))) (ENNReal.ofReal q) volume ∧
      (eLpNorm (fderiv ℝ (convolve ρ (canonicalVelocity ω))) (ENNReal.ofReal q) volume).toReal ≤
        (eLpNorm ρ 1 volume).toReal *
          (RieszLpBounds.largeQConstant * q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal) := by
  have hJ := canonical_weak_jacobian_linear_bound hq h1 hqq
  have hu := memLp_top_canonicalVelocity (by linarith : 2 < q) h1 hqq
  have hd := memLp_fderiv_convolve_and_bound hJ.1 le_top hu (by linarith : 1 ≤ q) hJ.2.1 hρ hc
  exact ⟨hd.1, hd.2.trans (mul_le_mul_of_nonneg_left hJ.2.2 ENNReal.toReal_nonneg)⟩

/-- The actual normalized radius-epsilon mollifier gives a Jacobian Lq
bound uniform in epsilon, using only the true vorticity norm. -/
theorem canonical_mollifier_gradient_bound {q : ℝ} (hq : 3 ≤ q) {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hqq : MemLp ω (ENNReal.ofReal q) volume)
    {ε : ℝ} (hε : 0 < ε) :
    MemLp (fderiv ℝ (convolve (ScaledSpatialMollifier.mollifier ε) (canonicalVelocity ω)))
        (ENNReal.ofReal q) volume ∧
      (eLpNorm (fderiv ℝ (convolve (ScaledSpatialMollifier.mollifier ε) (canonicalVelocity ω)))
        (ENNReal.ofReal q) volume).toReal ≤
          RieszLpBounds.largeQConstant * q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal := by
  have hρ := ScaledSpatialMollifier.mollifier_properties hε
  have hnorm : (eLpNorm (ScaledSpatialMollifier.mollifier ε) 1 volume).toReal = 1 := by
    rw [eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm hρ.2.2.2.1.aestronglyMeasurable]
    simpa only [Real.norm_of_nonneg (hρ.2.2.1 _)] using hρ.2.2.2.2.1
  have hd := canonical_gradient_bound hq h1 hqq hρ.1 hρ.2.1
  simpa only [hnorm, one_mul] using hd

end EulerLean.Euler.MollifiedWeakGradient

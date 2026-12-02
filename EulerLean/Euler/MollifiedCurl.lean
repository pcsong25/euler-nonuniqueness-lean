import EulerLean.Euler.VelocityMollification
import EulerLean.Euler.CanonicalCurl
import EulerLean.Euler.PlanarConvection
import EulerLean.Euler.BoundedEulerTransport

/-!
# The actual physical curl of the genuinely mollified velocity

The derivative convolution is integrable before applying the continuous
linear curl operator. The translated smooth compact test in the proved
origin-including canonical curl identity gives the exact factor 2π.
No spatial derivative or Calderon-Zygmund estimate of the original field
is assumed, and the singular origin is retained in the calculation.
-/

noncomputable section

namespace EulerLean.Euler.MollifiedCurl

open Set Filter MeasureTheory ContinuousLinearMap VelocityMollification PlanarConvection
open scoped Topology

theorem curl_derivative_integrand (ell : Plane →L[ℝ] ℝ) (z : Plane) :
    curlMap ((lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane ell z) =
      -ell (perp z) := by
  have hp : perp z = (-z.im) • (1 : Plane) + z.re • Complex.I := by
    apply Complex.ext <;> simp [perp, Complex.real_smul]
  rw [curlMap_apply, hp, map_add, map_smul, map_smul]
  simp only [precompL_apply, lsmul_apply, Complex.smul_im, Complex.smul_re, smul_eq_mul]
  ring

/-- Genuine integrability of the CLM-valued derivative convolution precedes
both its scalar curl integral and the integral identity. -/
theorem curl_derivative_eq_integral {ρ : Plane → ℝ} {v : ℝ → Plane → Plane} {a b t : ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b) (x : Plane) :
    Integrable (fun y : Plane => fderiv ℝ ρ y (perp (v t (x - y)))) volume ∧
      curlMap (derivative ρ v t x) = -(∫ y : Plane, fderiv ℝ ρ y (perp (v t (x - y)))) := by
  let f := fun y : Plane =>
    (lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane (fderiv ℝ ρ y) (v t (x - y))
  have hi : Integrable f volume := integrable_derivative_integrand hρ hc hv ht x
  have heq : (fun y : Plane => curlMap (f y)) =
      (fun y => -(fderiv ℝ ρ y (perp (v t (x - y))))) :=
    funext fun y => curl_derivative_integrand _ _
  have hscalar := curlMap.integrable_comp hi
  rw [heq] at hscalar
  refine ⟨hscalar.neg.congr (Eventually.of_forall fun y => neg_neg _), ?_⟩
  change curlMap (∫ y : Plane, f y) = _
  rw [← curlMap.integral_comp_comm hi, heq, integral_neg]

/-- Applying physical weak curl to a genuinely smooth translated compact
test gives the pointwise physical curl of the actual mollified field. -/
theorem curl_derivative_eq_vorticity_integral {ρ : Plane → ℝ} {v : ℝ → Plane → Plane}
    {ω : Plane → ℝ} {a b t : ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hcurl : ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Integrable (fun z : Plane => fderiv ℝ ψ z (perp (v t z))) volume ∧
      Integrable (fun z : Plane => ω z * ψ z) volume ∧
        (∫ z : Plane, fderiv ℝ ψ z (perp (v t z))) = 2 * Real.pi * ∫ z : Plane, ω z * ψ z)
    (x : Plane) :
    Integrable (fun z : Plane => ω z * ρ (x - z)) volume ∧
      curlMap (derivative ρ v t x) = 2 * Real.pi * ∫ z : Plane, ω z * ρ (x - z) := by
  let ψ : Plane → ℝ := fun z => ρ (x - z)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hρ.comp (contDiff_const.sub contDiff_id)
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hdψ (z : Plane) : fderiv ℝ ψ z = -(fderiv ℝ ρ (x - z)) := by
    have hd : HasFDerivAt ψ
        ((fderiv ℝ ρ (x - z)).comp (0 - ContinuousLinearMap.id ℝ Plane)) z :=
      (hρ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
    convert hd.fderiv using 1
    ext w
    simp
  have htest := hcurl ψ hψ hcψ
  refine ⟨htest.2.1, ?_⟩
  have hreflection : (∫ y : Plane, fderiv ℝ ρ y (perp (v t (x - y)))) =
      ∫ z : Plane, fderiv ℝ ρ (x - z) (perp (v t z)) := by
    simpa only [sub_sub_self] using
      (integral_sub_left_eq_self (fun y : Plane => fderiv ℝ ρ y (perp (v t (x - y)))) volume x).symm
  calc
    curlMap (derivative ρ v t x) = -(∫ y : Plane, fderiv ℝ ρ y (perp (v t (x - y)))) :=
      (curl_derivative_eq_integral hρ hc hv ht x).2
    _ = -(∫ z : Plane, fderiv ℝ ρ (x - z) (perp (v t z))) := congrArg Neg.neg hreflection
    _ = ∫ z : Plane, fderiv ℝ ψ z (perp (v t z)) := by
      simp_rw [hdψ, neg_apply]
      exact (integral_neg _).symm
    _ = _ := htest.2.2

theorem curl_fderiv_velocity_eq_vorticity_integral {ρ : Plane → ℝ}
    {ω : ℝ → Plane → ℝ} {v : ℝ → Plane → Plane}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hv : ContinuousOn (Function.uncurry v) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hcanonical : IsCanonicalVelocity ω v) (hω : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) 1 volume)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    Integrable (fun z : Plane => ω t z * ρ (x - z)) volume ∧
      curlMap (fderiv ℝ (velocity ρ v t) x) =
        2 * Real.pi * ∫ z : Plane, ω t z * ρ (x - z) := by
  rw [(hasFDerivAt_velocity hρ hc hv ht x).fderiv]
  exact curl_derivative_eq_vorticity_integral hρ hc hv ht
    (fun _ hψ hcψ => hcanonical.spatial_distributional_curl hω t ht hψ hcψ) x

/-- Every prerequisite is supplied by the actual bounded canonical
transport construction. The curl of the true smooth convolution is exactly
2π times the actual mollified vorticity, at every physical time and point. -/
theorem constructed_curl_fderiv_velocity {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    Integrable (fun z : Plane => BoundedEulerTransport.vorticity w₀ R X t z * ρ (x - z)) volume ∧
      curlMap (fderiv ℝ (velocity ρ (BoundedEulerFlow.field w₀ R X) t) x) =
        2 * Real.pi * ∫ z : Plane, BoundedEulerTransport.vorticity w₀ R X t z * ρ (x - z) := by
  exact curl_fderiv_velocity_eq_vorticity_integral hρ hc
    (RegularizedVelocityLimit.limitVelocity_properties h1 hTop hsupport hX).2.1
    (BoundedEulerTransport.isCanonicalVelocity h1 hTop hsupport hX)
    (BoundedEulerTransport.memLp_vorticity h1 hTop hsupport hX 1) ht x

end EulerLean.Euler.MollifiedCurl

import EulerLean.Euler.SmoothCanonicalGradientLp
import EulerLean.Euler.MollifiedCurl
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Physical div-curl identities for a genuine smooth canonical velocity

The only data are an actual real C-infinity compactly supported source rho.
The actual Frechet derivative of K*rho is supplied by the genuine
compact-support convolution theorem. Its operator-valued integrand is
integrable BEFORE curlMap is passed through its Bochner integral.
Testing the origin-including kernel curl theorem with rho(x - z) then
proves pointwise physical curl = 2*pi*rho, including the contribution of
its singularity. The trace is zero. No pointwise differentiation of K at
its origin and no principal-value or Riesz identification is used.

Actual smoothness gives symmetric second derivatives and row mixed-partial
compatibility. Each differentiated velocity column is the actual canonical
velocity of D rho[e]. Applying SmoothCanonicalGradientLp to this genuine
smooth compact source gives L2 membership of its true derivative. Bounded
linear evaluation and composition yield actual scalar rows and their
L2 derivatives. The original velocity itself need not belong to global L2.

This is a qualitative smooth dense-core prerequisite, not the general-q
Calderon-Zygmund theorem or its linear-in-q bound. It grants no physical
Fourier multiplier identity and does not discard the pi*J*delta_0 term
in the full distributional gradient of the physical kernel.
-/

noncomputable section
namespace EulerLean.Euler.SmoothCanonicalDivCurl
open Set Filter MeasureTheory ContinuousLinearMap RegularizedKernel PlanarConvection
open scoped ENNReal Topology

theorem curl_gradient_eq_integral {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun y : Plane => fderiv ℝ ρ y (perp (kernel (x - y)))) volume ∧
      curlMap (RegularizedKernel.gradient ρ x) =
        -(∫ y : Plane, fderiv ℝ ρ y (perp (kernel (x - y)))) := by
  let f := fun y : Plane =>
    (lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane (fderiv ℝ ρ y) (kernel (x - y))
  have hi : Integrable f volume := integrable_gradient_integrand hρ hc x
  have heq : (fun y : Plane => curlMap (f y)) =
      fun y => -(fderiv ℝ ρ y (perp (kernel (x - y)))) :=
    funext fun y => MollifiedCurl.curl_derivative_integrand _ _
  have hs := curlMap.integrable_comp hi
  rw [heq] at hs
  refine ⟨hs.neg.congr (Eventually.of_forall fun y => neg_neg _), ?_⟩
  change curlMap (∫ y : Plane, f y) = _
  rw [← curlMap.integral_comp_comm hi, heq, integral_neg]

theorem curl_gradient_eq_vorticity {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    curlMap (RegularizedKernel.gradient ρ x) = 2 * Real.pi * ρ x := by
  let ψ : Plane → ℝ := fun z => ρ (x - z)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hρ.comp (contDiff_const.sub contDiff_id)
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hdψ (z : Plane) : fderiv ℝ ψ z = -(fderiv ℝ ρ (x - z)) := by
    have hd : HasFDerivAt ψ
        ((fderiv ℝ ρ (x - z)).comp (0 - ContinuousLinearMap.id ℝ Plane)) z :=
      ((hρ.differentiable (by simp)) (x - z)).hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
    convert! hd.fderiv using 1
    ext v
    simp
  have ht := kernel_distributional_curl hψ hcψ
  have hreflection : (∫ y : Plane, fderiv ℝ ρ y (perp (kernel (x - y)))) =
      ∫ z : Plane, fderiv ℝ ρ (x - z) (perp (kernel z)) := by
    simpa only [sub_sub_self] using
      (integral_sub_left_eq_self (fun y : Plane => fderiv ℝ ρ y (perp (kernel (x - y)))) volume x).symm
  calc
    curlMap (RegularizedKernel.gradient ρ x) =
        -(∫ y : Plane, fderiv ℝ ρ y (perp (kernel (x - y)))) :=
      (curl_gradient_eq_integral hρ hc x).2
    _ = -(∫ z : Plane, fderiv ℝ ρ (x - z) (perp (kernel z))) := congrArg Neg.neg hreflection
    _ = ∫ z : Plane, fderiv ℝ ψ z (perp (kernel z)) := by
      simp_rw [hdψ, neg_apply]
      exact (integral_neg _).symm
    _ = 2 * Real.pi * ρ x := by simpa only [ψ, sub_zero] using ht.2

theorem curl_fderiv_canonicalVelocity {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    curlMap (fderiv ℝ (canonicalVelocity ρ) x) = 2 * Real.pi * ρ x := by
  have he : fderiv ℝ (canonicalVelocity ρ) x = RegularizedKernel.gradient ρ x :=
    (hasFDerivAt_regularized hρ hc x).fderiv
  rw [he]
  exact curl_gradient_eq_vorticity hρ hc x

theorem trace_fderiv_canonicalVelocity {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    LinearMap.trace ℝ Plane (fderiv ℝ (canonicalVelocity ρ) x).toLinearMap = 0 := by
  have he : fderiv ℝ (canonicalVelocity ρ) x = RegularizedKernel.gradient ρ x :=
    (hasFDerivAt_regularized hρ hc x).fderiv
  rw [he]
  exact trace_gradient_eq_zero hρ hc x

theorem mixed_partials {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x a b : Plane) :
    fderiv ℝ (fderiv ℝ (canonicalVelocity ρ)) x a b =
      fderiv ℝ (fderiv ℝ (canonicalVelocity ρ)) x b a :=
  ((contDiff_regularized hρ hc).contDiffAt (x := x)).isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top) a b

theorem row_mixed_partials {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (L : Plane →L[ℝ] ℝ) (x a b : Plane) :
    fderiv ℝ (fun y => L (fderiv ℝ (canonicalVelocity ρ) y a)) x b =
      fderiv ℝ (fun y => L (fderiv ℝ (canonicalVelocity ρ) y b)) x a := by
  have hDF : Differentiable ℝ (fderiv ℝ (canonicalVelocity ρ)) :=
    ((contDiff_regularized hρ hc).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiable (by norm_num)
  have hdA := (L.comp (ContinuousLinearMap.apply ℝ Plane a)).hasFDerivAt.comp x (hDF x).hasFDerivAt
  have hdB := (L.comp (ContinuousLinearMap.apply ℝ Plane b)).hasFDerivAt.comp x (hDF x).hasFDerivAt
  have hsym := congrArg L (mixed_partials hρ hc x b a)
  have heA : (L.comp (ContinuousLinearMap.apply ℝ Plane a)) ∘ fderiv ℝ (canonicalVelocity ρ) =
      fun y => L (fderiv ℝ (canonicalVelocity ρ) y a) := rfl
  have heB : (L.comp (ContinuousLinearMap.apply ℝ Plane b)) ∘ fderiv ℝ (canonicalVelocity ρ) =
      fun y => L (fderiv ℝ (canonicalVelocity ρ) y b) := rfl
  rw [heA] at hdA
  rw [heB] at hdB
  rw [hdA.fderiv, hdB.fderiv]
  exact hsym

theorem contDiff_directionalKernel {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (e : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (directionalKernel ρ e) :=
  (hρ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

theorem memLp_two_second_column {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (e : Plane) :
    MemLp (fderiv ℝ (fun x : Plane => fderiv ℝ (canonicalVelocity ρ) x e)) 2 volume := by
  have heq : (fun x : Plane => fderiv ℝ (canonicalVelocity ρ) x e) =
      canonicalVelocity (directionalKernel ρ e) := by
    funext x
    have he : fderiv ℝ (canonicalVelocity ρ) x = RegularizedKernel.gradient ρ x :=
      (hasFDerivAt_regularized hρ hc x).fderiv
    rw [he]
    exact gradient_apply_eq_canonicalVelocity hρ hc x e
  rw [heq]
  exact SmoothCanonicalGradientLp.memLp_two_fderiv_canonicalVelocity
    (contDiff_directionalKernel hρ e) (hasCompactSupport_directionalKernel hc e)

theorem memLp_two_gradient_row {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (L : Plane →L[ℝ] ℝ) (e : Plane) :
    MemLp (fun x : Plane => L (fderiv ℝ (canonicalVelocity ρ) x e)) 2 volume :=
  (L.comp (ContinuousLinearMap.apply ℝ Plane e)).comp_memLp'
    (SmoothCanonicalGradientLp.memLp_two_fderiv_canonicalVelocity hρ hc)

theorem memLp_two_fderiv_gradient_row {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (L : Plane →L[ℝ] ℝ) (e : Plane) :
    MemLp (fderiv ℝ (fun x : Plane => L (fderiv ℝ (canonicalVelocity ρ) x e))) 2 volume := by
  have hU : ContDiff ℝ (⊤ : ℕ∞) (canonicalVelocity ρ) := contDiff_regularized hρ hc
  have hd : Differentiable ℝ (fun x : Plane => fderiv ℝ (canonicalVelocity ρ) x e) :=
    ((hU.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  have heq : fderiv ℝ (fun x : Plane => L (fderiv ℝ (canonicalVelocity ρ) x e)) =
      fun x => L.comp (fderiv ℝ (fun y : Plane => fderiv ℝ (canonicalVelocity ρ) y e) x) :=
    funext fun x => (L.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv
  rw [heq]
  exact (ContinuousLinearMap.compL ℝ Plane Plane ℝ L).comp_memLp'
    (memLp_two_second_column hρ hc e)

end EulerLean.Euler.SmoothCanonicalDivCurl

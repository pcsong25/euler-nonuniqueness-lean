import EulerLean.Euler.PlanarDivCurl
import EulerLean.Euler.SmoothCanonicalDivCurl

/-!
# Actual planar curl of the quadratic momentum divergence

Source PDF p.64, the classical spatial identity used before the rough
smoothing passage in (6.4). The tensor divergence is the literal sum of
spatial derivatives of the two actual rows `u.re * u` and `u.im * u`.
Product calculus gives `div(u tensor u)=Du[u]+(div u)u`.

The derivative of `Du[u]` is computed using actual C2 calculus, and
Schwarz symmetry of the true second Frechet derivative identifies its
curl with `div((physical curl u)u)`. No assigned first/second jets,
convection identity or differential equation is an input. The main
whole-plane divergence-free consequence is thus
`curl div(u tensor u)=div((curl u)u)`.

For an actual smooth compact real density, the previously proved
origin-including canonical curl identity supplies `curl u=2*pi*rho`.
Only this derived canonical corollary introduces the factor 2*pi.
The classical coordinate version was located in the read-only pinned
private VorticityTransport module; the proof here uses the existing
physical-plane CLMs and primary product/Schwarz calculus and imports no
private code. No rough-limit, pressure, projection, time-velocity equation,
relative energy identity or uniqueness conclusion is asserted.
-/

noncomputable section
namespace EulerLean.Euler.PlanarVorticityConvection
open ContinuousLinearMap PlanarConvection PlanarDivCurl

def vorticity (u : Plane → Plane) (x : Plane) : ℝ := curlMap (fderiv ℝ u x)
def divergence (u : Plane → Plane) (x : Plane) : ℝ := divergenceMap (fderiv ℝ u x)
def convection (u : Plane → Plane) (x : Plane) : Plane := fderiv ℝ u x (u x)
def tensorDivergence (u : Plane → Plane) (x : Plane) : Plane :=
  fderiv ℝ (fun y => (u y).re • u y) x (1 : Plane) +
    fderiv ℝ (fun y => (u y).im • u y) x Complex.I

theorem scalar_apply_real_basis (D : Plane →L[ℝ] ℝ) (z : Plane) :
    D z = z.re * D 1 + z.im * D Complex.I := by
  have hz : z = z.re • (1 : Plane) + z.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  conv_lhs => rw [hz]
  simp only [map_add, map_smul, smul_eq_mul]

theorem curl_comp_self (D : Plane →L[ℝ] Plane) :
    curlMap (D.comp D) = divergenceMap D * curlMap D := by
  simp only [curlMap_apply, ContinuousLinearMap.comp_apply]
  rw [JacobianArea.apply_real_basis D (D 1), JacobianArea.apply_real_basis D (D Complex.I)]
  simp [divergenceMap, Complex.real_smul, Complex.add_re, Complex.add_im]
  ring

theorem divergence_smul {ζ : Plane → ℝ} {u : Plane → Plane} {x : Plane}
    (hζ : DifferentiableAt ℝ ζ x) (hu : DifferentiableAt ℝ u x) :
    divergence (ζ • u) x = fderiv ℝ ζ x (u x) + ζ x * divergence u x := by
  rw [divergence, fderiv_smul hζ hu, scalar_apply_real_basis (fderiv ℝ ζ x) (u x)]
  simp [divergence, divergenceMap, Complex.real_smul]
  ring

theorem tensorDivergence_eq {u : Plane → Plane} {x : Plane} (hu : DifferentiableAt ℝ u x) :
    tensorDivergence u x = convection u x + divergence u x • u x := by
  have hre : DifferentiableAt ℝ (fun y => (u y).re) x := Complex.reCLM.differentiableAt.comp x hu
  have him : DifferentiableAt ℝ (fun y => (u y).im) x := Complex.imCLM.differentiableAt.comp x hu
  have hdre : fderiv ℝ (fun y => (u y).re) x = Complex.reCLM.comp (fderiv ℝ u x) :=
    (Complex.reCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  have hdim : fderiv ℝ (fun y => (u y).im) x = Complex.imCLM.comp (fderiv ℝ u x) :=
    (Complex.imCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  unfold tensorDivergence
  rw [fderiv_fun_smul hre hu, fderiv_fun_smul him hu]
  rw [hdre, hdim]
  rw [convection, JacobianArea.apply_real_basis (fderiv ℝ u x) (u x)]
  apply Complex.ext <;> simp [divergence, divergenceMap, Complex.real_smul] <;> ring

theorem hasFDerivAt_vorticity {u : Plane → Plane} (hu : ContDiff ℝ 2 u) (x : Plane) :
    HasFDerivAt (vorticity u) (curlMap.comp (fderiv ℝ (fderiv ℝ u) x)) x := by
  have hDu : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact curlMap.hasFDerivAt.comp x (hDu x).hasFDerivAt

theorem hasFDerivAt_convection {u : Plane → Plane} (hu : ContDiff ℝ 2 u) (x : Plane) :
    HasFDerivAt (convection u)
      ((fderiv ℝ u x).comp (fderiv ℝ u x) + (fderiv ℝ (fderiv ℝ u) x).flip (u x)) x := by
  have hDu : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact (hDu x).hasFDerivAt.clm_apply ((hu.differentiable (by norm_num)) x).hasFDerivAt

theorem curl_convection_eq {u : Plane → Plane} (hu : ContDiff ℝ 2 u) (x : Plane) :
    curlMap (fderiv ℝ (convection u) x) =
      fderiv ℝ (vorticity u) x (u x) + divergence u x * vorticity u x := by
  have hsym := (hu.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)
  have he : (fderiv ℝ (fderiv ℝ u) x).flip (u x) = fderiv ℝ (fderiv ℝ u) x (u x) := by
    ext v
    exact hsym v (u x)
  rw [(hasFDerivAt_convection hu x).fderiv, map_add, curl_comp_self, he,
    (hasFDerivAt_vorticity hu x).fderiv]
  simp only [ContinuousLinearMap.comp_apply, divergence, vorticity]
  ring

theorem curl_convection_eq_divergence {u : Plane → Plane} (hu : ContDiff ℝ 2 u) (x : Plane) :
    curlMap (fderiv ℝ (convection u) x) = divergence ((vorticity u) • u) x := by
  rw [divergence_smul (hasFDerivAt_vorticity hu x).differentiableAt
    ((hu.differentiable (by norm_num)) x), curl_convection_eq hu]
  ring

theorem curl_tensorDivergence {u : Plane → Plane} (hu : ContDiff ℝ 2 u)
    (hdiv : ∀ x, divergence u x = 0) (x : Plane) :
    curlMap (fderiv ℝ (tensorDivergence u) x) = divergence ((vorticity u) • u) x := by
  have he : tensorDivergence u = convection u := by
    funext y
    rw [tensorDivergence_eq ((hu.differentiable (by norm_num)) y), hdiv y, zero_smul, add_zero]
  rw [he]
  exact curl_convection_eq_divergence hu x

theorem divergence_const_smul {u : Plane → Plane} {x : Plane}
    (hu : DifferentiableAt ℝ u x) (c : ℝ) :
    divergence (c • u) x = c * divergence u x := by
  rw [divergence, (hu.hasFDerivAt.const_smul c).fderiv, map_smul, smul_eq_mul]
  rfl

theorem curl_tensorDivergence_of_trace {u : Plane → Plane} (hu : ContDiff ℝ 2 u)
    (hdiv : ∀ x, LinearMap.trace ℝ Plane (fderiv ℝ u x).toLinearMap = 0) (x : Plane) :
    curlMap (fderiv ℝ (tensorDivergence u) x) = divergence ((vorticity u) • u) x := by
  apply curl_tensorDivergence hu _ x
  intro y
  simpa only [divergence, divergenceMap_apply] using hdiv y

theorem canonical_curl_tensorDivergence {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    curlMap (fderiv ℝ (tensorDivergence (canonicalVelocity ρ)) x) =
      (2 * Real.pi) * divergence (ρ • canonicalVelocity ρ) x := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (canonicalVelocity ρ) := RegularizedKernel.contDiff_regularized hρ hc
  have hζ : vorticity (canonicalVelocity ρ) = fun y => 2 * Real.pi * ρ y := by
    funext y
    exact SmoothCanonicalDivCurl.curl_fderiv_canonicalVelocity hρ hc y
  have he : (fun y => (2 * Real.pi * ρ y) • canonicalVelocity ρ y) =
      (2 * Real.pi) • (ρ • canonicalVelocity ρ) := by
    funext y
    change (2 * Real.pi * ρ y) • canonicalVelocity ρ y = (2 * Real.pi) • (ρ y • canonicalVelocity ρ y)
    exact mul_smul _ _ _
  have hu2 : ContDiff ℝ 2 (canonicalVelocity ρ) :=
    hu.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  rw [curl_tensorDivergence_of_trace hu2
    (SmoothCanonicalDivCurl.trace_fderiv_canonicalVelocity hρ hc) x, hζ]
  change divergence (fun y => (2 * Real.pi * ρ y) • canonicalVelocity ρ y) x = _
  rw [he, divergence_const_smul
    (((hρ.differentiable (by simp)) x).smul ((hu.differentiable (by simp)) x))]

end EulerLean.Euler.PlanarVorticityConvection

import EulerLean.Euler.PlanarDivCurl
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville

/-!
# Actual antiholomorphic exterior velocities and Cauchy estimates

Source PDF p.85. The genuine real spatial differential of a planar field
with zero divergence and physical curl satisfies the conjugate
Cauchy--Riemann equation. Thus the conjugate-output velocity is actually
holomorphic on its open domain, rather than being assigned an analytic
expansion. Primary Cauchy estimates applied to its actual complex
derivative give all orders from a bound on the real spatial Jacobian.

No coefficient expansion, forcing time derivative, contour regularity,
or Euler existence theorem is assumed or asserted by this leaf.
-/

noncomputable section
namespace EulerLean.Patch.ExteriorComplexAnalytic
open Set Metric Euler.PlanarDivCurl Euler.PlanarConvection

theorem conjugate_cauchy_riemann {D : Plane →L[ℝ] Plane}
    (hdiv : divergenceMap D = 0) (hcurl : curlMap D = 0) :
    star (D Complex.I) = Complex.I * star (D 1) := by
  change (D 1).re + (D Complex.I).im = 0 at hdiv
  change (D 1).im - (D Complex.I).re = 0 at hcurl
  apply Complex.ext <;>
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_neg] <;> linarith

theorem hasDerivAt_conjugate {V : Plane → Plane} {D : Plane →L[ℝ] Plane} {x : Plane}
    (hV : HasFDerivAt V D x) (hdiv : divergenceMap D = 0) (hcurl : curlMap D = 0) :
    HasDerivAt (fun z => star (V z)) (star (D 1)) x := by
  have hd : HasFDerivAt (fun z => star (V z))
      (Complex.conjCLE.toContinuousLinearMap.comp D) x := by
    convert! Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hV using 1
  have hcr : fderiv ℝ (fun z => star (V z)) x Complex.I =
      Complex.I • fderiv ℝ (fun z => star (V z)) x 1 := by
    rw [hd.fderiv]
    exact conjugate_cauchy_riemann hdiv hcurl
  have hh := complexOfReal_hasDerivAt hd.differentiableAt hcr
  change HasDerivAt (fun z => star (V z)) ((fderiv ℝ (fun z => star (V z)) x) 1) x at hh
  rw [hd.fderiv] at hh
  exact hh

theorem differentiableOn_conjugate {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x ∈ S, divergenceMap (fderiv ℝ V x) = 0)
    (hcurl : ∀ x ∈ S, curlMap (fderiv ℝ V x) = 0) :
    DifferentiableOn ℂ (fun z => star (V z)) S := by
  intro x hx
  exact (hasDerivAt_conjugate ((hV x hx).differentiableAt (hS.mem_nhds hx)).hasFDerivAt
    (hdiv x hx) (hcurl x hx)).differentiableAt.differentiableWithinAt

theorem analyticOnNhd_conjugate {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x ∈ S, divergenceMap (fderiv ℝ V x) = 0)
    (hcurl : ∀ x ∈ S, curlMap (fderiv ℝ V x) = 0) :
    AnalyticOnNhd ℂ (fun z => star (V z)) S :=
  (differentiableOn_conjugate hS hV hdiv hcurl).analyticOnNhd hS

theorem norm_iteratedDeriv_deriv_le {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x ∈ S, divergenceMap (fderiv ℝ V x) = 0)
    (hcurl : ∀ x ∈ S, curlMap (fderiv ℝ V x) = 0)
    {b : Plane} {R A : ℝ} (hR : 0 < R) (hball : closedBall b R ⊆ S)
    (hA : ∀ x ∈ sphere b R, ‖fderiv ℝ V x‖ ≤ A) (n : ℕ) :
    ‖iteratedDeriv n (deriv (fun z => star (V z))) b‖ ≤ n.factorial * A / R ^ n := by
  have hd := differentiableOn_conjugate hS hV hdiv hcurl
  have hdc := ((hd.deriv hS).mono (closure_ball_subset_closedBall.trans hball)).diffContOnCl
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hdc
  intro x hx
  have hxS := hball (sphere_subset_closedBall hx)
  have hv := ((hV x hxS).differentiableAt (hS.mem_nhds hxS)).hasFDerivAt
  rw [(hasDerivAt_conjugate hv (hdiv x hxS) (hcurl x hxS)).deriv, norm_star]
  exact ((fderiv ℝ V x).le_opNorm (1 : Plane)).trans (by simpa using hA x hx)

end EulerLean.Patch.ExteriorComplexAnalytic

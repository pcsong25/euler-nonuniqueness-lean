import EulerLean.Euler.PlanarConvection
import EulerLean.Euler.JacobianArea
import EulerLean.Euler.HarmonicLpLiouville
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Actual classical planar div–curl rigidity

Genuine C2 regularity permits differentiation of the actual divergence and
physical curl CLMs. Symmetry of the actual second Fréchet derivative then
forces the vector Laplacian to vanish. The bounded classical field vanishes
when it has a genuine finite-Lp-sum representation, by componentwise Liouville.
No global L2 membership of the field or weak-to-classical regularity is assumed.
This does not construct or identify a momentum residual or pressure.
-/

noncomputable section

namespace EulerLean.Euler.PlanarDivCurl

open Set Filter MeasureTheory PlanarConvection
open scoped ENNReal

def divergenceMap : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.apply ℝ Plane (1 : Plane)) +
    Complex.imCLM.comp (ContinuousLinearMap.apply ℝ Plane Complex.I)

@[simp] theorem divergenceMap_apply (T : Plane →L[ℝ] Plane) :
    divergenceMap T = LinearMap.trace ℝ Plane T.toLinearMap := by
  rw [JacobianArea.trace_coordinates]
  rfl

/-- Differentiating a genuine zero first-derivative pairing is legitimate
because C2 supplies the actual derivative of the first derivative. -/
theorem pairing_second_derivative_eq_zero {F : Plane → Plane} (hF : ContDiff ℝ 2 F)
    (L : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (hz : ∀ x, L (fderiv ℝ F x) = 0) (x v : Plane) :
    L (fderiv ℝ (fderiv ℝ F) x v) = 0 := by
  have hDF : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hd := L.hasFDerivAt.comp x (hDF x).hasFDerivAt
  have hd₀ : HasFDerivAt (L ∘ fderiv ℝ F) (0 : Plane →L[ℝ] ℝ) x := by
    have heq : L ∘ fderiv ℝ F = fun _ : Plane => (0 : ℝ) := funext hz
    rw [heq]
    exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x
  simpa only [ContinuousLinearMap.comp_apply, zero_apply] using
    congrArg (fun A : Plane →L[ℝ] ℝ => A v) (hd.unique hd₀)

/-- Zero divergence and physical curl imply the actual vector Laplacian
vanishes, using the true mixed-derivative symmetry in the real basis 1,i. -/
theorem laplacian_eq_zero {F : Plane → Plane} (hF : ContDiff ℝ 2 F)
    (hdiv : ∀ x, LinearMap.trace ℝ Plane (fderiv ℝ F x).toLinearMap = 0)
    (hcurl : ∀ x, curlMap (fderiv ℝ F x) = 0) (x : Plane) :
    Laplacian.laplacian F x = 0 := by
  have hz : ∀ y, divergenceMap (fderiv ℝ F y) = 0 := by simpa using hdiv
  have hd₁ := pairing_second_derivative_eq_zero hF divergenceMap hz x 1
  have hdI := pairing_second_derivative_eq_zero hF divergenceMap hz x Complex.I
  have hc₁ := pairing_second_derivative_eq_zero hF curlMap hcurl x 1
  have hcI := pairing_second_derivative_eq_zero hF curlMap hcurl x Complex.I
  simp only [divergenceMap_apply, JacobianArea.trace_coordinates] at hd₁ hdI
  simp only [curlMap_apply] at hc₁ hcI
  have hsym := (hF.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num) (1 : Plane) Complex.I
  have hre := congrArg Complex.re hsym
  have him := congrArg Complex.im hsym
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im] <;> linarith

theorem component_laplacians_eq_zero {F : Plane → Plane} (hF : ContDiff ℝ 2 F)
    (hdiv : ∀ x, LinearMap.trace ℝ Plane (fderiv ℝ F x).toLinearMap = 0)
    (hcurl : ∀ x, curlMap (fderiv ℝ F x) = 0) (x : Plane) :
    Laplacian.laplacian (fun y => (F y).re) x = 0 ∧
      Laplacian.laplacian (fun y => (F y).im) x = 0 := by
  constructor
  · simpa [Function.comp_def, laplacian_eq_zero hF hdiv hcurl x] using
      (hF.contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.reCLM)
  · simpa [Function.comp_def, laplacian_eq_zero hF hdiv hcurl x] using
      (hF.contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.imCLM)

/-- Bounded classical div–curl rigidity for an actual sum of finite-Lp
fields, including L2+L6. The sum itself need not be globally L2. -/
theorem eq_zero_of_bounded_lp_sum {F f g : Plane → Plane} {p q : ℝ≥0∞}
    (hF : ContDiff ℝ 2 F)
    (hdiv : ∀ x, LinearMap.trace ℝ Plane (fderiv ℝ F x).toLinearMap = 0)
    (hcurl : ∀ x, curlMap (fderiv ℝ F x) = 0)
    (hb : Bornology.IsBounded (range F))
    (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (hq0 : q ≠ 0) (hqt : q ≠ ⊤)
    (hf : MemLp f p volume) (hg : MemLp g q volume)
    (heq : F =ᵐ[volume] fun x => f x + g x) : F = 0 := by
  have hre : (fun x => (F x).re) = 0 := by
    apply HarmonicLpLiouville.eq_zero_of_contDiff_laplacian_eq_zero_lp_sum
      (Complex.reCLM.contDiff.comp hF)
      (fun x => (component_laplacians_eq_zero hF hdiv hcurl x).1)
      (by simpa only [range_comp] using hb.image Complex.reCLM)
      hp0 hpt hq0 hqt hf.re hg.re
    exact heq.mono fun x hx => by
      change (F x).re = (f x).re + (g x).re
      simpa only [Complex.add_re] using congrArg Complex.re hx
  have him : (fun x => (F x).im) = 0 := by
    apply HarmonicLpLiouville.eq_zero_of_contDiff_laplacian_eq_zero_lp_sum
      (Complex.imCLM.contDiff.comp hF)
      (fun x => (component_laplacians_eq_zero hF hdiv hcurl x).2)
      (by simpa only [range_comp] using hb.image Complex.imCLM)
      hp0 hpt hq0 hqt hf.im hg.im
    exact heq.mono fun x hx => by
      change (F x).im = (f x).im + (g x).im
      simpa only [Complex.add_im] using congrArg Complex.im hx
  funext x
  apply Complex.ext
  · exact congrFun hre x
  · exact congrFun him x

end EulerLean.Euler.PlanarDivCurl

import EulerLean.Euler.JacobianArea
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# An actual local stream function of a divergence-free planar field

The stream is the radial Bochner integral from the center. Mathlib's proved
Poincaré lemma for actual segment integrals gives its derivative after the
closed-one-form condition is derived from the genuine planar trace-zero
identity. Integrability on each segment and containment in the open ball
are proved. No stream-existence or gradient identity is assumed.

Primary source: `Convex.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric`
in mathlib's `MeasureTheory/Integral/CurveIntegral/Poincare.lean`. No private
library code is imported or copied. This is the local exterior-stream
ingredient used by source Section7.1, PDFp78.
-/

noncomputable section

namespace EulerLean.Euler.LocalStreamFunction

open Set Filter MeasureTheory
open scoped Topology

/-- The isometric identification of a velocity with its stream one-form. -/
def formMap : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  (innerSL ℝ).comp (-(ContinuousLinearMap.mul ℝ Plane Complex.I))

@[simp] theorem formMap_apply (z h : Plane) : formMap z h = inner ℝ (-perp z) h := rfl

theorem norm_formMap_apply (z : Plane) : ‖formMap z‖ = ‖z‖ := by
  change ‖innerSL ℝ (-perp z)‖ = ‖z‖
  rw [innerSL_apply_norm]
  simp [perp]

theorem norm_formMap_comp (A : Plane →L[ℝ] Plane) : ‖formMap.comp A‖ = ‖A‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound (formMap.comp A) (norm_nonneg A)
    intro h
    rw [ContinuousLinearMap.comp_apply, norm_formMap_apply]
    exact A.le_opNorm h
  · apply ContinuousLinearMap.opNorm_le_bound A (norm_nonneg (formMap.comp A))
    intro h
    calc
      ‖A h‖ = ‖formMap (A h)‖ := (norm_formMap_apply _).symm
      _ ≤ ‖formMap.comp A‖ * ‖h‖ := (formMap.comp A).le_opNorm h

/-- In two real dimensions, trace zero of DV is precisely closedness of
the stream one-form. The calculation uses the true Euclidean basis 1,i. -/
theorem formMap_comp_symmetric (A : Plane →L[ℝ] Plane)
    (hA : LinearMap.trace ℝ Plane A.toLinearMap = 0) (u v : Plane) :
    (formMap.comp A) u v = (formMap.comp A) v u := by
  have htrace : (A 1).re + (A Complex.I).im = 0 := by
    simpa only [JacobianArea.trace_coordinates] using hA
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, formMap_apply, formMap_apply,
    JacobianArea.apply_real_basis A u, JacobianArea.apply_real_basis A v]
  have heq : (A Complex.I).im = -(A 1).re := by linarith
  simp [perp, Complex.inner, Complex.real_smul, heq]
  ring

def oneForm (V : Plane → Plane) (x : Plane) : Plane →L[ℝ] ℝ := formMap (V x)

/-- The actual center-based radial integral, also defined at its center. -/
def stream (V : Plane → Plane) (b x : Plane) : ℝ :=
  ∫ t in (0 : ℝ)..1, inner ℝ (-perp (V (b + t • (x - b)))) (x - b)

@[simp] theorem stream_center (V : Plane → Plane) (b : Plane) : stream V b b = 0 := by
  simp [stream]

/-- The radial integral is exactly mathlib's actual segment integral. -/
theorem stream_eq_curveIntegral (V : Plane → Plane) (b : Plane) :
    stream V b = fun x => curveIntegral (oneForm V) (Path.segment b x) := by
  funext x
  rw [curveIntegral_segment]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [oneForm, formMap_apply, AffineMap.lineMap_apply_module', add_comm]

theorem radial_segment_mem {b x : Plane} {r t : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.ball b r) (ht : t ∈ Icc (0 : ℝ) 1) :
    b + t • (x - b) ∈ Metric.ball b r := by
  simpa only [AffineMap.lineMap_apply_module', add_comm] using
    (convex_ball b r).lineMap_mem (Metric.mem_ball_self hr) hx ht

/-- Genuine parameter integrability precedes the primitive identity. -/
theorem intervalIntegrable_radial {V : Plane → Plane} {b x : Plane} {r : ℝ}
    (hr : 0 < r) (hV : ContinuousOn V (Metric.ball b r)) (hx : x ∈ Metric.ball b r) :
    IntervalIntegrable (fun t : ℝ => inner ℝ (-perp (V (b + t • (x - b)))) (x - b)) volume 0 1 := by
  have hpath : Continuous (fun t : ℝ => b + t • (x - b)) := by fun_prop
  have hc : ContinuousOn (fun t : ℝ => formMap (V (b + t • (x - b)))) (Icc (0 : ℝ) 1) :=
    formMap.continuous.comp_continuousOn
      (hV.comp hpath.continuousOn (fun t ht => radial_segment_mem hr hx ht))
  have hs : ContinuousOn (fun t : ℝ => formMap (V (b + t • (x - b))) (x - b)) (Icc (0 : ℝ) 1) :=
    hc.clm_apply continuousOn_const
  have hu : ContinuousOn (fun t : ℝ => formMap (V (b + t • (x - b))) (x - b)) (uIcc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hs
  exact hu.intervalIntegrable

/-- The actual radial stream has the actual stream one-form derivative
everywhere in the ball, including the center. -/
theorem hasFDerivAt_stream {V : Plane → Plane} {DV : Plane → Plane →L[ℝ] Plane}
    {b x : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ∀ z ∈ Metric.ball b r, HasFDerivAt V (DV z) z)
    (hdiv : ∀ z ∈ Metric.ball b r, LinearMap.trace ℝ Plane (DV z).toLinearMap = 0)
    (hx : x ∈ Metric.ball b r) :
    HasFDerivAt (stream V b) (formMap (V x)) x := by
  rw [stream_eq_curveIntegral]
  apply HasFDerivWithinAt.hasFDerivAt (s := Metric.ball b r) _ (Metric.isOpen_ball.mem_nhds hx)
  exact (convex_ball b r).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    (ω := oneForm V) (dω := fun z => formMap.comp (DV z))
    (fun z hz => (formMap.hasFDerivAt.comp z (hV z hz)).hasFDerivWithinAt)
    (fun z hz u _ v _ => formMap_comp_symmetric (DV z) (hdiv z hz) u v)
    (Metric.mem_ball_self hr) hx

theorem gradient_stream {V : Plane → Plane} {DV : Plane → Plane →L[ℝ] Plane}
    {b x : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ∀ z ∈ Metric.ball b r, HasFDerivAt V (DV z) z)
    (hdiv : ∀ z ∈ Metric.ball b r, LinearMap.trace ℝ Plane (DV z).toLinearMap = 0)
    (hx : x ∈ Metric.ball b r) : gradient (stream V b) x = -perp (V x) :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_stream hr hV hdiv hx)).gradient

theorem perp_gradient_stream {V : Plane → Plane} {DV : Plane → Plane →L[ℝ] Plane}
    {b x : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ∀ z ∈ Metric.ball b r, HasFDerivAt V (DV z) z)
    (hdiv : ∀ z ∈ Metric.ball b r, LinearMap.trace ℝ Plane (DV z).toLinearMap = 0)
    (hx : x ∈ Metric.ball b r) : perp (gradient (stream V b) x) = V x := by
  rw [gradient_stream hr hV hdiv hx, perp_neg, perp_perp, neg_neg]

/-- The derivative of the actual stream derivative is the rotated/Riesz
image of DV, proved from equality on an open neighborhood. -/
theorem hasFDerivAt_fderiv_stream {V : Plane → Plane} {DV : Plane → Plane →L[ℝ] Plane}
    {b x : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ∀ z ∈ Metric.ball b r, HasFDerivAt V (DV z) z)
    (hdiv : ∀ z ∈ Metric.ball b r, LinearMap.trace ℝ Plane (DV z).toLinearMap = 0)
    (hx : x ∈ Metric.ball b r) :
    HasFDerivAt (fderiv ℝ (stream V b)) (formMap.comp (DV x)) x := by
  have heq : fderiv ℝ (stream V b) =ᶠ[𝓝 x] oneForm V := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
    exact (hasFDerivAt_stream hr hV hdiv hz).fderiv
  exact (formMap.hasFDerivAt.comp x (hV x hx)).congr_of_eventuallyEq heq

/-- The actual Euclidean Hessian norm equals the velocity derivative norm;
there is no product-max-norm factor and the center is included. -/
theorem norm_hessian_stream {V : Plane → Plane} {DV : Plane → Plane →L[ℝ] Plane}
    {b x : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ∀ z ∈ Metric.ball b r, HasFDerivAt V (DV z) z)
    (hdiv : ∀ z ∈ Metric.ball b r, LinearMap.trace ℝ Plane (DV z).toLinearMap = 0)
    (hx : x ∈ Metric.ball b r) :
    ‖fderiv ℝ (fderiv ℝ (stream V b)) x‖ = ‖DV x‖ := by
  rw [(hasFDerivAt_fderiv_stream hr hV hdiv hx).fderiv, norm_formMap_comp]

theorem norm_iteratedFDeriv_two_stream {V : Plane → Plane} {DV : Plane → Plane →L[ℝ] Plane}
    {b x : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ∀ z ∈ Metric.ball b r, HasFDerivAt V (DV z) z)
    (hdiv : ∀ z ∈ Metric.ball b r, LinearMap.trace ℝ Plane (DV z).toLinearMap = 0)
    (hx : x ∈ Metric.ball b r) :
    ‖iteratedFDeriv ℝ 2 (stream V b) x‖ = ‖DV x‖ := by
  have heq : ‖fderiv ℝ (fderiv ℝ (stream V b)) x‖ = ‖iteratedFDeriv ℝ 2 (stream V b) x‖ := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  exact heq.symm.trans (norm_hessian_stream hr hV hdiv hx)

/-- A genuinely real C∞ divergence-free velocity has a genuinely real C∞
radial stream on the same open ball; no analytic regularity is imposed. -/
theorem contDiffOn_stream {V : Plane → Plane} {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball b r))
    (hdiv : ∀ z ∈ Metric.ball b r, LinearMap.trace ℝ Plane (fderiv ℝ V z).toLinearMap = 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (stream V b) (Metric.ball b r) := by
  have hd (z : Plane) (hz : z ∈ Metric.ball b r) : HasFDerivAt V (fderiv ℝ V z) z :=
    ((hV.differentiableOn (by simp)) z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz) |>.hasFDerivAt
  rw [contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨fun z hz => (hasFDerivAt_stream hr hd hdiv hz).differentiableAt.differentiableWithinAt, ?_⟩
  exact (formMap.contDiff.comp_contDiffOn hV).congr fun z hz => (hasFDerivAt_stream hr hd hdiv hz).fderiv

theorem contDiffAt_stream_center {V : Plane → Plane} {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball b r))
    (hdiv : ∀ z ∈ Metric.ball b r, LinearMap.trace ℝ Plane (fderiv ℝ V z).toLinearMap = 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (stream V b) b :=
  (contDiffOn_stream hr hV hdiv).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))

/-- The actual scalar Laplacian of the stream is the actual physical curl
of the velocity, in the same Euclidean 1,i coordinates. -/
theorem laplacian_stream {V : Plane → Plane} {DV : Plane → Plane →L[ℝ] Plane}
    {b x : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ∀ z ∈ Metric.ball b r, HasFDerivAt V (DV z) z)
    (hdiv : ∀ z ∈ Metric.ball b r, LinearMap.trace ℝ Plane (DV z).toLinearMap = 0)
    (hx : x ∈ Metric.ball b r) :
    Laplacian.laplacian (stream V b) x = (DV x 1).im - (DV x Complex.I).re := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply, (hasFDerivAt_fderiv_stream hr hV hdiv hx).fderiv,
    formMap, Complex.inner, sub_eq_add_neg]

theorem laplacian_stream_of_curl_zero {V : Plane → Plane} {DV : Plane → Plane →L[ℝ] Plane}
    {b x : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ∀ z ∈ Metric.ball b r, HasFDerivAt V (DV z) z)
    (hdiv : ∀ z ∈ Metric.ball b r, LinearMap.trace ℝ Plane (DV z).toLinearMap = 0)
    (hcurl : ∀ z ∈ Metric.ball b r, (DV z 1).im - (DV z Complex.I).re = 0)
    (hx : x ∈ Metric.ball b r) : Laplacian.laplacian (stream V b) x = 0 :=
  (laplacian_stream hr hV hdiv hx).trans (hcurl x hx)

/-- An explicit smooth stream with genuine radial integrability, the exact
real derivative, actual velocity reconstruction and the exact Hessian norm.
Every conclusion holds at the center as well as the other ball points. -/
theorem exists_smooth_stream {V : Plane → Plane} {b : Plane} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball b r))
    (hdiv : ∀ z ∈ Metric.ball b r, LinearMap.trace ℝ Plane (fderiv ℝ V z).toLinearMap = 0) :
    ∃ ψ : Plane → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) ψ (Metric.ball b r) ∧ ψ b = 0 ∧
      ∀ x ∈ Metric.ball b r,
        IntervalIntegrable (fun t : ℝ => inner ℝ (-perp (V (b + t • (x - b)))) (x - b)) volume 0 1 ∧
        ψ x = ∫ t in (0 : ℝ)..1, inner ℝ (-perp (V (b + t • (x - b)))) (x - b) ∧
        HasFDerivAt ψ (innerSL ℝ (-perp (V x))) x ∧
        perp (gradient ψ x) = V x ∧
        ‖iteratedFDeriv ℝ 2 ψ x‖ = ‖fderiv ℝ V x‖ := by
  have hd (z : Plane) (hz : z ∈ Metric.ball b r) : HasFDerivAt V (fderiv ℝ V z) z :=
    ((hV.differentiableOn (by simp)) z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz) |>.hasFDerivAt
  refine ⟨stream V b, contDiffOn_stream hr hV hdiv, stream_center V b, ?_⟩
  intro x hx
  exact ⟨intervalIntegrable_radial hr hV.continuousOn hx, rfl,
    hasFDerivAt_stream hr hd hdiv hx, perp_gradient_stream hr hd hdiv hx,
    norm_iteratedFDeriv_two_stream hr hd hdiv hx⟩

end EulerLean.Euler.LocalStreamFunction

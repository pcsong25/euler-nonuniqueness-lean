import EulerLean.Foundation.Plane
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The actual frozen rotating stream and adapted radius

Source: Section7.1, original PDFp78, (7.5). The rendered source confirms that
the factor1/ε multiplies the entire bracket, including −Ω|y|²/2.
The source kernel is y⊥/|y|². Derivatives below are actual real Fréchet
derivatives and the gradients are their Riesz representatives.
-/

noncomputable section

namespace EulerLean.Patch.AdaptedRadius

open Set Filter
open scoped Topology NNReal

/-- The source logarithmic point stream, with mathlib's totalized origin. -/
def G0 (y : Plane) : ℝ := Real.log ‖y‖

/-- Actual removal of the constant and linear parts of a regular stream. -/
def centeredStream (P : Plane → ℝ) (b h : Plane) : ℝ :=
  P (b + h) - P b - fderiv ℝ P b h

def rotatedStream (P : Plane → ℝ) (b : Plane) (θ : ℝ) (y : Plane) : ℝ :=
  centeredStream P b (rotation (Circle.exp θ) y)

/-- The exact bracket in (7.5), including the rotating-coordinate stream. -/
def correction (P : Plane → ℝ) (b : Plane) (θ ε Ω : ℝ) (y : Plane) : ℝ :=
  (rotatedStream P b θ y - Ω / 2 * ‖y‖ ^ 2) / ε

def logRadius (P : Plane → ℝ) (b : Plane) (θ ε Ω : ℝ) (y : Plane) : ℝ :=
  G0 y + correction P b θ ε Ω y

/-- The actual radius, extended continuously by0 at the center. -/
def radius (P : Plane → ℝ) (b : Plane) (θ ε Ω : ℝ) (y : Plane) : ℝ :=
  ‖y‖ * Real.exp (correction P b θ ε Ω y)

def frozenField (P : Plane → ℝ) (b : Plane) (θ ε Ω : ℝ) (y : Plane) : Plane :=
  ε • kernel y + (rotation (Circle.exp θ)).symm
    (perp (gradient P (b + rotation (Circle.exp θ) y) - gradient P b)) - Ω • perp y

theorem perp_add (x y : Plane) : perp (x + y) = perp x + perp y := by
  simp only [perp, mul_add]

theorem perp_sub (x y : Plane) : perp (x - y) = perp x - perp y := by
  simp only [perp, mul_sub]

theorem perp_smul (c : ℝ) (x : Plane) : perp (c • x) = c • perp x := by
  simp only [perp, Complex.real_smul]
  ring

theorem perp_rotation (q : Circle) (x : Plane) : perp (rotation q x) = rotation q (perp x) := by
  simp only [perp, rotation_apply]
  ring

theorem inner_self_perp (x : Plane) : inner ℝ x (perp x) = 0 := by
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, perp_re, perp_im]
  ring

theorem fderiv_perp_gradient (f : Plane → ℝ) (x : Plane) :
    fderiv ℝ f x (perp (gradient f x)) = 0 := by
  rw [← toDual_gradient]
  exact inner_self_perp _

theorem log_norm_sq (y : Plane) : G0 y = Real.log (‖y‖ ^ 2) / 2 := by
  rw [Real.log_pow]
  simp only [G0, Nat.cast_ofNat]
  ring

theorem hasFDerivAt_G0 {y : Plane} (hy : y ≠ 0) :
    HasFDerivAt G0 ((‖y‖ ^ 2)⁻¹ • innerSL ℝ y) y := by
  have hd := (((hasFDerivAt_id y).norm_sq).log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))).const_mul (1 / 2 : ℝ)
  convert! hd using 1
  · funext z
    rw [log_norm_sq]
    simp only [id_eq]
    ring
  · ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul, id_eq]
    ring

theorem gradient_G0 {y : Plane} (hy : y ≠ 0) :
    gradient G0 y = (‖y‖ ^ 2)⁻¹ • y := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! hasFDerivAt_G0 hy using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply,
    innerSL_apply_apply, smul_eq_mul]

theorem hasFDerivAt_centeredStream {P : Plane → ℝ} {b h : Plane}
    (hP : DifferentiableAt ℝ P (b + h)) :
    HasFDerivAt (centeredStream P b) (fderiv ℝ P (b + h) - fderiv ℝ P b) h := by
  have hd := ((hP.hasFDerivAt.comp h ((hasFDerivAt_id h).const_add b)).sub_const (P b)).sub
    (fderiv ℝ P b).hasFDerivAt
  convert! hd using 1

theorem hasFDerivAt_rotatedStream {P : Plane → ℝ} {b y : Plane} {θ : ℝ}
    (hP : DifferentiableAt ℝ P (b + rotation (Circle.exp θ) y)) :
    HasFDerivAt (rotatedStream P b θ)
      ((fderiv ℝ P (b + rotation (Circle.exp θ) y) - fderiv ℝ P b).comp
        (rotation (Circle.exp θ)).toContinuousLinearMap) y :=
  (hasFDerivAt_centeredStream hP).comp y (rotation (Circle.exp θ)).toContinuousLinearMap.hasFDerivAt

theorem gradient_rotatedStream {P : Plane → ℝ} {b y : Plane} {θ : ℝ}
    (hP : DifferentiableAt ℝ P (b + rotation (Circle.exp θ) y)) :
    gradient (rotatedStream P b θ) y = (rotation (Circle.exp θ)).symm
      (gradient P (b + rotation (Circle.exp θ) y) - gradient P b) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! hasFDerivAt_rotatedStream hP using 1
  ext v
  rw [← toDual_gradient (f := P) (x := b + rotation (Circle.exp θ) y),
    ← toDual_gradient (f := P) (x := b)]
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    sub_apply, inner_sub_left, LinearIsometryEquiv.inner_map_eq_flip,
    LinearIsometryEquiv.symm_symm]
  rfl

theorem hasFDerivAt_correction {P : Plane → ℝ} {b y : Plane} {θ ε Ω : ℝ}
    (hP : DifferentiableAt ℝ P (b + rotation (Circle.exp θ) y)) :
    HasFDerivAt (correction P b θ ε Ω)
      (ε⁻¹ • (((fderiv ℝ P (b + rotation (Circle.exp θ) y) - fderiv ℝ P b).comp
        (rotation (Circle.exp θ)).toContinuousLinearMap) - Ω • innerSL ℝ y)) y := by
  have hd := ((hasFDerivAt_rotatedStream hP).sub
    (((hasFDerivAt_id y).norm_sq).const_mul (Ω / 2))).const_mul ε⁻¹
  convert! hd using 1
  · funext z
    simp only [correction, div_eq_mul_inv, Pi.sub_apply, id_eq]
    ring
  · ext v
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, id_eq]
    ring

theorem gradient_correction {P : Plane → ℝ} {b y : Plane} {θ ε Ω : ℝ}
    (hP : DifferentiableAt ℝ P (b + rotation (Circle.exp θ) y)) :
    gradient (correction P b θ ε Ω) y = ε⁻¹ •
      ((rotation (Circle.exp θ)).symm (gradient P (b + rotation (Circle.exp θ) y) - gradient P b) - Ω • y) := by
  apply (InnerProductSpace.toDual ℝ Plane).injective
  ext v
  rw [toDual_gradient, (hasFDerivAt_correction hP).fderiv]
  rw [← toDual_gradient (f := P) (x := b + rotation (Circle.exp θ) y),
    ← toDual_gradient (f := P) (x := b)]
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left,
    inner_sub_left, LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
  rfl

theorem gradient_add_eq {f g : Plane → ℝ} {y : Plane}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    gradient (fun z => f z + g z) y = gradient f y + gradient g y := by
  apply (InnerProductSpace.toDual ℝ Plane).injective
  rw [toDual_gradient, map_add, toDual_gradient, toDual_gradient]
  exact fderiv_add hf hg

/-- The rendered source (7.5) yields the actual frozen field, with the
rotation stream inside1/ε. Only the genuine pointwise regularity needed
for the chain rule is assumed. -/
theorem frozenField_eq_perp_gradient {P : Plane → ℝ} {b y : Plane} {θ ε Ω : ℝ}
    (hy : y ≠ 0) (hε : ε ≠ 0)
    (hP : DifferentiableAt ℝ P (b + rotation (Circle.exp θ) y)) :
    frozenField P b θ ε Ω y = ε • perp (gradient (logRadius P b θ ε Ω) y) := by
  have hgrad : gradient (logRadius P b θ ε Ω) y =
      (‖y‖ ^ 2)⁻¹ • y + ε⁻¹ • ((rotation (Circle.exp θ)).symm
        (gradient P (b + rotation (Circle.exp θ) y) - gradient P b) - Ω • y) := by
    change gradient (fun z => G0 z + correction P b θ ε Ω z) y = _
    rw [gradient_add_eq (hasFDerivAt_G0 hy).differentiableAt
      (hasFDerivAt_correction hP).differentiableAt, gradient_G0 hy, gradient_correction hP]
  simp only [frozenField, kernel, normSq_eq_norm_sq, hgrad, perp_add, perp_smul,
    smul_add, smul_smul, mul_inv_cancel₀ hε, one_smul, perp_sub, rotation_symm, perp_rotation]
  abel

theorem logRadius_tangent {P : Plane → ℝ} {b y : Plane} {θ ε Ω : ℝ}
    (hy : y ≠ 0) (hε : ε ≠ 0)
    (hP : DifferentiableAt ℝ P (b + rotation (Circle.exp θ) y)) :
    fderiv ℝ (logRadius P b θ ε Ω) y (frozenField P b θ ε Ω y) = 0 := by
  rw [frozenField_eq_perp_gradient hy hε hP, map_smul, fderiv_perp_gradient, smul_zero]

theorem contDiffAt_G0 {y : Plane} (hy : y ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) G0 y := by
  have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Plane => ‖z‖ ^ 2) y := contDiffAt_id.norm_sq ℝ
  have hd := (hn.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))).mul
    (contDiffAt_const (c := (1 / 2 : ℝ)))
  convert! hd using 1
  funext z
  rw [log_norm_sq]
  ring

theorem contDiffAt_centeredStream {n : WithTop ℕ∞} {P : Plane → ℝ} {b h : Plane}
    (hP : ContDiffAt ℝ n P (b + h)) : ContDiffAt ℝ n (centeredStream P b) h := by
  have hd := ((hP.comp h (contDiffAt_const.add contDiffAt_id)).sub (contDiffAt_const (c := P b))).sub
    (fderiv ℝ P b).contDiff.contDiffAt
  convert! hd using 1

theorem contDiffAt_rotatedStream {n : WithTop ℕ∞} {P : Plane → ℝ} {b y : Plane} {θ : ℝ}
    (hP : ContDiffAt ℝ n P (b + rotation (Circle.exp θ) y)) :
    ContDiffAt ℝ n (rotatedStream P b θ) y :=
  (contDiffAt_centeredStream hP).comp y (rotation (Circle.exp θ)).toContinuousLinearMap.contDiff.contDiffAt

theorem contDiffAt_correction {n : WithTop ℕ∞} {P : Plane → ℝ} {b y : Plane} {θ ε Ω : ℝ}
    (hP : ContDiffAt ℝ n P (b + rotation (Circle.exp θ) y)) :
    ContDiffAt ℝ n (correction P b θ ε Ω) y := by
  have hn : ContDiffAt ℝ n (fun z : Plane => ‖z‖ ^ 2) y := contDiffAt_id.norm_sq ℝ
  have hd := ((contDiffAt_rotatedStream hP).sub
    ((contDiffAt_const (c := Ω / 2)).mul hn)).mul (contDiffAt_const (c := ε⁻¹))
  convert! hd using 1

@[simp] theorem correction_zero (P : Plane → ℝ) (b : Plane) (θ ε Ω : ℝ) :
    correction P b θ ε Ω 0 = 0 := by
  simp only [correction, rotatedStream, centeredStream, map_zero, add_zero, sub_self,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]

@[simp] theorem radius_zero (P : Plane → ℝ) (b : Plane) (θ ε Ω : ℝ) :
    radius P b θ ε Ω 0 = 0 := by simp only [radius, norm_zero, zero_mul]

theorem radius_pos {P : Plane → ℝ} {b y : Plane} {θ ε Ω : ℝ} (hy : y ≠ 0) :
    0 < radius P b θ ε Ω y := mul_pos (norm_pos_iff.mpr hy) (Real.exp_pos _)

theorem log_radius {P : Plane → ℝ} {b y : Plane} {θ ε Ω : ℝ} (hy : y ≠ 0) :
    Real.log (radius P b θ ε Ω y) = logRadius P b θ ε Ω y := by
  rw [radius, Real.log_mul (norm_ne_zero_iff.mpr hy) (Real.exp_ne_zero _), Real.log_exp]
  rfl

/-- The source even power, written as a smooth polynomial times an
exponential so its value and derivatives at the origin are genuine. -/
def adaptedPower (P : Plane → ℝ) (b : Plane) (θ ε Ω : ℝ) (k : ℕ) (y : Plane) : ℝ :=
  (‖y‖ ^ 2) ^ k * Real.exp (((2 * k : ℕ) : ℝ) * correction P b θ ε Ω y)

theorem adaptedPower_eq_radius_pow (P : Plane → ℝ) (b : Plane) (θ ε Ω : ℝ) (k : ℕ) (y : Plane) :
    adaptedPower P b θ ε Ω k y = radius P b θ ε Ω y ^ (2 * k) := by
  simp only [adaptedPower, radius, mul_pow, Real.exp_nat_mul, pow_mul]

theorem contDiffAt_adaptedPower {P : Plane → ℝ} {b y : Plane} {θ ε Ω : ℝ} (k : ℕ)
    (hP : ContDiffAt ℝ (⊤ : ℕ∞) P (b + rotation (Circle.exp θ) y)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (adaptedPower P b θ ε Ω k) y :=
  ((contDiffAt_id.norm_sq ℝ).pow k).mul
    ((contDiffAt_const (c := ((2 * k : ℕ) : ℝ))).mul (contDiffAt_correction hP)).exp

theorem adaptedPower_eq_exp_logRadius {P : Plane → ℝ} {b y : Plane} {θ ε Ω : ℝ}
    (hy : y ≠ 0) (k : ℕ) :
    adaptedPower P b θ ε Ω k y = Real.exp (((2 * k : ℕ) : ℝ) * logRadius P b θ ε Ω y) := by
  simp only [adaptedPower, logRadius, G0, mul_add, Real.exp_add, Real.exp_nat_mul,
    Real.exp_log (norm_pos_iff.mpr hy), pow_mul]

@[simp] theorem frozenField_zero (P : Plane → ℝ) (b : Plane) (θ ε Ω : ℝ) :
    frozenField P b θ ε Ω 0 = 0 := by
  simp only [frozenField, map_zero, add_zero, sub_self, perp_zero, kernel_zero, smul_zero]

/-- Actual tangency of the source even power. Off the center it follows
from the proved Hamiltonian identity and chain rule; at the center the
zero-extended frozen field is zero. Smoothness there is supplied separately
by `contDiffAt_adaptedPower`, including the source k≥2 case. -/
theorem adaptedPower_tangent {P : Plane → ℝ} {b y : Plane} {θ ε Ω : ℝ}
    (hε : ε ≠ 0) (hP : DifferentiableAt ℝ P (b + rotation (Circle.exp θ) y)) (k : ℕ) :
    fderiv ℝ (adaptedPower P b θ ε Ω k) y (frozenField P b θ ε Ω y) = 0 := by
  by_cases hy : y = 0
  · subst y
    rw [frozenField_zero, map_zero]
  · have hlog : DifferentiableAt ℝ (logRadius P b θ ε Ω) y :=
      (hasFDerivAt_G0 hy).differentiableAt.add (hasFDerivAt_correction hP).differentiableAt
    have hd := ((hlog.hasFDerivAt.const_mul ((2 * k : ℕ) : ℝ)).exp).congr_of_eventuallyEq
      (show adaptedPower P b θ ε Ω k =ᶠ[𝓝 y]
        (fun z => Real.exp (((2 * k : ℕ) : ℝ) * logRadius P b θ ε Ω z)) from by
          filter_upwards [eventually_ne_nhds hy] with z hz
          exact adaptedPower_eq_exp_logRadius hz k)
    rw [hd.fderiv]
    simp only [smul_apply, smul_eq_mul, logRadius_tangent hy hε hP, mul_zero]

theorem fderiv_correction_zero {P : Plane → ℝ} {b : Plane} (θ ε Ω : ℝ)
    (hP : DifferentiableAt ℝ P b) : fderiv ℝ (correction P b θ ε Ω) 0 = 0 := by
  have hd := (hasFDerivAt_correction (y := 0) (θ := θ) (ε := ε) (Ω := Ω)
    (by simpa only [map_zero, add_zero] using hP)).fderiv
  simpa only [map_zero, add_zero, sub_self, ContinuousLinearMap.zero_comp,
    smul_zero, sub_zero] using hd

/-- A genuine C² function whose value and actual derivative vanish has a
local quadratic bound. The constant is obtained from local Lipschitz
regularity of its actual derivative, followed by the convex mean-value bound. -/
theorem exists_quadratic_bound {q : Plane → ℝ} (hq : ContDiffAt ℝ 2 q 0)
    (hq0 : q 0 = 0) (hd0 : fderiv ℝ q 0 = 0) :
    ∃ C ≥ 0, ∃ r > 0, ∀ y : Plane, ‖y‖ < r → |q y| ≤ C * ‖y‖ ^ 2 := by
  have hgrad : ContDiffAt ℝ 1 (fderiv ℝ q) 0 := hq.fderiv_right (by norm_num)
  obtain ⟨K, s, hs, hLip⟩ := hgrad.exists_lipschitzOnWith
  have hreg : ∀ᶠ z in 𝓝 (0 : Plane), DifferentiableAt ℝ q z :=
    ((hq.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num)).mono
      fun z hz => hz.differentiableAt (by norm_num)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hreg)
  refine ⟨K, K.coe_nonneg, r, hr, fun y hy => ?_⟩
  have hinside (z : Plane) (hz : ‖z‖ ≤ ‖y‖) : z ∈ s ∧ DifferentiableAt ℝ q z :=
    hsub (by simpa only [Metric.mem_ball, dist_zero_right] using hz.trans_lt hy)
  have hD (z : Plane) (hz : z ∈ Metric.closedBall 0 ‖y‖) :
      ‖fderiv ℝ q z‖ ≤ (K : ℝ) * ‖y‖ := by
    have hzn : ‖z‖ ≤ ‖y‖ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have h := hLip.dist_le_mul z (hinside z hzn).1 0 (hinside 0 (by simp)).1
    simp only [dist_eq_norm, hd0, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hzn K.coe_nonneg)
  have hmv := (convex_closedBall (0 : Plane) ‖y‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hinside z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)).2)
    hD (by simp : (0 : Plane) ∈ Metric.closedBall 0 ‖y‖)
    (by simp : y ∈ Metric.closedBall 0 ‖y‖)
  simpa only [hq0, sub_zero, Real.norm_eq_abs, pow_two, mul_assoc] using hmv

/-- The actual source correction has the claimed quadratic order; no
quadratic-remainder bound is supplied as a hypothesis. -/
theorem exists_quadratic_correction_bound {P : Plane → ℝ} {b : Plane} (θ ε Ω : ℝ)
    (hP : ContDiffAt ℝ 2 P b) :
    ∃ C ≥ 0, ∃ r > 0, ∀ y : Plane, ‖y‖ < r →
      |correction P b θ ε Ω y| ≤ C * ‖y‖ ^ 2 := by
  have hq : ContDiffAt ℝ 2 (correction P b θ ε Ω) 0 :=
    contDiffAt_correction (by simpa only [map_zero, add_zero] using hP)
  exact exists_quadratic_bound hq (correction_zero P b θ ε Ω)
    (fderiv_correction_zero θ ε Ω (hP.differentiableAt (by norm_num)))

/-- Local comparability in (7.6), derived from the actual centered C²
stream and its proved quadratic remainder. The constants are positive
and fixed before the spatial point is quantified. -/
theorem exists_radius_comparison {P : Plane → ℝ} {b : Plane} (θ ε Ω : ℝ)
    (hP : ContDiffAt ℝ 2 P b) :
    ∃ r > 0, ∃ c > 0, ∃ C > 0, ∀ y : Plane, ‖y‖ < r →
      c * ‖y‖ ≤ radius P b θ ε Ω y ∧ radius P b θ ε Ω y ≤ C * ‖y‖ := by
  obtain ⟨Q, hQ, r, hr, hbound⟩ := exists_quadratic_correction_bound θ ε Ω hP
  refine ⟨r, hr, Real.exp (-(Q * r ^ 2)), Real.exp_pos _, Real.exp (Q * r ^ 2), Real.exp_pos _, ?_⟩
  intro y hy
  have hqb : |correction P b θ ε Ω y| ≤ Q * r ^ 2 :=
    (hbound y hy).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy.le 2) hQ)
  rw [abs_le] at hqb
  constructor
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hqb.1) (norm_nonneg _)).trans_eq (mul_comm _ _)
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hqb.2) (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- The literal regular point stream from the source, excluding self. -/
def regularPointStream {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι) (Ψ : Plane → ℝ) (x : Plane) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, strength j * G0 (x - centers j)) + Ψ x

theorem contDiffAt_regularPointStream {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι) {Ψ : Plane → ℝ} {x : Plane}
    (hsep : ∀ j, j ≠ i → x ≠ centers j) (hΨ : ContDiffAt ℝ (⊤ : ℕ∞) Ψ x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (regularPointStream strength centers i Ψ) x := by
  apply ContDiffAt.add _ hΨ
  apply ContDiffAt.sum
  intro j hj
  exact contDiffAt_const.mul ((contDiffAt_G0 (sub_ne_zero.mpr
    (hsep j (Finset.mem_erase.mp hj).1))).comp x (f := fun z : Plane => z - centers j)
      (contDiffAt_id.sub contDiffAt_const))

/-- In particular the source even-power expression is genuinely C∞ at
the patch center, although log|y| itself is singular there. -/
theorem contDiffAt_actual_adaptedPower_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι) {Ψ : Plane → ℝ}
    (hsep : ∀ j, j ≠ i → centers i ≠ centers j)
    (hΨ : ContDiffAt ℝ (⊤ : ℕ∞) Ψ (centers i)) (θ ε Ω : ℝ) (k : ℕ) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (adaptedPower (regularPointStream strength centers i Ψ) (centers i) θ ε Ω k) 0 := by
  apply contDiffAt_adaptedPower
  simpa only [map_zero, add_zero] using contDiffAt_regularPointStream strength centers i hsep hΨ

theorem actual_radius_comparison {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι) {Ψ : Plane → ℝ}
    (hsep : ∀ j, j ≠ i → centers i ≠ centers j)
    (hΨ : ContDiffAt ℝ (⊤ : ℕ∞) Ψ (centers i)) (θ ε Ω : ℝ) :
    ∃ r > 0, ∃ c > 0, ∃ C > 0, ∀ y : Plane, ‖y‖ < r →
      c * ‖y‖ ≤ radius (regularPointStream strength centers i Ψ) (centers i) θ ε Ω y ∧
      radius (regularPointStream strength centers i Ψ) (centers i) θ ε Ω y ≤ C * ‖y‖ :=
  exists_radius_comparison θ ε Ω
    ((contDiffAt_regularPointStream strength centers i hsep hΨ).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))

theorem gradient_sum_eq {ι : Type*} {S : Finset ι} {f : ι → Plane → ℝ} {x : Plane}
    (hf : ∀ j ∈ S, DifferentiableAt ℝ (f j) x) :
    gradient (fun z => ∑ j ∈ S, f j z) x = ∑ j ∈ S, gradient (f j) x := by
  apply (InnerProductSpace.toDual ℝ Plane).injective
  rw [toDual_gradient, fderiv_fun_sum hf]
  simp only [map_sum, toDual_gradient]

theorem gradient_const_mul_eq {f : Plane → ℝ} {x : Plane}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) :
    gradient (fun z => c * f z) x = c • gradient f x := by
  apply (InnerProductSpace.toDual ℝ Plane).injective
  rw [toDual_gradient, map_smul, toDual_gradient]
  exact fderiv_const_mul hf c

theorem gradient_G0_sub {x c : Plane} (hx : x ≠ c) :
    gradient (fun z => G0 (z - c)) x = (‖x - c‖ ^ 2)⁻¹ • (x - c) := by
  have hd := (hasFDerivAt_G0 (sub_ne_zero.mpr hx)).comp x ((hasFDerivAt_id x).sub_const c)
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! hd using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]

theorem perp_sum {ι : Type*} (S : Finset ι) (v : ι → Plane) :
    perp (∑ j ∈ S, v j) = ∑ j ∈ S, perp (v j) := by
  simp only [perp, Finset.mul_sum]

def regularPointVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι) (Ψ : Plane → ℝ) (x : Plane) : Plane :=
  (∑ j ∈ Finset.univ.erase i, strength j • kernel (x - centers j)) + perp (gradient Ψ x)

/-- The regular stream's velocity is the actual sum of the point kernels
and the exterior stream velocity, proved by differentiation of G0. -/
theorem perp_gradient_regularPointStream {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι) {Ψ : Plane → ℝ} {x : Plane}
    (hsep : ∀ j, j ≠ i → x ≠ centers j) (hΨ : DifferentiableAt ℝ Ψ x) :
    perp (gradient (regularPointStream strength centers i Ψ) x) =
      regularPointVelocity strength centers i Ψ x := by
  have hG (j : ι) (hj : j ∈ Finset.univ.erase i) :
      DifferentiableAt ℝ (fun z => G0 (z - centers j)) x :=
    (hasFDerivAt_G0 (sub_ne_zero.mpr (hsep j (Finset.mem_erase.mp hj).1))).differentiableAt.comp x
      (f := fun z : Plane => z - centers j)
      (differentiableAt_id.sub_const _)
  have hf := fun j hj => (hG j hj).const_mul (strength j)
  change perp (gradient (fun z => (∑ j ∈ Finset.univ.erase i, strength j * G0 (z - centers j)) + Ψ z) x) = _
  rw [gradient_add_eq (DifferentiableAt.fun_sum hf) hΨ, perp_add, gradient_sum_eq hf, perp_sum]
  change (∑ j ∈ Finset.univ.erase i, perp (gradient (fun z => strength j * G0 (z - centers j)) x)) + _ = _
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [gradient_const_mul_eq (hG j hj), gradient_G0_sub (hsep j (Finset.mem_erase.mp hj).1),
    perp_smul, perp_smul, kernel, normSq_eq_norm_sq]

/-- The actual frozen point/exterior velocity, expressed directly with K
before identification with the adapted stream. -/
def actualFrozenField {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι) (Ψ : Plane → ℝ)
    (θ ε Ω : ℝ) (y : Plane) : Plane :=
  ε • kernel y + (rotation (Circle.exp θ)).symm
    (regularPointVelocity strength centers i Ψ (centers i + rotation (Circle.exp θ) y) -
      regularPointVelocity strength centers i Ψ (centers i)) - Ω • perp y

theorem actualFrozenField_eq_frozenField {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι) {Ψ : Plane → ℝ} {θ ε Ω : ℝ} {y : Plane}
    (hsep : ∀ j, j ≠ i → centers i ≠ centers j)
    (hsep_y : ∀ j, j ≠ i → centers i + rotation (Circle.exp θ) y ≠ centers j)
    (hΨ : DifferentiableAt ℝ Ψ (centers i))
    (hΨy : DifferentiableAt ℝ Ψ (centers i + rotation (Circle.exp θ) y)) :
    actualFrozenField strength centers i Ψ θ ε Ω y =
      frozenField (regularPointStream strength centers i Ψ) (centers i) θ ε Ω y := by
  unfold actualFrozenField frozenField
  rw [← perp_gradient_regularPointStream strength centers i hsep_y hΨy,
    ← perp_gradient_regularPointStream strength centers i hsep hΨ, ← perp_sub]

/-- The actual source point/exterior sum is tangent to the genuine adapted
even moment. Tangency is proved, not included in the stream hypotheses. -/
theorem actual_adaptedPower_tangent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι) {Ψ : Plane → ℝ} {θ ε Ω : ℝ} {y : Plane}
    (hsep : ∀ j, j ≠ i → centers i ≠ centers j)
    (hsep_y : ∀ j, j ≠ i → centers i + rotation (Circle.exp θ) y ≠ centers j)
    (hΨ : DifferentiableAt ℝ Ψ (centers i))
    (hΨy : ContDiffAt ℝ (⊤ : ℕ∞) Ψ (centers i + rotation (Circle.exp θ) y)) (hε : ε ≠ 0) (k : ℕ) :
    fderiv ℝ (adaptedPower (regularPointStream strength centers i Ψ) (centers i) θ ε Ω k) y
      (actualFrozenField strength centers i Ψ θ ε Ω y) = 0 := by
  rw [actualFrozenField_eq_frozenField strength centers i hsep hsep_y hΨ (hΨy.differentiableAt (by simp))]
  exact adaptedPower_tangent hε
    ((contDiffAt_regularPointStream strength centers i hsep_y hΨy).differentiableAt (by simp)) k

/-- Tangency is a genuine zero derivative along any differentiable curve
solving the frozen source equation at the evaluation time, including at
the origin. Actual C∞ regularity of the even-power expression supplies the
chain rule, so no totalized-derivative shortcut is used. -/
theorem hasDerivAt_actual_adaptedPower_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι) {Ψ : Plane → ℝ} {θ ε Ω t : ℝ}
    {γ : ℝ → Plane} (hsep : ∀ j, j ≠ i → centers i ≠ centers j)
    (hsep_y : ∀ j, j ≠ i → centers i + rotation (Circle.exp θ) (γ t) ≠ centers j)
    (hΨ : DifferentiableAt ℝ Ψ (centers i))
    (hΨy : ContDiffAt ℝ (⊤ : ℕ∞) Ψ (centers i + rotation (Circle.exp θ) (γ t)))
    (hε : ε ≠ 0) (k : ℕ)
    (hγ : HasDerivAt γ (actualFrozenField strength centers i Ψ θ ε Ω (γ t)) t) :
    HasDerivAt (fun s => adaptedPower (regularPointStream strength centers i Ψ)
      (centers i) θ ε Ω k (γ s)) 0 t := by
  have hP := contDiffAt_regularPointStream strength centers i hsep_y hΨy
  have hd := ((contDiffAt_adaptedPower (ε := ε) (Ω := Ω) k hP).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hγ
  rw [actual_adaptedPower_tangent strength centers i hsep hsep_y hΨ hΨy hε k] at hd
  convert! hd using 1

/-- Source specialization: the singular circulation and the denominator
in the adapted radius are the SAME label strength ε_i. -/
theorem source_adaptedPower_tangent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι) {Ψ : Plane → ℝ} {θ Ω : ℝ} {y : Plane}
    (hsep : ∀ j, j ≠ i → centers i ≠ centers j)
    (hsep_y : ∀ j, j ≠ i → centers i + rotation (Circle.exp θ) y ≠ centers j)
    (hΨ : DifferentiableAt ℝ Ψ (centers i))
    (hΨy : ContDiffAt ℝ (⊤ : ℕ∞) Ψ (centers i + rotation (Circle.exp θ) y))
    (hε : strength i ≠ 0) (k : ℕ) :
    fderiv ℝ (adaptedPower (regularPointStream strength centers i Ψ) (centers i) θ (strength i) Ω k) y
      (actualFrozenField strength centers i Ψ θ (strength i) Ω y) = 0 :=
  actual_adaptedPower_tangent strength centers i hsep hsep_y hΨ hΨy hε k

end EulerLean.Patch.AdaptedRadius

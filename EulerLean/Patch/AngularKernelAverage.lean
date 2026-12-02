import EulerLean.Foundation.Plane
import Mathlib.Analysis.Complex.MeanValue

/-!
# Exact angular averages of the physical Biot–Savart kernel

Source: the disk self velocity used on PDF p.82 in the proof of Lemma3.4.
The primary holomorphic mean-value theorem computes the inverse average
outside a circle. Inside, genuine inversion symmetry of the unit-circle
average changes the integrand into z/(xz-r), holomorphic on the disk with
value zero at its center. This includes x=0 without division by x.

Actual circle integrability is proved away from the pole radius BEFORE
the angular integral identities. The excluded radius r=||x|| is left for
the genuine radial null-set argument in the disk convolution. All factors
are for K=x^perp/|x|^2, with no 1/(2*pi) in K. No PDE/circulation or weak
curl conclusion is assumed.
-/

noncomputable section
namespace EulerLean.Patch.AngularKernelAverage
open Set MeasureTheory Complex Metric Real
open scoped Interval

theorem circleIntegrable_inv {r : ℝ} {x : ℂ} (hr : 0 < r) (hx : ‖x‖ ≠ r) :
    CircleIntegrable (fun z : ℂ => (x - z)⁻¹) 0 r := by
  apply ContinuousOn.circleIntegrable hr.le
  apply ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn
  intro z hz he
  have hzx : x = z := sub_eq_zero.mp he
  apply hx
  simpa only [hzx, mem_sphere, dist_zero_right] using hz

theorem circleAverage_inv_outside {r : ℝ} {x : ℂ} (hr : 0 < r) (hx : r < ‖x‖) :
    circleAverage (fun z : ℂ => (x - z)⁻¹) 0 r = x⁻¹ := by
  have hn (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : x - z ≠ 0 := by
    intro he
    have hzx : z = x := (sub_eq_zero.mp he).symm
    rw [hzx, mem_closedBall, dist_zero_right] at hz
    exact (not_le.mpr hx) hz
  have hd : DifferentiableOn ℂ (fun z : ℂ => (x - z)⁻¹)
      (closure (ball (0 : ℂ) |r|)) := by
    rw [abs_of_pos hr, closure_ball _ hr.ne']
    intro z hz
    exact (((differentiableAt_id.const_sub x).inv (hn z hz))).differentiableWithinAt
  simpa using hd.diffContOnCl.circleAverage

theorem circleAverage_inv_inside {r : ℝ} {x : ℂ} (hr : 0 < r) (hx : ‖x‖ < r) :
    circleAverage (fun z : ℂ => (x - z)⁻¹) 0 r = 0 := by
  let f : ℂ → ℂ := fun z => (x - (r : ℂ) * z)⁻¹
  let g : ℂ → ℂ := fun z => z / (x * z - (r : ℂ))
  have hn (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : x * z - (r : ℂ) ≠ 0 := by
    intro he
    have heq := congrArg norm (sub_eq_zero.mp he)
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    have hlt : ‖x * z‖ < r := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg x) hz1).trans_lt hx
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hlt
    exact (lt_irrefl r) hlt
  have hd : DifferentiableOn ℂ g (closure (ball (0 : ℂ) |(1 : ℝ)|)) := by
    rw [abs_one, closure_ball _ one_ne_zero]
    intro z hz
    have hdnum : DifferentiableAt ℂ (fun z : ℂ => z) z := differentiableAt_id
    have hdden : DifferentiableAt ℂ (fun z : ℂ => x * z - (r : ℂ)) z :=
      (differentiableAt_id.const_mul x).sub_const _
    exact (hdnum.div hdden (hn z hz)).differentiableWithinAt
  rw [circleAverage_eq_circleAverage_zero_one]
  simp only [add_zero]
  change circleAverage f 0 1 = 0
  rw [← circleAverage_zero_one_congr_inv (f := f)]
  have heq : circleAverage (fun z => f z⁻¹) 0 1 = circleAverage g 0 1 := by
    apply circleAverage_congr_sphere
    intro z hz
    have hz0 : z ≠ 0 := by
      have hzn : ‖z‖ = 1 := by simpa using hz
      intro he
      simp [he] at hzn
    dsimp [f, g]
    field_simp
  rw [heq, hd.diffContOnCl.circleAverage]
  simp [g]

theorem circleAverage_kernel {r : ℝ} {x : Plane} (hr : 0 < r) (hx : ‖x‖ ≠ r) :
    circleAverage (fun z : ℂ => kernel (x - z)) 0 r =
      if r < ‖x‖ then kernel x else 0 := by
  have hi := circleIntegrable_inv hr hx
  have hconj := Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm hi
  have hform : (fun z : ℂ => kernel (x - z)) =
      fun z => Complex.I • star ((x - z)⁻¹) := by
    funext z
    simp only [kernel_eq_I_div_conj, div_eq_mul_inv, star_inv₀, smul_eq_mul]
  rw [hform, circleAverage_fun_smul]
  rw [show (fun z : ℂ => star ((x - z)⁻¹)) =
    Complex.conjCLE.toContinuousLinearMap ∘ (fun z : ℂ => (x - z)⁻¹) from rfl,
    hconj]
  by_cases h : r < ‖x‖
  · rw [circleAverage_inv_outside hr h, if_pos h]
    change Complex.I * star (x⁻¹) = kernel x
    rw [kernel_eq_I_div_conj, div_eq_mul_inv, star_inv₀]
  · rw [circleAverage_inv_inside hr (lt_of_le_of_ne (le_of_not_gt h) hx), if_neg h]
    simp

theorem circleIntegrable_kernel {r : ℝ} {x : Plane} (hr : 0 < r) (hx : ‖x‖ ≠ r) :
    CircleIntegrable (fun z : ℂ => kernel (x - z)) 0 r := by
  have heq : (fun z : ℂ => kernel (x - z)) =
      fun z => Complex.I * star ((x - z)⁻¹) := by
    funext z
    simp only [kernel_eq_I_div_conj, div_eq_mul_inv, star_inv₀]
  rw [heq]
  apply ContinuousOn.circleIntegrable hr.le
  apply continuous_const.continuousOn.mul
  apply Complex.continuous_conj.comp_continuousOn
  apply ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn
  intro z hz he
  apply hx
  have hzx : x = z := sub_eq_zero.mp he
  simpa only [hzx, mem_sphere, dist_zero_right] using hz

theorem integral_kernel_circle {r : ℝ} {x : Plane} (hr : 0 < r) (hx : ‖x‖ ≠ r) :
    IntervalIntegrable (fun θ => kernel (x - circleMap 0 r θ)) volume 0 (2 * Real.pi) ∧
      (∫ θ in 0..2 * Real.pi, kernel (x - circleMap 0 r θ)) =
        (2 * Real.pi) • (if r < ‖x‖ then kernel x else 0) := by
  refine ⟨circleIntegrable_kernel hr hx, ?_⟩
  have h := congrArg (fun z : Plane => (2 * Real.pi) • z) (circleAverage_kernel hr hx)
  simpa only [circleAverage, smul_smul,
    mul_inv_cancel₀ (show 2 * Real.pi ≠ 0 by positivity), one_smul] using h

theorem integral_kernel_circle_symmetric {r : ℝ} {x : Plane} (hr : 0 < r) (hx : ‖x‖ ≠ r) :
    (∫ θ in -Real.pi..Real.pi, kernel (x - circleMap 0 r θ)) =
      (2 * Real.pi) • (if r < ‖x‖ then kernel x else 0) := by
  have hp : Function.Periodic (fun θ => kernel (x - circleMap 0 r θ)) (2 * Real.pi) :=
    fun θ => by dsimp; rw [periodic_circleMap]
  have hshift := hp.intervalIntegral_add_eq (-Real.pi) 0
  have hu : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hu, zero_add] at hshift
  exact hshift.trans (integral_kernel_circle hr hx).2

end EulerLean.Patch.AngularKernelAverage

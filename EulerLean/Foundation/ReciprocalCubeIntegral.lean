import EulerLean.Foundation.KernelThirdDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Actual holomorphy of an off-source reciprocal-cube integral

The complex source weight is genuinely L1. A positive ACTIVE-source gap
supplies a common neighborhood and integrable reciprocal-cube/quartic
majorants before PRIMARY dominated differentiation. The literal integral
has the actual complex derivative and is holomorphic on the receiving
ball. Zero weights are handled before any pole value is differentiated.

This is the analytic prerequisite for source PDF p.32, the all-spatial-order
material integral in (4.5). It assumes no analytic integral, assigned jet,
Euler equation or temporal derivative and supplies no material bound.
-/

noncomputable section
namespace EulerLean.ReciprocalCubeIntegral
open Set Filter MeasureTheory
open scoped Topology

variable {α : Type*} [MeasurableSpace α] {m : Measure α}

theorem hasDerivAt_integral {f : α → Plane} (hf : Integrable f m)
    {p : α → Plane} (hp : AEMeasurable p m) {x : Plane} {d : ℝ} (hd : 0 < d)
    (hsep : ∀ᵐ y ∂m, f y ≠ 0 → d ≤ ‖x-p y‖) :
    Integrable (fun y => f y/(x-p y)^3) m ∧
      Integrable (fun y => (-3 : Plane)*f y/(x-p y)^4) m ∧
      HasDerivAt (fun z : Plane => ∫ y, f y/(z-p y)^3 ∂m)
        (∫ y, (-3 : Plane)*f y/(x-p y)^4 ∂m) x := by
  have hhalf : 0 < d/2 := half_pos hd
  have hlow {y : α} (hy : f y ≠ 0 → d ≤ ‖x-p y‖) {z : Plane}
      (hz : z ∈ Metric.ball x (d/2)) (hn : f y ≠ 0) : d/2 ≤ ‖z-p y‖ := by
    have hz' : ‖x-z‖ < d/2 := by
      simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz
    linarith [norm_sub_le_norm_sub_add_norm_sub x z (p y),hy hn]
  have hmeas (z : Plane) : AEStronglyMeasurable (fun y => f y/(z-p y)^3) m :=
    (hf.aemeasurable.div ((aemeasurable_const.sub hp).pow_const 3)).aestronglyMeasurable
  have hDmeas (z : Plane) : AEStronglyMeasurable (fun y => (-3 : Plane)*f y/(z-p y)^4) m :=
    ((hf.aemeasurable.const_mul (-3)).div ((aemeasurable_const.sub hp).pow_const 4)).aestronglyMeasurable
  have hi : Integrable (fun y => f y/(x-p y)^3) m := by
    apply (hf.norm.mul_const (1/d^3)).mono' (hmeas x)
    filter_upwards [hsep] with y hy
    by_cases hz : f y=0
    · simp only [hz,zero_div,norm_zero,zero_mul,le_refl]
    · rw [norm_div,norm_pow]
      calc
        ‖f y‖/‖x-p y‖^3 ≤ ‖f y‖/d^3 :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (pow_le_pow_left₀ hd.le (hy hz) 3)
        _ = _ := by ring
  have hbound : ∀ᵐ y ∂m, ∀ z ∈ Metric.ball x (d/2),
      ‖(-3 : Plane)*f y/(z-p y)^4‖ ≤ ‖f y‖*(3/(d/2)^4) := by
    filter_upwards [hsep] with y hy
    intro z hz
    by_cases hn : f y=0
    · simp only [hn,mul_zero,zero_div,norm_zero,zero_mul,le_refl]
    · rw [norm_div,norm_mul,norm_pow]
      norm_num only [norm_neg,Complex.norm_ofNat]
      calc
        3*‖f y‖/‖z-p y‖^4 ≤ 3*‖f y‖/(d/2)^4 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hhalf.le (hlow hy hz hn) 4)
        _ = _ := by ring
  have hmajor := hf.norm.mul_const (3/(d/2)^4)
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z y => f y/(z-p y)^3) (F' := fun z y => (-3 : Plane)*f y/(z-p y)^4)
    (bound := fun y => ‖f y‖*(3/(d/2)^4)) (Metric.ball_mem_nhds x hhalf)
    (Eventually.of_forall hmeas) hi (hDmeas x) hbound hmajor ?_
  · exact ⟨hi,hh⟩
  · filter_upwards [hsep] with y hy
    intro z hz
    by_cases hn : f y=0
    · simp only [hn,mul_zero,zero_div]
      exact hasDerivAt_const z 0
    · have hz0 : z-p y ≠ 0 := norm_pos_iff.mp (hhalf.trans_le (hlow hy hz hn))
      have hh := (KernelGradient.hasDerivAt_const_div_cube (f y) hz0).comp z
        ((hasDerivAt_id z).sub_const (p y))
      simpa only [Function.comp_def,id_eq,mul_one] using! hh

theorem analyticOnNhd_ball {f : α → Plane} (hf : Integrable f m)
    {p : α → Plane} (hp : AEMeasurable p m) {x : Plane} {d : ℝ} (hd : 0 < d)
    (hsep : ∀ᵐ y ∂m, f y ≠ 0 → d ≤ ‖x-p y‖) :
    AnalyticOnNhd ℂ (fun z : Plane => ∫ y, f y/(z-p y)^3 ∂m) (Metric.ball x (d/2)) := by
  apply DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
  intro z hz
  have hgap : ∀ᵐ y ∂m, f y ≠ 0 → d/2 ≤ ‖z-p y‖ := by
    filter_upwards [hsep] with y hy hn
    have hz' : ‖x-z‖ < d/2 := by
      simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz
    linarith [norm_sub_le_norm_sub_add_norm_sub x z (p y),hy hn]
  exact (hasDerivAt_integral hf hp (half_pos hd) hgap).2.2.differentiableAt.differentiableWithinAt

end EulerLean.ReciprocalCubeIntegral

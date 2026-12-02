import EulerLean.Patch.WeightedWienerAlgebra


/-!
# Actual associativity and unit for weighted Wiener convolution

Absolute summability of a genuine double series is proved before its
regrouping proves convolution associativity. The coefficient-space laws
follow through the injective, actual coefficient map. A single supported
at zero gives the actual two-sided unit. These are proved laws, not
assumptions supplied by a ring structure.

The source one- and two-angle indices are covered by the additive
commutative group case. No Fourier reconstruction, logarithmic series,
contour evolution or PDE existence is claimed here.
-/

noncomputable section
namespace EulerLean.Patch.WeightedWienerLaws
open WeightedWienerSpace WienerConvolution WeightedWienerAlgebra
open scoped ENNReal

theorem summable_sub_rows {G : Type*} [AddCommGroup G] {f g : G → ℂ}
    (hf : Summable (fun a => ‖f a‖)) (hg : Summable (fun a => ‖g a‖)) (n : G) :
    Summable (fun a => f a * g (n - a)) := by
  exact ((hf.mul_norm hg).comp_injective
    (show Function.Injective (fun a : G => (a, n - a)) from
      fun _ _ h => congrArg Prod.fst h)).of_norm

theorem convolution_assoc {G : Type*} [AddCommGroup G] {f g h : G → ℂ}
    (hf : Summable (fun a => ‖f a‖)) (hg : Summable (fun a => ‖g a‖))
    (hh : Summable (fun a => ‖h a‖)) :
    convolution (convolution f g) h = convolution f (convolution g h) := by
  funext n
  have hbound (a : G) : ‖h a‖ ≤ ∑' b, ‖h b‖ :=
    hh.le_tsum a (fun _ _ => norm_nonneg _)
  have hnorm : Summable (fun p : G × G => ‖f p.1 * g p.2 * h (n - (p.1 + p.2))‖) := by
    apply ((hf.mul_norm hg).mul_right (∑' b, ‖h b‖)).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _)
  have hd := hnorm.of_norm
  let e : G × G ≃ G × G :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun p => (p.1 + p.2, p.1)
      left_inv := by
        intro p
        exact Prod.ext (by dsimp; abel_nf) rfl
      right_inv := by
        intro p
        exact Prod.ext rfl (by dsimp; abel_nf) }
  have hd' : Summable (fun p : G × G => f p.2 * g (p.1 - p.2) * h (n - p.1)) := by
    apply (hd.comp_injective e.injective).congr
    intro p
    dsimp [e, Function.comp_def]
    congr 2
    abel_nf
  simp_rw [convolution_eq_tsum_sub]
  calc
    _ = ∑' p, ∑' a, (f a * g (p - a)) * h (n - p) := by
      apply tsum_congr
      intro p
      exact ((summable_sub_rows hf hg p).tsum_mul_right (h (n - p))).symm
    _ = ∑' p : G × G, f p.2 * g (p.1 - p.2) * h (n - p.1) := hd'.tsum_prod.symm
    _ = ∑' p : G × G, f p.1 * g p.2 * h (n - (p.1 + p.2)) := by
      convert e.tsum_eq (fun p : G × G => f p.1 * g p.2 * h (n - (p.1 + p.2))) using 1
      apply tsum_congr
      intro p
      dsimp [e]
      congr 2
      abel_nf

    _ = ∑' a, ∑' b, f a * g b * h (n - (a + b)) := hd.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro a
      rw [← (summable_sub_rows hg hh (n - a)).tsum_mul_left (f a)]
      apply tsum_congr
      intro b
      rw [mul_assoc]
      congr 2
      abel_nf

section Monoid
variable {G : Type*} [AddMonoid G] (w : G → ℝ)

def unit : Space G := by
  classical
  exact lp.single 1 0 (w 0 : ℂ)

theorem coefficients_unit (hw : ∀ a, 0 < w a) :
    coefficients w (unit w) = Set.indicator {0} (fun _ => (1 : ℂ)) := by
  classical
  have hn : (w 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw 0).ne'
  funext a
  by_cases ha : a = 0
  · subst a
    simp [coefficients, unit, hn]
  · simp [coefficients, unit, lp.single_apply, ha]

theorem norm_unit (hw : ∀ a, 0 < w a) : ‖unit w‖ = w 0 := by
  classical
  simpa only [unit, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw 0)] using
    (lp.norm_single (E := fun _ : G => ℂ) (by norm_num : 0 < (1 : ℝ≥0∞)) (0 : G) (w 0 : ℂ))

omit [AddMonoid G] in
theorem summable_norm_coefficients (hw : ∀ a, 1 ≤ w a) (x : Space G) :
    Summable (fun a => ‖coefficients w x a‖) := by
  exact (summable_coefficients (fun a => zero_lt_one.trans_le (hw a)) x).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun a => le_mul_of_one_le_left (norm_nonneg _) (hw a))

variable (hw : ∀ a, 1 ≤ w a) (hsub : ∀ a b, w (a + b) ≤ w a * w b)

theorem unit_multiply (x : Space G) : multiply w hw hsub (unit w) x = x := by
  apply coefficients_injective (fun a => zero_lt_one.trans_le (hw a))
  rw [coefficients_multiply, coefficients_unit w (fun a => zero_lt_one.trans_le (hw a))]
  exact DiscreteConvolution.addConvolution_indicator_zero_left
    (LinearMap.mul ℂ ℂ) 1 (coefficients w x) (fun y => one_mul y)

theorem multiply_unit (x : Space G) : multiply w hw hsub x (unit w) = x := by
  apply coefficients_injective (fun a => zero_lt_one.trans_le (hw a))
  rw [coefficients_multiply, coefficients_unit w (fun a => zero_lt_one.trans_le (hw a))]
  exact DiscreteConvolution.addConvolution_indicator_zero_right
    (LinearMap.mul ℂ ℂ) (coefficients w x) 1 (fun y => mul_one y)

end Monoid

section CommGroup
variable {G : Type*} [AddCommGroup G] (w : G → ℝ)
  (hw : ∀ a, 1 ≤ w a) (hsub : ∀ a b, w (a + b) ≤ w a * w b)

theorem multiply_assoc (x y z : Space G) :
    multiply w hw hsub (multiply w hw hsub x y) z =
      multiply w hw hsub x (multiply w hw hsub y z) := by
  apply coefficients_injective (fun a => zero_lt_one.trans_le (hw a))
  simp_rw [coefficients_multiply]
  exact convolution_assoc (summable_norm_coefficients w hw x)
    (summable_norm_coefficients w hw y) (summable_norm_coefficients w hw z)

end CommGroup

section CommMonoid
variable {G : Type*} [AddCommMonoid G] (w : G → ℝ)
  (hw : ∀ a, 1 ≤ w a) (hsub : ∀ a b, w (a + b) ≤ w a * w b)

theorem multiply_comm (x y : Space G) :
    multiply w hw hsub x y = multiply w hw hsub y x := by
  apply coefficients_injective (fun a => zero_lt_one.trans_le (hw a))
  simp_rw [coefficients_multiply]
  exact DiscreteConvolution.addConvolution_comm
    (LinearMap.mul ℂ ℂ) (coefficients w x) (coefficients w y) (fun a b => mul_comm a b)

end CommMonoid
end EulerLean.Patch.WeightedWienerLaws

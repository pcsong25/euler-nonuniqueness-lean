import EulerLean.Patch.WienerProjections

/-!
# Actual restriction to a smaller analytic radius

Source PDF pages84–86 uses decreasing analytic radii. The underlying
complete model is lp1: its coordinates are WEIGHTED coefficients.
Consequently the identity map does not preserve the physical Fourier
coefficients when the radius changes. The explicit weight-ratio map below
is a contraction and preserves those actual coefficients. Composition and
the identity law follow from actual coefficient injectivity.

This supplies the genuine embeddings of the analytic scale, not a
shrinking-radius evolution or compactness assumption.
-/

noncomputable section
namespace EulerLean.Patch.WienerRadiusRestriction

open WeightedWienerSpace CircularMultiplier

variable {α : Type*} {w W : α → ℝ}

theorem ratio_nonneg (hw : ∀ a, 0 < w a) (hW : ∀ a, 0 < W a) (a : α) :
    0 ≤ w a / W a := (div_pos (hw a) (hW a)).le

theorem ratio_le_one (hW : ∀ a, 0 < W a) (hle : ∀ a, w a ≤ W a) (a : α) :
    w a / W a ≤ 1 := (div_le_one (hW a)).mpr (hle a)

def restrict (hw : ∀ a, 0 < w a) (hW : ∀ a, 0 < W a) (hle : ∀ a, w a ≤ W a)
    (g : Space α) : Space α :=
  ⟨fun a => ((w a / W a : ℝ) : ℂ) * g a, (lp.memℓp g).mono' (fun a => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ratio_nonneg hw hW a)]
    exact mul_le_of_le_one_left (norm_nonneg _) (ratio_le_one hW hle a))⟩

theorem restrict_apply (hw : ∀ a, 0 < w a) (hW : ∀ a, 0 < W a) (hle : ∀ a, w a ≤ W a)
    (g : Space α) (a : α) :
    restrict hw hW hle g a = ((w a / W a : ℝ) : ℂ) * g a := rfl

theorem norm_restrict_le (hw : ∀ a, 0 < w a) (hW : ∀ a, 0 < W a) (hle : ∀ a, w a ≤ W a)
    (g : Space α) : ‖restrict hw hW hle g‖ ≤ ‖g‖ := by
  apply lp.norm_mono (by norm_num)
  intro a
  rw [restrict_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ratio_nonneg hw hW a)]
  exact mul_le_of_le_one_left (norm_nonneg _) (ratio_le_one hW hle a)

def linearMap (hw : ∀ a, 0 < w a) (hW : ∀ a, 0 < W a) (hle : ∀ a, w a ≤ W a) :
    Space α →ₗ[ℂ] Space α where
  toFun := restrict hw hW hle
  map_add' f g := by
    apply lp.ext
    funext a
    change ((w a / W a : ℝ) : ℂ) * (f a + g a) = _
    rw [mul_add]
    rfl
  map_smul' c g := by
    apply lp.ext
    funext a
    change ((w a / W a : ℝ) : ℂ) * (c * g a) = c * (((w a / W a : ℝ) : ℂ) * g a)
    ring

def operator (hw : ∀ a, 0 < w a) (hW : ∀ a, 0 < W a) (hle : ∀ a, w a ≤ W a) :
    Space α →L[ℂ] Space α :=
  (linearMap hw hW hle).mkContinuous 1 (fun g => by
    change ‖restrict hw hW hle g‖ ≤ 1 * ‖g‖
    simpa only [one_mul] using norm_restrict_le hw hW hle g)

theorem operator_apply (hw : ∀ a, 0 < w a) (hW : ∀ a, 0 < W a) (hle : ∀ a, w a ≤ W a)
    (g : Space α) : operator hw hW hle g = restrict hw hW hle g := rfl

theorem norm_operator_le (hw : ∀ a, 0 < w a) (hW : ∀ a, 0 < W a) (hle : ∀ a, w a ≤ W a) :
    ‖operator hw hW hle‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem coefficients_restrict (hw : ∀ a, 0 < w a) (hW : ∀ a, 0 < W a)
    (hle : ∀ a, w a ≤ W a) (g : Space α) :
    coefficients w (restrict hw hW hle g) = coefficients W g := by
  funext a
  change (w a : ℂ)⁻¹ * (((w a / W a : ℝ) : ℂ) * g a) = (W a : ℂ)⁻¹ * g a
  rw [Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr (hw a).ne', Complex.ofReal_ne_zero.mpr (hW a).ne']

theorem restrict_self (hw : ∀ a, 0 < w a) (g : Space α) :
    restrict hw hw (fun _ => le_rfl) g = g := by
  apply WeightedWienerAlgebra.coefficients_injective hw
  exact coefficients_restrict hw hw (fun _ => le_rfl) g

theorem restrict_comp {V : α → ℝ} (hw : ∀ a, 0 < w a) (hW : ∀ a, 0 < W a)
    (hV : ∀ a, 0 < V a) (hlo : ∀ a, w a ≤ W a) (hhi : ∀ a, W a ≤ V a) (g : Space α) :
    restrict hw hW hlo (restrict hW hV hhi g) =
      restrict hw hV (fun a => (hlo a).trans (hhi a)) g := by
  apply WeightedWienerAlgebra.coefficients_injective hw
  rw [coefficients_restrict, coefficients_restrict, coefficients_restrict]

theorem weight_mono {ρ σ : ℝ} (h : ρ ≤ σ) (k : ℕ) (m : ℤ) : weight ρ k m ≤ weight σ k m := by
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (abs_nonneg _)))
  positivity

def radiusOperator {ρ σ : ℝ} (h : ρ ≤ σ) (k : ℕ) : Space ℤ →L[ℂ] Space ℤ :=
  operator (weight_pos ρ k) (weight_pos σ k) (weight_mono h k)

theorem norm_radiusOperator_le {ρ σ : ℝ} (h : ρ ≤ σ) (k : ℕ) : ‖radiusOperator h k‖ ≤ 1 :=
  norm_operator_le _ _ _

theorem physical_coefficients_radiusOperator {ρ σ : ℝ} (h : ρ ≤ σ) (k : ℕ) (g : Space ℤ) :
    coefficients (weight ρ k) (radiusOperator h k g) = coefficients (weight σ k) g :=
  coefficients_restrict (weight_pos ρ k) (weight_pos σ k) (weight_mono h k) g

end EulerLean.Patch.WienerRadiusRestriction

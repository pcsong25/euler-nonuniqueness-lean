import EulerLean.Patch.WienerLowChart
import EulerLean.Patch.WeightedWienerLaws

/-!
# Genuine real symmetry of Wiener coefficients and low-mode coordinates

Source: PDF page82. The operation Rg(m)=conj(g(-m)) is an actual
real-linear isometry of the complete coefficient space and is involutive.
For every even real weight its physical coefficients have exactly the
same conjugate reflection. Norm summability is proved before actual
convolution rows are conjugated and reindexed.

R commutes with actual convolution and the zero, low, high and COMBINED
first-mode projections. It swaps the individual +1 and -1 projections.
Thus it commutes with the literal map Phi from (7.14), whose scalar
coefficients are real. For real input v the reflected constructed fixed
point lies in the SAME closed ball and satisfies the SAME fixed-point
equation. Actual uniqueness proves that the constructed ell is real,
with all previously proved quadratic and next-order summability bounds.

No real-chart oracle, analytic/differentiable chart dependence, physical
area/centroid identification or contour evolution is assumed or claimed.
-/

noncomputable section
namespace EulerLean.Patch.WienerReality
open Set WeightedWienerSpace WienerProjections WienerLowChart WienerConvolution
open scoped ENNReal Topology

def coefficientReflection (f : ℤ → ℂ) (m : ℤ) : ℂ := star (f (-m))

def reality (g : Space ℤ) : Space ℤ :=
  ⟨fun m => star (g (-m)), by
    apply (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mpr
    have h := ((lp.memℓp g).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).comp_injective neg_injective
    simpa only [Function.comp_def, norm_star, ENNReal.toReal_one, Real.rpow_one] using h⟩

theorem reality_apply (g : Space ℤ) (m : ℤ) : reality g m = star (g (-m)) := rfl

theorem norm_reality (g : Space ℤ) : ‖reality g‖ = ‖g‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simpa only [reality_apply, norm_star, ENNReal.toReal_one, one_div_one, Real.rpow_one, Equiv.neg_apply] using
    (Equiv.neg ℤ).tsum_eq (fun m => ‖g m‖)

theorem reality_involutive (g : Space ℤ) : reality (reality g) = g := by
  apply lp.ext
  funext m
  simp only [reality_apply, neg_neg, star_star]

theorem reality_add (f g : Space ℤ) : reality (f + g) = reality f + reality g := by
  apply lp.ext
  funext m
  change star (f (-m) + g (-m)) = star (f (-m)) + star (g (-m))
  exact star_add _ _

theorem reality_sub (f g : Space ℤ) : reality (f - g) = reality f - reality g := by
  apply lp.ext
  funext m
  change star (f (-m) - g (-m)) = star (f (-m)) - star (g (-m))
  exact star_sub _ _

theorem reality_smul (c : ℂ) (g : Space ℤ) : reality (c • g) = star c • reality g := by
  apply lp.ext
  funext m
  change star (c * g (-m)) = star c * star (g (-m))
  simpa only [mul_comm] using (star_mul c (g (-m)))

def realLinear : Space ℤ →ₗ[ℝ] Space ℤ where
  toFun := reality
  map_add' := reality_add
  map_smul' c g := by
    apply lp.ext
    funext m
    change star (c • g (-m)) = c • star (g (-m))
    simp only [star_smul, star_trivial]

def operator : Space ℤ →ₗᵢ[ℝ] Space ℤ where
  toLinearMap := realLinear
  norm_map' := norm_reality

theorem isometry_reality : Isometry reality := operator.isometry

theorem even_weight (ρ : ℝ) (k : ℕ) (m : ℤ) :
    CircularMultiplier.weight ρ k (-m) = CircularMultiplier.weight ρ k m := by
  simp only [CircularMultiplier.weight, Int.cast_neg, abs_neg]

theorem coefficients_reality (w : ℤ → ℝ) (hw : ∀ m, w (-m) = w m) (g : Space ℤ) :
    coefficients w (reality g) = coefficientReflection (coefficients w g) := by
  funext m
  simp [coefficients, coefficientReflection, reality_apply, hw]

theorem mask_reflection (s : Set ℤ) (g : Space ℤ) :
    reality (mask s g) = mask {m : ℤ | -m ∈ s} (reality g) := by
  apply lp.ext
  funext m
  change star (s.indicator (fun m => g m) (-m)) =
    {m : ℤ | -m ∈ s}.indicator (fun m => star (g (-m))) m
  by_cases hm : -m ∈ s <;> simp [hm]

theorem reality_low (g : Space ℤ) : reality (low g) = low (reality g) := by
  change reality (mask lowSet g) = mask lowSet (reality g)
  rw [mask_reflection]
  congr 1
  ext m
  simp only [lowSet, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  omega

theorem reality_high (g : Space ℤ) : reality (high g) = high (reality g) := by
  change reality (mask lowSetᶜ g) = mask lowSetᶜ (reality g)
  rw [mask_reflection]
  congr 1
  ext m
  simp only [lowSet, mem_ofPred_eq, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
  omega

theorem reality_zeroMode (g : Space ℤ) : reality (zeroMode g) = zeroMode (reality g) := by
  change reality (mask {0} g) = mask {0} (reality g)
  rw [mask_reflection]
  congr 1
  ext m
  simp

theorem reality_firstModes (g : Space ℤ) : reality (firstModes g) = firstModes (reality g) := by
  change reality (mask {-1, 1} g) = mask {-1, 1} (reality g)
  rw [mask_reflection]
  congr 1
  ext m
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  omega

theorem reality_positiveMode (g : Space ℤ) : reality (positiveMode g) = negativeMode (reality g) := by
  change reality (mask {1} g) = mask {-1} (reality g)
  rw [mask_reflection]
  congr 1
  ext m
  simp only [mem_ofPred_eq, mem_singleton_iff]
  omega

theorem reality_negativeMode (g : Space ℤ) : reality (negativeMode g) = positiveMode (reality g) := by
  change reality (mask {-1} g) = mask {1} (reality g)
  rw [mask_reflection]
  congr 1
  ext m
  simp only [mem_ofPred_eq, mem_singleton_iff]
  omega


theorem summable_norm_coefficientReflection {f : ℤ → ℂ}
    (hf : Summable (fun m => ‖f m‖)) : Summable (fun m => ‖coefficientReflection f m‖) := by
  simpa only [Function.comp_def, coefficientReflection, norm_star] using hf.comp_injective neg_injective

theorem coefficientReflection_convolution {f g : ℤ → ℂ}
    (hf : Summable (fun m => ‖f m‖)) (hg : Summable (fun m => ‖g m‖)) :
    coefficientReflection (convolution f g) =
      convolution (coefficientReflection f) (coefficientReflection g) := by
  funext m
  have hrow := WeightedWienerLaws.summable_sub_rows hf hg (-m)
  have hright := WeightedWienerLaws.summable_sub_rows
    (summable_norm_coefficientReflection hf) (summable_norm_coefficientReflection hg) m
  simp only [coefficientReflection, convolution_eq_tsum_sub]
  change Complex.conjCLE.toContinuousLinearMap
    (∑' a : ℤ, f a * g (-m - a)) = _
  rw [Complex.conjCLE.toContinuousLinearMap.map_tsum hrow]
  change (∑' a : ℤ, star (f a * g (-m - a))) = _
  rw [← (Equiv.neg ℤ).tsum_eq (fun a : ℤ => star (f a * g (-m - a)))]
  apply tsum_congr
  intro a
  simp only [Equiv.neg_apply]
  have he : -m - -a = -(m - a) := by abel
  rw [he, star_mul, mul_comm]

theorem reality_product {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (x y : Space ℤ) :
    reality (productOperator hρ k x y) = productOperator hρ k (reality x) (reality y) := by
  let w := CircularMultiplier.weight ρ k
  have hw : ∀ m, w (-m) = w m := even_weight ρ k
  apply WeightedWienerAlgebra.coefficients_injective (CircularMultiplier.weight_pos ρ k)
  change coefficients w (reality (productOperator hρ k x y)) =
    coefficients w (productOperator hρ k (reality x) (reality y))
  rw [coefficients_reality w hw, coefficients_productOperator, coefficients_productOperator,
    coefficients_reality w hw, coefficients_reality w hw]
  exact coefficientReflection_convolution
    (WeightedWienerLaws.summable_norm_coefficients w (one_le_weight hρ k) x)
    (WeightedWienerLaws.summable_norm_coefficients w (one_le_weight hρ k) y)

theorem reality_square {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (x : Space ℤ) :
    reality (square hρ k x) = square hρ k (reality x) := reality_product hρ k x x

theorem reality_cube {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (x : Space ℤ) :
    reality (cube hρ k x) = cube hρ k (reality x) := by
  rw [cube, reality_product, reality_square]
  rfl

theorem reality_phi {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (v ell : Space ℤ) :
    reality (phi hρ k v ell) = phi hρ k (reality v) (reality ell) := by
  simp only [phi, rhs, reality_add, reality_sub, reality_smul, reality_zeroMode,
    reality_firstModes, reality_square, reality_cube]
  norm_num

theorem exists_real_low_fixedPoint {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (v : Space ℤ)
    (hv : ‖v‖ ≤ 1 / 16) (hreal : reality v = v) :
    ∃ ell : Space ℤ, ‖ell‖ ≤ 2 * ‖v‖ ^ 2 ∧ low ell = ell ∧ reality ell = ell ∧
      phi hρ k v ell = ell ∧
      Summable (fun m : ℤ => CircularMultiplier.weight ρ (k + 1) m *
        ‖coefficients (CircularMultiplier.weight ρ k) ell m‖) ∧
      CircularMultiplier.wienerNorm ρ (k + 1) (coefficients (CircularMultiplier.weight ρ k) ell) ≤ 4 * ‖v‖ ^ 2 := by
  obtain ⟨ell, hell, hlow, hfix, huniq⟩ := exists_unique_low_fixedPoint hρ k v hv
  have hRnorm : ‖reality ell‖ ≤ 2 * ‖v‖ ^ 2 := by rwa [norm_reality]
  have hRfix : phi hρ k v (reality ell) = reality ell := by
    have hh := congrArg reality hfix
    rw [reality_phi, hreal] at hh
    exact hh
  have hR : reality ell = ell := huniq (reality ell) hRnorm hRfix
  have hg := low_gain_derivative (ρ := ρ) k ell hlow
  exact ⟨ell, hell, hlow, hR, hfix, hg.1, hg.2.trans (by nlinarith only [hell])⟩


theorem coefficients_conjugate_symmetric (w : ℤ → ℝ) (hw : ∀ m, w (-m) = w m)
    (g : Space ℤ) (hg : reality g = g) (m : ℤ) :
    coefficients w g (-m) = star (coefficients w g m) := by
  have hh := congrFun (coefficients_reality w hw g) (-m)
  rw [hg] at hh
  simpa only [coefficientReflection, neg_neg] using hh

end EulerLean.Patch.WienerReality

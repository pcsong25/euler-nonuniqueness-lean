import EulerLean.Patch.WeightedWienerSpace
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Actual strongly continuous circular evolution on the complete space

Source: PDF page83. The explicit diagonal exponential acts on genuine
complex l1 coordinates, hence on the weighted physical coefficients.
It gives complex-linear isometries and the exact group law. Strong
continuity follows from actual summable domination by twice the initial
coordinate norms, not from a supplied semigroup or generator assumption.
No contour linearization or nonlinear evolution is asserted.
-/

noncomputable section
namespace EulerLean.Patch.CircularWienerGroup

open WeightedWienerSpace
open scoped ENNReal Topology

def evolve (ε t : ℝ) (g : Space ℤ) : Space ℤ :=
  ⟨CircularMultiplier.evolution ε t g, by
    apply (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mpr
    simpa only [CircularMultiplier.norm_evolution] using
      (lp.memℓp g).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)⟩

theorem norm_evolve (ε t : ℝ) (g : Space ℤ) : ‖evolve ε t g‖ = ‖g‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [evolve, CircularMultiplier.norm_evolution]

theorem coefficients_evolve (ε t : ℝ) (w : ℤ → ℝ) (g : Space ℤ) :
    coefficients w (evolve ε t g) = CircularMultiplier.evolution ε t (coefficients w g) := by
  funext m
  simp only [coefficients, evolve, CircularMultiplier.evolution]
  ring

theorem evolve_zero (ε : ℝ) (g : Space ℤ) : evolve ε 0 g = g := by
  apply lp.ext
  funext m
  simp only [evolve, CircularMultiplier.evolution, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul]

theorem evolve_add (ε s t : ℝ) (g : Space ℤ) :
    evolve ε (s + t) g = evolve ε s (evolve ε t g) := by
  apply lp.ext
  funext m
  simp only [evolve, CircularMultiplier.evolution, Complex.ofReal_add, add_mul,
    Complex.exp_add, mul_assoc]

def linearMap (ε t : ℝ) : Space ℤ →ₗ[ℂ] Space ℤ where
  toFun := evolve ε t
  map_add' := by
    intro f g
    apply lp.ext
    funext m
    simp only [evolve, CircularMultiplier.evolution, lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' := by
    intro c g
    apply lp.ext
    funext m
    simp only [evolve, CircularMultiplier.evolution, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

def operator (ε t : ℝ) : Space ℤ →L[ℂ] Space ℤ :=
  (linearMap ε t).mkContinuous 1 (fun g => by
    change ‖evolve ε t g‖ ≤ 1 * ‖g‖
    simp only [norm_evolve, one_mul, le_refl])

theorem continuous_evolve (ε : ℝ) (g : Space ℤ) : Continuous (fun t : ℝ => evolve ε t g) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  have hs : Summable (fun m : ℤ => 2 * ‖g m‖) := by
    have hnorm : Summable (fun m : ℤ => ‖g m‖) := by
      simpa only [ENNReal.toReal_one, Real.rpow_one] using
        (lp.memℓp g).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    exact hnorm.mul_left 2
  have ht := tendsto_tsum_of_dominated_convergence (g := fun _ : ℤ => (0 : ℝ)) hs
    (fun m => show Filter.Tendsto
        (fun t : ℝ => ‖evolve ε t g m - evolve ε t₀ g m‖) (𝓝 t₀) (𝓝 0) from by
      have hc : Continuous (fun t : ℝ => evolve ε t g m) := by
        exact (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul_const (CircularMultiplier.frequency ε m))).mul_const (g m)
      simpa only [Pi.sub_apply, sub_self, norm_zero] using
        ((hc.sub (continuous_const (y := evolve ε t₀ g m))).norm.continuousAt (x := t₀)).tendsto)
    (Filter.Eventually.of_forall fun t m => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hb := norm_sub_le (evolve ε t g m) (evolve ε t₀ g m)
      simpa only [evolve, CircularMultiplier.norm_evolution, two_mul] using hb)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal),
    ENNReal.toReal_one, one_div_one, Real.rpow_one, lp.coeFn_sub, Pi.sub_apply,
    tsum_zero] using ht

end EulerLean.Patch.CircularWienerGroup

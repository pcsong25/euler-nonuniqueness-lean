/-
True continuity after a strict analytic-radius loss from coefficientwise
continuity and an actual larger-radius bound. Finite Fourier projections
are genuinely continuous, the limiting weighted summability is actual,
and the certified exponential tail gives uniform convergence before the
primary continuity-of-uniform-limits theorem is applied. No Banach-path
continuity or nonlinear evolution regularity is supplied as a conclusion
field. This is a generic ingredient for the actual Galerkin right side.
-/
import EulerLean.Patch.WienerLocalRadialEvolution

noncomputable section
namespace EulerLean.Patch.WienerCoefficientContinuity
open Set Filter Metric CircularMultiplier WeightedWienerSpace WienerRadiusRestriction
open WienerRadiusCompact FourierAnalyticTail
open scoped Topology
local notation "E" => Space ℤ

theorem continuous_restriction {α : Type*} [TopologicalSpace α] {ρ σ M : ℝ}
    (hrs : ρ<σ) (k : ℕ) {F : α → E} (hM : ∀ a,‖F a‖≤M)
    (hcoeff : ∀ m,Continuous (fun a => coefficients (weight σ k) (F a) m)) :
    Continuous (fun a => radiusOperator hrs.le k (F a)) := by
  have hcoord (m : ℤ) : Continuous (fun a => (F a) m) := by
    have he (a : α) : (F a) m=(weight σ k m:ℂ)*coefficients (weight σ k) (F a) m := by
      dsimp only [coefficients]
      exact (mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (weight_pos σ k m).ne') _).symm
    exact (continuous_const.mul (hcoeff m)).congr (fun a => (he a).symm)
  let G (N : ℕ) (a : α) := finiteProjection (frequencySet N) (F a)
  have hG (N : ℕ) : Continuous (G N) := by
    have hh := continuous_finsetSum (frequencySet N) (fun m _ =>
      (lp.singleContinuousLinearMap ℂ (fun _:ℤ => ℂ) 1 m).continuous.comp (hcoord m))
    simpa only [G,finiteProjection,_root_.sum_apply,coordinate_apply,Function.comp_def,lp.singleContinuousLinearMap_apply] using! hh
  have hGM (N : ℕ) (a : α) : ‖G N a‖≤M := by
    dsimp only [G]
    rw [finiteProjection_eq_mask]
    exact (WienerProjections.norm_mask_le _ _).trans (hM a)
  have hc (m : ℤ) : TendstoUniformly (fun N a => coefficients (weight σ k) (G N a) m)
      (fun a => coefficients (weight σ k) (F a) m) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro e he
    filter_upwards [eventually_ge_atTop m.natAbs] with N hN
    have hm : m∈frequencySet N := by
      apply Finset.mem_Icc.mpr
      have hh' : (m.natAbs:ℤ)≤(N:ℤ) := by exact_mod_cast hN
      have hh : |m|≤(N:ℤ) := by simpa only [Int.natCast_natAbs] using hh'
      exact abs_le.mp hh
    intro a
    dsimp only [G]
    rw [finiteProjection_eq_mask,WienerProjections.operator_apply,WienerProjections.coefficients_mask]
    simp only [indicator_of_mem (show m∈(frequencySet N:Set ℤ) from hm),dist_self]
    exact he
  obtain ⟨H,hH,hu⟩ := WienerUniformRadiusLimit.uniform_restriction hrs k hGM hc
  have he (a : α) : H a=F a :=
    WeightedWienerAlgebra.coefficients_injective (weight_pos σ k) (hH a).1
  have hu' : TendstoUniformly (fun N a => radiusOperator hrs.le k (G N a))
      (fun a => radiusOperator hrs.le k (F a)) atTop := by simpa only [he] using hu
  exact hu'.continuous (Eventually.of_forall (fun N => (radiusOperator hrs.le k).continuous.comp (hG N))).frequently

end EulerLean.Patch.WienerCoefficientContinuity

import EulerLean.Patch.FourierAnalyticTail
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# Genuine compact embeddings between Wiener analytic radii

Source PDF p.86: bounded Fourier coefficients at a strictly larger radius
have compact closure after restriction to a smaller radius. The finite
projections here are ACTUAL continuous linear maps, written as finite
sums of coordinate evaluation followed by single-coordinate inclusion.
Their ranges lie in the span of finitely many actual coordinate vectors;
the finite-dimensional range certificate is proved explicitly.

Each coordinate map factors through the genuinely finite-dimensional
complex scalars, so the primary compact-operator theorems make every
finite projection and its composition with radius restriction compact.
The actual high-frequency tail bound from `FourierAnalyticTail` gives
operator-norm convergence of these finite maps to `radiusOperator`.
The primary closedness theorem for compact operators then proves actual
compactness and compact closure of the restricted image of every bounded
closed ball. The radius map preserves the physical Fourier coefficients,
as already proved by `WienerRadiusRestriction`.

No compactness of trajectories, time equicontinuity, contour equation or
Galerkin existence is supplied as an assumption or asserted here.
-/

noncomputable section
namespace EulerLean.Patch.WienerRadiusCompact
open Set Filter Metric WeightedWienerSpace WienerProjections WienerRadiusRestriction FourierAnalyticTail
open scoped Topology
local notation "E" => Space ℤ

def coordinate (m : ℤ) : E →L[ℂ] E :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 1 m).comp
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 m)

theorem coordinate_apply (m : ℤ) (g : E) : coordinate m g = lp.single 1 m (g m) := rfl

def finiteProjection (s : Finset ℤ) : E →L[ℂ] E := ∑ m ∈ s, coordinate m

theorem finiteProjection_eq_mask (s : Finset ℤ) : finiteProjection s = operator (s : Set ℤ) := by
  ext g m
  simp only [finiteProjection, _root_.sum_apply, coordinate_apply,
    lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]
  by_cases hm : m ∈ s <;> simp [WienerProjections.operator_apply, mask_apply, hm]

theorem range_finiteProjection_le (s : Finset ℤ) :
    (finiteProjection s).toLinearMap.range ≤
      Submodule.span ℂ ((fun m : ℤ => lp.single 1 m (1 : ℂ)) '' (s : Set ℤ)) := by
  rintro _ ⟨g, rfl⟩
  change finiteProjection s g ∈ _
  simp only [finiteProjection, _root_.sum_apply]
  apply Submodule.sum_mem
  intro m hm
  rw [coordinate_apply]
  have heq : (lp.single 1 m (g m) : E) = g m • lp.single 1 m (1 : ℂ) := by
    simpa only [smul_eq_mul, mul_one] using lp.single_smul («E» := fun _ : ℤ => ℂ) 1 m (g m) (1 : ℂ)
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hm, rfl⟩)

theorem finiteDimensional_range_finiteProjection (s : Finset ℤ) :
    FiniteDimensional ℂ (finiteProjection s).toLinearMap.range := by
  have : FiniteDimensional ℂ
      (Submodule.span ℂ ((fun m : ℤ => lp.single 1 m (1 : ℂ)) '' (s : Set ℤ))) :=
    FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image _)
  exact FiniteDimensional.of_injective (Submodule.inclusion (range_finiteProjection_le s))
    (Submodule.inclusion_injective (range_finiteProjection_le s))

theorem isCompactOperator_coordinate (m : ℤ) : IsCompactOperator (coordinate m) := by
  have hh := isCompactOperator_of_locallyCompactSpace_dom
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 m)
  exact hh.clm_comp (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 1 m)

theorem isCompactOperator_finiteProjection (s : Finset ℤ) :
    IsCompactOperator (finiteProjection s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [finiteProjection, Finset.sum_empty] using!
      (isCompactOperator_zero : IsCompactOperator (fun _ : E => (0 : E)))
  | @insert m s hm ih =>
    simpa only [finiteProjection, Finset.sum_insert hm] using!
      (isCompactOperator_coordinate m).add ih

def approximation {ρ σ : ℝ} (h : ρ ≤ σ) (k N : ℕ) : E →L[ℂ] E :=
  (finiteProjection (frequencySet N)).comp (radiusOperator h k)

theorem isCompactOperator_approximation {ρ σ : ℝ} (h : ρ ≤ σ) (k N : ℕ) :
    IsCompactOperator (approximation h k N) :=
  (isCompactOperator_finiteProjection (frequencySet N)).comp_clm (radiusOperator h k)

theorem difference_apply {ρ σ : ℝ} (h : ρ ≤ σ) (k N : ℕ) (g : E) :
    (radiusOperator h k - approximation h k N) g =
      mask (frequencySet N : Set ℤ)ᶜ (radiusOperator h k g) := by
  have hh := mask_compl_add (frequencySet N : Set ℤ) (radiusOperator h k g)
  change radiusOperator h k g - finiteProjection (frequencySet N) (radiusOperator h k g) = _
  rw [finiteProjection_eq_mask, WienerProjections.operator_apply]
  exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hh.symm)

theorem norm_difference_le {ρ σ : ℝ} (h : ρ ≤ σ) (k N : ℕ) :
    ‖radiusOperator h k - approximation h k N‖ ≤ Real.exp ((ρ - σ) * N) := by
  apply (radiusOperator h k - approximation h k N).opNorm_le_bound (Real.exp_pos _).le
  intro g
  rw [difference_apply]
  exact norm_tail_radiusOperator_le h k N g

theorem tendsto_approximation {ρ σ : ℝ} (h : ρ < σ) (k : ℕ) :
    Tendsto (approximation h.le k) atTop (𝓝 (radiusOperator h.le k)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun N => by simpa only [norm_sub_rev] using norm_difference_le h.le k N)
    (tendsto_tail_factor h)

theorem isCompactOperator_radiusOperator {ρ σ : ℝ} (h : ρ < σ) (k : ℕ) :
    IsCompactOperator (radiusOperator h.le k) :=
  isCompactOperator_of_tendsto (tendsto_approximation h k)
    (Eventually.of_forall (isCompactOperator_approximation h.le k))

theorem isCompact_closure_image_closedBall {ρ σ : ℝ} (h : ρ < σ) (k : ℕ) (M : ℝ) :
    IsCompact (closure ((radiusOperator h.le k) '' closedBall (0 : E) M)) :=
  (isCompactOperator_radiusOperator h k).isCompact_closure_image_closedBall M

theorem exists_convergent_subsequence {ρ σ : ℝ} (h : ρ < σ) (k : ℕ)
    {M : ℝ} (g : ℕ → E) (hg : ∀ n, ‖g n‖ ≤ M) :
    ∃ z : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => radiusOperator h.le k (g (φ n))) atTop (𝓝 z) := by
  have hm (n : ℕ) : radiusOperator h.le k (g n) ∈
      closure ((radiusOperator h.le k) '' closedBall (0 : E) M) := by
    apply subset_closure
    exact ⟨g n, mem_closedBall_zero_iff.mpr (hg n), rfl⟩
  obtain ⟨z, _, φ, hφ, hz⟩ :=
    (isCompact_closure_image_closedBall h k M).tendsto_subseq hm
  exact ⟨z, φ, hφ, hz⟩

end EulerLean.Patch.WienerRadiusCompact

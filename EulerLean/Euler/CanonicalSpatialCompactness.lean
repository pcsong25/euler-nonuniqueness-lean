import EulerLean.Euler.CanonicalHolderModulus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Sequences

/-!
# Spatial compactness from finite vorticity norms

Source: the fixed-time spatial compactness step of Lemma 6.3, PDF p. 65,
arXiv:2610.40553v1. The proved canonical Hölder estimate and the radius-one
velocity bound give compact closure on every compact spatial set by the primary
Arzelà–Ascoli theorem. Only common real `L¹ + L^q` bounds, `q > 2`, enter.
Neither a vorticity `L∞` bound nor a common compact support is needed here.

This is a spatial statement. The time estimate (6.7), a single space-time
subsequence, and the inverse-flow convergence (6.8) remain separate obligations.
-/

noncomputable section

namespace EulerLean.Euler.CanonicalSpatialCompactness

open Set Filter MeasureTheory Metric CanonicalHolderModulus
open scoped ENNReal Topology BoundedContinuousFunction

/-- The actual canonical field restricted to a compact spatial set. -/
def restrictedVelocity {q : ℝ} (hq : 2 < q) (K : Set Plane) [CompactSpace K]
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) : K →ᵇ Plane :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x : K => canonicalVelocity ω (x : Plane),
      (uniformContinuous_canonicalVelocity hq hω1 hωq).continuous.comp
        continuous_subtype_val⟩

/-- One finite `L¹ + L^q` bound yields actual compact closure of the
restricted velocity family, even when its individual vorticity `L∞` norms
diverge. The index may include both a cutoff index and a time parameter. -/
theorem isCompact_closure_range {ι : Type*} {q M : ℝ} (hq : 2 < q)
    (K : Set Plane) [CompactSpace K] (ω : ι → Plane → ℝ)
    (h1 : ∀ i, MemLp (ω i) 1 volume)
    (hqp : ∀ i, MemLp (ω i) (ENNReal.ofReal q) volume)
    (hM : ∀ i, (eLpNorm (ω i) 1 volume).toReal +
      (eLpNorm (ω i) (ENNReal.ofReal q) volume).toReal ≤ M) :
    IsCompact (closure (range (fun i => restrictedVelocity hq K (h1 i) (hqp i)))) := by
  let F := fun i => restrictedVelocity hq K (h1 i) (hqp i)
  apply BoundedContinuousFunction.arzela_ascoli
    (closedBall (0 : Plane) ((kernelConjugateConstant q + 1) * M))
    (isCompact_closedBall _ _) (range F)
  · rintro f x ⟨i, rfl⟩
    simpa only [mem_closedBall, dist_zero_right, F, restrictedVelocity,
      BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using
      norm_canonicalVelocity_le_of_norms_le hq (h1 i) (hqp i) (hM i) (x : Plane)
  · let α := 1 - 2 / q
    have hα : 0 < α := exponent_pos hq
    refine equicontinuous_of_continuity_modulus
      (fun r => holderConstant q * M * r ^ α) ?_ _ ?_
    · simpa only [Real.zero_rpow hα.ne', mul_zero] using
        (tendsto_const_nhds.mul
          (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto :
            Tendsto (fun r : ℝ => holderConstant q * M * r ^ α)
              (𝓝 0) (𝓝 (holderConstant q * M * (0 : ℝ) ^ α)))
    · rintro x y ⟨f, i, rfl⟩
      have hqM : (eLpNorm (ω i) (ENNReal.ofReal q) volume).toReal ≤ M :=
        (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (hM i)
      calc
        dist (F i x) (F i y) ≤ holderConstant q *
            (eLpNorm (ω i) (ENNReal.ofReal q) volume).toReal *
              ‖(x : Plane) - (y : Plane)‖ ^ α := by
          simpa only [dist_eq_norm, F, restrictedVelocity, α,
            BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using
            norm_canonicalVelocity_sub_le hq (h1 i) (hqp i) (x : Plane) (y : Plane)
        _ ≤ holderConstant q * M * dist x y ^ α := by
          rw [Subtype.dist_eq, dist_eq_norm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hqM (holderConstant_pos hq).le)
            (Real.rpow_nonneg (norm_nonneg _) _)

/-- Every sequence with the same finite vorticity norm bound has an
actually uniformly convergent subsequence on each chosen compact spatial set. -/
theorem exists_uniform_subsequence {q M : ℝ} (hq : 2 < q)
    (K : Set Plane) [CompactSpace K] (ω : ℕ → Plane → ℝ)
    (h1 : ∀ n, MemLp (ω n) 1 volume)
    (hqp : ∀ n, MemLp (ω n) (ENNReal.ofReal q) volume)
    (hM : ∀ n, (eLpNorm (ω n) 1 volume).toReal +
      (eLpNorm (ω n) (ENNReal.ofReal q) volume).toReal ≤ M) :
    ∃ u : K →ᵇ Plane, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun n (x : K) => canonicalVelocity (ω (φ n)) x) u atTop := by
  obtain ⟨u, _, φ, hφ, hu⟩ :=
    (isCompact_closure_range hq K ω h1 hqp hM).tendsto_subseq
      (fun n => subset_closure (mem_range_self n))
  exact ⟨u, φ, hφ, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hu⟩

end EulerLean.Euler.CanonicalSpatialCompactness

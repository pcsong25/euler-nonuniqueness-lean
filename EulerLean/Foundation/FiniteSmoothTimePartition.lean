import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A finite genuine smooth time partition on a compact set

Primary smooth bumps subordinate to the actual time neighborhoods cover
the compact set. The finite ordered-product partition formula gives
global real C-infinity weights, with their true topological supports in
the assigned neighborhoods and sum one on an OPEN neighborhood of the
compact set. No differentiability of a moving spatial base is used.
-/

noncomputable section
namespace EulerLean.FiniteSmoothTimePartition

open Set Metric
open scoped Topology

theorem exists_partition {K : Set ℝ} (hK : IsCompact K) (I : K → Set ℝ)
    (hI : ∀ a, IsOpen (I a)) (haI : ∀ a, (a : ℝ) ∈ I a) :
    ∃ (s : Finset K) (χ : K → ℝ → ℝ) (U : Set ℝ),
      IsOpen U ∧ K ⊆ U ∧
      (∀ a ∈ s, ContDiff ℝ (⊤ : ℕ∞) (χ a) ∧ HasCompactSupport (χ a) ∧ tsupport (χ a) ⊆ I a) ∧
      (∀ a ∈ s, ∀ t, 0 ≤ χ a t) ∧ (∀ t ∈ U, ∑ a ∈ s, χ a t = 1) := by
  classical
  have hlocal (a : K) : ∃ δ : ℝ, 0 < δ ∧ ball (a : ℝ) δ ⊆ I a :=
    Metric.mem_nhds_iff.mp ((hI a).mem_nhds (haI a))
  choose δ hδ hsub using hlocal
  let b (a : K) : ContDiffBump (a : ℝ) :=
    { rIn := δ a / 4
      rOut := δ a / 2
      rIn_pos := div_pos (hδ a) (by norm_num)
      rIn_lt_rOut := by linarith [hδ a] }
  have hcover : K ⊆ ⋃ a : K, ball (a : ℝ) (δ a / 4) := by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (div_pos (hδ ⟨t, ht⟩) (by norm_num))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun a : K => ball (a : ℝ) (δ a / 4))
    (fun _ => isOpen_ball) hcover
  let U := ⋃ a ∈ s, ball (a : ℝ) (δ a / 4)
  let χ : K → ℝ → ℝ := fun a t => b a t * ∏ j ∈ s with j < a, (1 - b j t)
  have hχ (a : K) : ContDiff ℝ (⊤ : ℕ∞) (χ a) :=
    (b a).contDiff.mul (contDiff_prod fun j _ => contDiff_const.sub (b j).contDiff)
  have hbSupp (a : K) : tsupport (b a) ⊆ I a := by
    intro t ht
    have hdist : dist t (a : ℝ) ≤ δ a / 2 := by
      simpa only [(b a).tsupport_eq, b, mem_closedBall] using ht
    exact hsub a (hdist.trans_lt (by linarith [hδ a]))
  refine ⟨s, χ, U, isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_ball)), hs,
    fun a _ => ⟨hχ a, (b a).hasCompactSupport.mul_right,
      tsupport_mul_subset_left.trans (hbSupp a)⟩, ?_, ?_⟩
  · intro a _ t
    exact mul_nonneg (b a).nonneg (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (b j).le_one)
  · intro t ht
    obtain ⟨a, has, hta⟩ := mem_iUnion₂.mp ht
    have hone : b a t = 1 := (b a).one_of_mem_closedBall (ball_subset_closedBall hta)
    have hprod : (∏ j ∈ s, (1 - b j t)) = 0 :=
      Finset.prod_eq_zero has (by rw [hone, sub_self])
    have heq := Finset.prod_one_sub_ordered s (fun a => b a t)
    rw [hprod] at heq
    change (∑ a ∈ s, b a t * ∏ j ∈ s with j < a, (1 - b j t)) = 1
    linarith

end EulerLean.FiniteSmoothTimePartition

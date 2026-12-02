import EulerLean.Patch.HierarchyNormalizedRemoteSplit

/-! Exact finite common-observer split. No transport or analytic bound is supplied.
The lower-n sum keeps every middle source j<k<n and excludes only the receiver j. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyCommonObserverRemoteSplit
open Vortex SourceNormalizationJetsC1 HierarchyNormalizedRemoteSplit

def commonLower (q L : ℝ) (n j : ℕ) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (t : ℝ) (x : Plane) : Plane :=
  ∑ k ∈ (Finset.range n).erase j,
    HierarchyVelocitySplitting.configuration q L ε (fun k i => μ k i t) k x

theorem commonLower_eq_fin (q L : ℝ) (n j : ℕ) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (t : ℝ) (x : Plane) :
    commonLower q L n j ε μ t x =
      ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k : Fin n => (k : ℕ) ≠ j),
        HierarchyVelocitySplitting.configuration q L ε (fun k i => μ k i t) k x := by
  unfold commonLower
  rw [← Finset.filter_ne', Finset.sum_filter, Finset.sum_filter]
  exact (Fin.sum_univ_eq_sum_range
    (fun k => if k ≠ j then
      HierarchyVelocitySplitting.configuration q L ε (fun k i => μ k i t) k x else 0) n).symm

theorem physical_split (q L : ℝ) {j n N : ℕ} (hjn : j ≤ n) (hnN : n ≤ N)
    (ε : Fin 4 → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (t : ℝ) (x : Plane) :
    HierarchyExteriorFiniteGradient.field q L N j ε (fun k i => μ k i t) x =
      commonLower q L n j ε μ t x +
        (if j < n then HierarchyVelocitySplitting.configuration q L ε
          (fun k i => μ k i t) n x else 0) + upper q L N n ε μ t x := by
  by_cases hlt : j < n
  · let f := fun k => HierarchyVelocitySplitting.configuration q L ε (fun k i => μ k i t) k x
    have hErased := Finset.sum_erase_add (Finset.range n) f (Finset.mem_range.mpr hlt)
    have hLower : lower q L n ε μ t x = commonLower q L n j ε μ t x + f j :=
      hErased.symm
    have hTotal :
        HierarchyExteriorFiniteGradient.field q L N j ε (fun k i => μ k i t) x + f j =
          (lower q L n ε μ t x + upper q L N n ε μ t x) + f n := by
      calc
        _ = HierarchyVelocitySplitting.total q L N ε (fun k i => μ k i t) x :=
          (HierarchyVelocitySplitting.total_split q L (hjn.trans hnN) ε _ x).symm
        _ = _ := by
          rw [HierarchyVelocitySplitting.total_split q L hnN,
            HierarchyNormalizedRemoteSplit.physical_split q L hnN ε μ t x]
    apply add_right_cancel (b := f j)
    calc
      _ = (lower q L n ε μ t x + upper q L N n ε μ t x) + f n := hTotal
      _ = _ := by
        rw [hLower, if_pos hlt]
        ac_rfl
  · have heq : j = n := Nat.le_antisymm hjn (Nat.le_of_not_gt hlt)
    subst j
    simpa only [if_neg (lt_irrefl n), add_zero, commonLower, lower,
      Finset.erase_eq_of_notMem (by simp : n ∉ Finset.range n)] using
      HierarchyNormalizedRemoteSplit.physical_split q L hnN ε μ t x

theorem centered_split (q L tin τ d : ℝ) {j n N : ℕ} (hjn : j ≤ n) (hnN : n ≤ N)
    (ε : Fin 4 → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (s : ℝ) (m x : Plane) :
    centered tin τ d
        (fun t y => HierarchyExteriorFiniteGradient.field q L N j ε (fun k i => μ k i t) y) s m x =
      centered tin τ d (commonLower q L n j ε μ) s m x +
        (if j < n then centered tin τ d
          (fun t y => HierarchyVelocitySplitting.configuration q L ε (fun k i => μ k i t) n y)
          s m x else 0) + centered tin τ d (upper q L N n ε μ) s m x := by
  unfold centered
  dsimp only
  rw [physical_split q L hjn hnN, physical_split q L hjn hnN]
  by_cases hlt : j < n
  · simp only [if_pos hlt]
    rw [add_sub_add_comm, add_sub_add_comm, smul_add, smul_add]
  · simp only [if_neg hlt, add_zero]
    rw [add_sub_add_comm, smul_add]

end EulerLean.Patch.HierarchyCommonObserverRemoteSplit

import EulerLean.Scales.Hierarchy
import EulerLean.Vortex.SourceRigidResidual

/-!
# Exact mean-aligned positions in the original hierarchy

Source PDF48, the position relations preceding (5.13). The four-point
center is the existing literal UNSIGNED arithmetic mean. These identities
apply to arbitrary two labeled configurations, at any q,L and indices.
They neither prescribe densities nor assert a relative-error envelope.
No physical clock, phase, origin or velocity is changed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyAlignedPositions

/-- The existing unsigned mean, separately for each history and index. -/
def center (b:Fin 2→ℕ→Fin 4→Plane) (κ:Fin 2) (k:ℕ) : Plane :=
  Vortex.SourceRigidResidual.mean (b κ k)

/-- Literal dimensionless centered position y_{k,i}. -/
def normalizedPosition (q L:ℝ) (b:Fin 2→ℕ→Fin 4→Plane)
    (κ:Fin 2) (k:ℕ) (i:Fin 4) : Plane :=
  (Scales.d q L k)⁻¹ • (b κ k i-center b κ k)

/-- The common translation difference at the observed index n. -/
def centerDifference (b:Fin 2→ℕ→Fin 4→Plane) (n:ℕ) : Plane :=
  center b 0 n-center b 1 n

/-- The source's literal cDelta_{k,n}, divided by R_k. -/
def alignedCenterDifference (L:ℝ) (b:Fin 2→ℕ→Fin 4→Plane) (n k:ℕ) : Plane :=
  (Scales.R L k)⁻¹ • (centerDifference b k-centerDifference b n)

theorem position_difference (q L:ℝ) (b:Fin 2→ℕ→Fin 4→Plane)
    (n k:ℕ) (i:Fin 4) :
    b 0 k i-b 1 k i=centerDifference b n+
      Scales.R L k • alignedCenterDifference L b n k+
      Scales.d q L k • (normalizedPosition q L b 0 k i-normalizedPosition q L b 1 k i) := by
  simp only [alignedCenterDifference,normalizedPosition,smul_sub,smul_smul,
    mul_inv_cancel₀ (Scales.R_pos L k).ne',
    mul_inv_cancel₀ (Scales.d_pos q L k).ne',one_smul]
  have hCommon:centerDifference b n+(centerDifference b k-centerDifference b n)=
      centerDifference b k:=by
    rw [←add_sub_assoc,add_comm (centerDifference b n),add_sub_cancel_right]
  rw [hCommon,sub_sub_sub_comm]
  change b 0 k i-b 1 k i=centerDifference b k+
    ((b 0 k i-b 1 k i)-centerDifference b k)
  rw [←add_sub_assoc,add_comm (centerDifference b k),add_sub_cancel_right]

theorem aligned_self (L:ℝ) (b:Fin 2→ℕ→Fin 4→Plane) (n:ℕ) :
    alignedCenterDifference L b n n=0 := by
  simp only [alignedCenterDifference,sub_self,smul_zero]

theorem position_at_observed (q L:ℝ) (b:Fin 2→ℕ→Fin 4→Plane)
    (n:ℕ) (i:Fin 4) :
    b 0 n i-b 1 n i=centerDifference b n+
      Scales.d q L n • (normalizedPosition q L b 0 n i-normalizedPosition q L b 1 n i) := by
  simpa only [aligned_self,smul_zero,add_zero] using position_difference q L b n n i

theorem pair_difference (q L:ℝ) (b:Fin 2→ℕ→Fin 4→Plane)
    (n k j:ℕ) (i l:Fin 4) :
    (b 0 k i-b 1 k i)-(b 0 j l-b 1 j l)=
      (Scales.R L k • alignedCenterDifference L b n k+
        Scales.d q L k • (normalizedPosition q L b 0 k i-normalizedPosition q L b 1 k i))-
      (Scales.R L j • alignedCenterDifference L b n j+
        Scales.d q L j • (normalizedPosition q L b 0 j l-normalizedPosition q L b 1 j l)) := by
  rw [position_difference q L b n k i,position_difference q L b n j l,
    add_assoc,add_assoc,add_sub_add_left_eq_sub]

theorem norm_pair_difference (q L:ℝ) (b:Fin 2→ℕ→Fin 4→Plane)
    (n k j:ℕ) (i l:Fin 4) :
    ‖(b 0 k i-b 1 k i)-(b 0 j l-b 1 j l)‖≤
      Scales.R L k*‖alignedCenterDifference L b n k‖+
      Scales.R L j*‖alignedCenterDifference L b n j‖+
      Scales.d q L k*‖normalizedPosition q L b 0 k i-normalizedPosition q L b 1 k i‖+
      Scales.d q L j*‖normalizedPosition q L b 0 j l-normalizedPosition q L b 1 j l‖ := by
  rw [pair_difference]
  have h:‖(Scales.R L k • alignedCenterDifference L b n k+
        Scales.d q L k • (normalizedPosition q L b 0 k i-normalizedPosition q L b 1 k i))-
      (Scales.R L j • alignedCenterDifference L b n j+
        Scales.d q L j • (normalizedPosition q L b 0 j l-normalizedPosition q L b 1 j l))‖≤
      (‖Scales.R L k • alignedCenterDifference L b n k‖+
        ‖Scales.d q L k • (normalizedPosition q L b 0 k i-normalizedPosition q L b 1 k i)‖)+
      (‖Scales.R L j • alignedCenterDifference L b n j‖+
        ‖Scales.d q L j • (normalizedPosition q L b 0 j l-normalizedPosition q L b 1 j l)‖):=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
  simp only [norm_smul,Real.norm_of_nonneg (Scales.R_pos L k).le,
    Real.norm_of_nonneg (Scales.R_pos L j).le,
    Real.norm_of_nonneg (Scales.d_pos q L k).le,
    Real.norm_of_nonneg (Scales.d_pos q L j).le] at h
  exact h.trans_eq (by ac_rfl)

theorem nth_difference (q L:ℝ) (b:Fin 2→ℕ→Fin 4→Plane)
    (n k:ℕ) (i l:Fin 4) :
    (b 0 k i-b 1 k i)-(b 0 n l-b 1 n l)=
      Scales.R L k • alignedCenterDifference L b n k+
        Scales.d q L k • (normalizedPosition q L b 0 k i-normalizedPosition q L b 1 k i)-
        Scales.d q L n • (normalizedPosition q L b 0 n l-normalizedPosition q L b 1 n l) := by
  simpa only [aligned_self,smul_zero,zero_add] using pair_difference q L b n k n i l

theorem norm_nth_difference (q L:ℝ) (b:Fin 2→ℕ→Fin 4→Plane)
    (n k:ℕ) (i l:Fin 4) :
    ‖(b 0 k i-b 1 k i)-(b 0 n l-b 1 n l)‖≤
      Scales.R L k*‖alignedCenterDifference L b n k‖+
      Scales.d q L k*‖normalizedPosition q L b 0 k i-normalizedPosition q L b 1 k i‖+
      Scales.d q L n*‖normalizedPosition q L b 0 n l-normalizedPosition q L b 1 n l‖ := by
  simpa only [aligned_self,norm_zero,mul_zero,add_zero] using norm_pair_difference q L b n k n i l

end EulerLean.Patch.HierarchyAlignedPositions

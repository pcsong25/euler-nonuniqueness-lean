import EulerLean.Patch.HierarchyQuietSelectedLowerCoordinateC1

/-! Static rebasing of the SAME actual center differences. No graph, phase,
clock or selected family is reconstructed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyAlignedCenterRebase
open HierarchyAlignedPositions HierarchyQuietSelectedLowerCoordinateC1
open CorrectedEnergyStatic WeightedWienerSpace CircularMultiplier

theorem rebase (L:ℝ) (b:Fin 2→ℕ→Fin 4→Plane) (n j k:ℕ):
    alignedCenterDifference L b j k=alignedCenterDifference L b n k-
      (Scales.R L j/Scales.R L k) • alignedCenterDifference L b n j:=by
  have hRatio:(Scales.R L j/Scales.R L k)*(Scales.R L j)⁻¹=(Scales.R L k)⁻¹:=by
    field_simp [(Scales.R_pos L j).ne',(Scales.R_pos L k).ne']
  simp only [alignedCenterDifference]
  rw [smul_smul,hRatio,←smul_sub]
  congr 1
  abel

theorem radius_ratio_le_one {L:ℝ} (hL:0≤L) {k j:ℕ} (hkj:k≤j):
    Scales.R L j/Scales.R L k≤1:=by
  exact (div_le_one (Scales.R_pos L k)).mpr
    (StoppedHierarchySeparation.radius_antitone hL hkj)

theorem norm_rebase_le {L:ℝ} (hL:0≤L)
    (b:Fin 2→ℕ→Fin 4→Plane) (n:ℕ) {j k:ℕ} (hkj:k≤j):
    ‖alignedCenterDifference L b j k‖≤
      ‖alignedCenterDifference L b n k‖+‖alignedCenterDifference L b n j‖:=by
  rw [rebase L b n j k]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,Real.norm_of_nonneg
    (div_nonneg (Scales.R_pos L j).le (Scales.R_pos L k).le)]
  exact (mul_le_mul_of_nonneg_right (radius_ratio_le_one hL hkj) (norm_nonneg _)).trans_eq (one_mul _)

theorem norm_rebase_le_twice {L E:ℝ} (hL:0≤L)
    (b:Fin 2→ℕ→Fin 4→Plane) (n:ℕ) {j k:ℕ} (hkj:k≤j)
    (hk:‖alignedCenterDifference L b n k‖≤E)
    (hj:‖alignedCenterDifference L b n j‖≤E):
    ‖alignedCenterDifference L b j k‖≤2*E:=
  (norm_rebase_le hL b n hkj).trans ((add_le_add hk hj).trans_eq (by ring))

theorem center_le_coordinateMaximum {q L κ Λ:ℝ}
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) {n:ℕ}
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (t:ℝ) (k:Fin n):
    ‖alignedCenterDifference L (fun h j i=>center (μ h j i t)) n k‖≤
      coordinateMaximum q L κ Λ μ n Φ G t:=by
  let b:=fun h j i=>center (μ h j i t)
  let D:=fun (j:Fin n) i=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j i 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j i 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let f:=fun j:Fin n=>max (Real.toNNReal ‖alignedCenterDifference L b n j‖)
    (max (Real.toNNReal ‖actualParameters q L (μ 1) j (Φ j.castSucc 1) t-
      actualParameters q L (μ 0) j (Φ j.castSucc 0) t‖)
      ((Finset.univ:Finset (Fin 4)).sup (fun i=>Real.toNNReal (D j i))))
  have hSup:Real.toNNReal ‖alignedCenterDifference L b n k‖≤Finset.univ.sup f:=
    (le_max_left _ _).trans (Finset.le_sup (f:=f) (Finset.mem_univ k))
  exact (Real.le_coe_toNNReal _).trans (show
      ((Real.toNNReal ‖alignedCenterDifference L b n k‖):ℝ)≤
        ((Finset.univ.sup f:NNReal):ℝ) from NNReal.coe_le_coe.mpr hSup)

theorem norm_rebase_le_twice_coordinateMaximum {q L κ Λ:ℝ} (hL:0≤L)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) {n:ℕ}
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (t:ℝ) (k j:Fin n) (hkj:(k:ℕ)≤j):
    ‖alignedCenterDifference L (fun h l i=>center (μ h l i t)) j k‖≤
      2*coordinateMaximum q L κ Λ μ n Φ G t:=
  norm_rebase_le_twice hL (fun h l i=>center (μ h l i t)) n hkj
    (center_le_coordinateMaximum μ Φ G t k) (center_le_coordinateMaximum μ Φ G t j)

end EulerLean.Patch.HierarchyAlignedCenterRebase

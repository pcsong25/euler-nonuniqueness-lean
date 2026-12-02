import EulerLean.Patch.BootstrapStageNeighborhood
import EulerLean.Patch.BootstrapCoarserGraphIdentification
import EulerLean.Patch.ActualCoarseCoordinateContinuity

/-! Continuity of the actual stored-tag maximum from the intrinsic material
graph and continuous real chart coordinates on a closed physical interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapContinuousMaterialMaximum
open Set Euler Vortex Scales CorrectedEnergyStatic BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapRegimeComparison BootstrapCoarserGraphHistory WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1

theorem on_history {q L T κ:ℝ} {N n:ℕ} {hq:1<q} (h:Pair q L N hq) (h3:3≤q) (hT:T≤1)
    {hκ:0<κ} {K:Parameters} {Φ:Phases n} {G:Graphs n} (history:Data h hκ K n T G)
    (clock:∀j:Fin n,T/tau q L j≤K.τStar)
    (params:∀(j:Fin (n+1)) (m:Fin 2),ContinuousOn (actualParameters q L (tags h m) j (Φ j m)) (Icc (0:ℝ) T)):
    ContinuousOn (coordinateMaximum q L κ K.Λ (tags h) n Φ G) (Icc (0:ℝ) T):=by
  let μ:=tags h
  have c (m:Fin 2) (k:ℕ) (i:Fin 4):ContinuousOn (fun t=>center (μ m k i t)) (Icc (0:ℝ) T):=
    (BootstrapStageNeighborhood.center_continuous h h3 m k i).mono (Icc_subset_Icc le_rfl hT)
  have mean (m:Fin 2) (k:ℕ):ContinuousOn (fun t=>HierarchyAlignedPositions.center (fun m k i=>center (μ m k i t)) m k) (Icc (0:ℝ) T):=by
    simpa only [HierarchyAlignedPositions.center,SourceRigidResidual.mean,Vortex.centroid,Pi.add_apply] using
      ((((c m k 0).add (c m k 1)).add (c m k 2)).add (c m k 3)).div_const (4:Plane)
  have align (j:Fin n):ContinuousOn (fun t=>‖HierarchyAlignedPositions.alignedCenterDifference L
      (fun m k i=>center (μ m k i t)) n j‖) (Icc (0:ℝ) T):=
    (((mean 0 j).sub (mean 1 j)).sub ((mean 0 n).sub (mean 1 n))).const_smul ((R L j)⁻¹) |>.norm
  have hNN : ContinuousOn (fun t => (Finset.univ : Finset (Fin n)).sup (fun j =>
      max (Real.toNNReal ‖HierarchyAlignedPositions.alignedCenterDifference L (fun h k i => center (μ h k i t)) n j‖)
        (max (Real.toNNReal ‖actualParameters q L (μ 1) j (Φ j.castSucc 1) t-
          actualParameters q L (μ 0) j (Φ j.castSucc 0) t‖)
          ((Finset.univ : Finset (Fin 4)).sup (fun i => Real.toNNReal
            (wienerNorm (κ/2-K.Λ*(t/tau q L j)) 1 (coefficients (weight (κ/4) 1)
              (G j i 0 ((t/tau q L j)/(eta q L j)^2)-G j i 1 ((t/tau q L j)/(eta q L j)^2)))))))))
      (Icc (0:ℝ) T) := by
    apply ContinuousOn.finset_sup_apply
    intro j _
    apply (continuous_real_toNNReal.comp_continuousOn (align j)).sup
    apply (continuous_real_toNNReal.comp_continuousOn ((params j.castSucc 1).sub (params j.castSucc 0)).norm).sup
    apply ContinuousOn.finset_sup_apply
    intro i _
    exact continuous_real_toNNReal.comp_continuousOn (ActualCoarseCoordinateContinuity.graph_norm hκ (fun _=>N)
      (canonicalTags h) G history.1.1.1 clock j i)
  exact continuous_subtype_val.comp_continuousOn hNN

end EulerLean.Patch.BootstrapContinuousMaterialMaximum

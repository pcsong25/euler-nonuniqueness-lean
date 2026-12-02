import EulerLean.Patch.BootstrapOriginalAdjacentLine
import EulerLean.Patch.BootstrapOriginalLowerData

/-! The gap at original time zero used on p. 56 follows from the two prescribed
placements. Angles, centered shapes and the common physical translation may vary. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPrescribedAdjacentCenters
open Set Euler Vortex ConfigurationField Scales BootstrapFinitePair
variable {q L:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}

/-- In particular the two translated clusters may have unrelated initial orientations. -/
theorem of_placements (z:Plane) (Y:ℕ→Configuration)
    (hcenter:∀ j∈Finset.Icc n (n+1),(∑i:Fin 4,Y j i)=0)
    (hplace:∀ j∈Finset.Icc n (n+1),∀ i:Fin 4,
      h.initialCenters 1 j i=z+(R L j:Plane)+d q L j • Y j i) :
    BootstrapOriginalAdjacentLine.InitialGap h n := by
  have hm (j:ℕ) (hj:j∈Finset.Icc n (n+1)):(4:ℝ)⁻¹ • ∑i:Fin 4,h.initialCenters 1 j i=z+(R L j:Plane):=by
    simp_rw [hplace j hj]
    rw [Finset.sum_add_distrib,←Finset.smul_sum,hcenter j hj,smul_zero,add_zero]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    norm_num [Complex.real_smul]
    ring
  dsimp only [BootstrapOriginalAdjacentLine.InitialGap]
  rw [hm n (Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_succ _⟩),
    hm (n+1) (Finset.mem_Icc.mpr ⟨Nat.le_succ _,le_rfl⟩),add_sub_add_left_eq_sub]
  exact (Complex.ofReal_sub _ _).symm

/-- The arbitrary real lifts of the lower chart may differ at the adjacent levels. -/
theorem of_chart_placements (z:Plane) (u φ:ℕ→ℝ)
    (hplace:∀ j∈Finset.Icc n (n+1),∀ i:Fin 4,
      h.initialCenters 1 j i=z+(R L j:Plane)+d q L j • CenteredGeometry.configuration 1 (u j) 0 (φ j) 0 i) :
    BootstrapOriginalAdjacentLine.InitialGap h n := by
  refine of_placements z _ (fun j _=>?_) hplace
  exact CenteredGeometry.points_sum _ _ _

end EulerLean.Patch.BootstrapPrescribedAdjacentCenters

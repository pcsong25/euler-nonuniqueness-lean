import EulerLean.Patch.Definition41
import EulerLean.Patch.BootstrapFiniteMaterial

/-! The time-zero section schedule and outgoing matching in the common
bootstrap. The ordinary histories have identical disk centers. The only
outgoing level is the originally rotated finest configuration. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapInitialSections
open Set MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open HierarchySourceCurrentWeightedDefectC1
variable {q L : ℝ} {N : ℕ} {hq : 1 < q}

theorem tag_zero (h : Pair q L N hq) (mode : Fin 2) (n : ℕ) (i : Fin 4) :
    tags h mode n i 0 =ᵐ[volume] InitialClusterEnergy.translatedDensity (a q L n) (h.initialCenters mode n i) := by
  filter_upwards [(h.evolution mode).regularLagrangianFlow.trajectories,
    tag_transport h mode n i 0 (by simp)] with x hx he
  rw [hx.2.1] at he
  simpa only [TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg] using he

theorem centers_zero (h : Pair q L N hq) (mode : Fin 2) (n : ℕ) :
    centers h mode n 0 = h.initialCenters mode n := by
  funext i
  exact (integral_congr_ae ((tag_zero h mode n i).mono fun x hx => congrArg (fun w : ℝ => w • x) hx)).trans
    (InitialClusterEnergy.center_translatedDensity (a_pos q L n) _)

theorem lower_axes {h : Pair q L N hq} {B ψ : ℝ} {v : VortexState} (hp : Prepared h B v ψ)
    (h3 : 3 ≤ q) {n : ℕ} (hn : n < N) : axes q L n (tags h 1) 0 = axes q L n (tags h 0) 0 := by
  unfold axes
  congr 1
  funext i
  simp only [BootstrapFiniteSections.normalized_center h h3 _ _ _ (by simp : (0:ℝ) ∈ Icc 0 1)]
  change (d q L n)⁻¹ • centers h 1 n 0 i = (d q L n)⁻¹ • centers h 0 n 0 i
  rw [centers_zero,centers_zero,prepared_lower_centers hp hn]

theorem ordinary {h : Pair q L N hq} {B ψ hStar Rout : ℝ} {v : VortexState} (hp : Prepared h B v ψ)
    (h3 : 3 ≤ q) (hU : 0 < hStar) {n : ℕ} (hn : n < N) :
    positive q L N n 0 hStar Rout (tags h) = none ∧ outgoing q L N n 0 hStar Rout (tags h) = none := by
  have hD : MaterialCombinedGeometricStop.physicalDifference q L n (tags h) 0 = 0 := by
    simp only [MaterialCombinedGeometricStop.physicalDifference,unstable,lower_axes hp h3 hn,sub_self]
  have ho := ordinary_sections (q:=q) (L:=L) (H:=0) (hStar:=hStar) (Rout:=Rout) hn (tags h)
  have hpos : positive q L N n 0 hStar Rout (tags h) = none := by
    rw [ho.1]
    cases he : outgoing q L N (n+1) 0 hStar Rout (tags h) with
    | none => rfl
    | some te =>
      have ht := (section_mem (q:=q) (L:=L) (N:=N) (hStar:=hStar) (Rout:=Rout) (le_refl (0:ℝ))
        (tags h) (N-(n+1))).2 te (by simpa only [outgoing,if_pos (show n+1 ≤ N from hn)] using he)
      have hte : te=0 := le_antisymm ht.2 ht.1
      subst te
      apply first_eq_none.mpr
      intro t ht
      rw [le_antisymm ht.2 ht.1,hD]
      exact hU.ne
  simp [ho.2,hpos]

theorem top_physical {h : Pair q L N hq} {B ψ : ℝ} {v : VortexState} (hp : Prepared h B v ψ) :
    centers h 1 N 0 = fun i => (R L N : Plane)+d q L N • rotation (Circle.exp ψ) (centralState v.1 v.2 i) := by
  obtain ⟨p,hp⟩ := hp
  rw [centers_zero]
  funext i
  simpa [TriggeredHierarchyInitialData.centers] using (hp (Fin.last N) i).2

theorem top_centered {h : Pair q L N hq} {B ψ : ℝ} {v : VortexState} (hp : Prepared h B v ψ) :
    centered h 1 N 0 = RotationNormalization.rotateConfiguration (Circle.exp ψ) (centralState v.1 v.2) := by
  have hphys := top_physical hp
  have hm : Vortex.centroid (centers h 1 N 0 0) (centers h 1 N 0 1)
      (centers h 1 N 0 2) (centers h 1 N 0 3) = (R L N : Plane) := by
    simp only [hphys,Vortex.centroid,centralState_zero,centralState_one,centralState_two,centralState_three,
      map_neg,smul_neg]
    ring
  funext i
  unfold centered
  rw [hm,hphys,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ (d_pos q L N).ne',one_smul]
  rfl

theorem matched {h : Pair q L N hq} {C : Constants} {r : Reference} {ψ : ℝ}
    (hv : r.valid C) (hp : Prepared h C.BRef (r.orbit r.Ta) ψ) (h3 : 3 ≤ q) :
    Matched C r h 0 (fun _ => Circle.exp ψ) := by
  have hpos := hv.1.2.2.1
  refine ⟨top_centered hp,fun n hn t hit => ?_,fun n hn t hit => ?_⟩
  · rw [(ordinary hp h3 hpos hn).1] at hit
    contradiction
  · rcases lt_or_eq_of_le hn with hlt | rfl
    · rw [(ordinary hp h3 hpos hlt).2] at hit
      contradiction
    · have ho := (top_pair (q:=q) (L:=L) (H:=0) (hStar:=C.hStar) (Rout:=C.Rout)
        n (tags h) (le_refl (0:ℝ))).2.1
      have ht := Option.some.inj (hit.symm.trans ho)
      subst t
      have hlen : C.ε₀ < min ‖GeneralPairs.d₁ (r.config r.Ta)‖ ‖GeneralPairs.d₂ (r.config r.Ta)‖/8 := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hcone⟩ := hv
        exact hcone.2.2.2.2.2.2
      have hd := d_pos q L n
      dsimp only
      rw [top_physical hp]
      simp only [GeneralPairs.d₁,GeneralPairs.d₂,add_sub_add_left_eq_sub,←smul_sub,←map_sub,norm_smul,
        Real.norm_of_nonneg hd.le,LinearIsometryEquiv.norm_map,←mul_min_of_nonneg _ _ hd.le]
      convert hlen using 1
      unfold GeneralPairs.d₁ GeneralPairs.d₂ Reference.config
      field_simp

end EulerLean.Patch.BootstrapInitialSections

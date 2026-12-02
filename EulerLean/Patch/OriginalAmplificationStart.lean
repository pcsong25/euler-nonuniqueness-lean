import EulerLean.Patch.OriginalAmplificationState

/-! The single rotation of the finest quartet initializes the finite
descent. All lower disks agree exactly at physical zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalAmplificationStart
open Set Euler Vortex Scales ReceiverShootingPhaseInterval CorrectedEnergyStatic
open OriginalDonorHistoryWindow OriginalDescendingPositiveSection OriginalFixedOrdinaryArcFamily
open MaterialGeometricFirstExit MaterialCombinedGeometricStop MaterialReceiverSectionPhase
open OriginalReceiverStoppedCharts OriginalFirstReceiverCrossing OriginalSectionTimeContinuity
open OriginalMaterialDonorQuery OriginalPhysicalPhaseRestriction StoppedWeightedReceiverCrossing
open SourceNormalizationJetsC1 OriginalAmplificationState HierarchyQuietSelectedTriggeredInitializationC1

theorem start {s : Settings} {n : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s (n+1) hq₀)
    (hh : 0<s.hStar) (hTarget : 0≤s.target) (hCover : 0≤s.P.Ccover) (hap : s.ap≤1/2)
    (hMatch : LowerMatchingData s.q s.L s.B (n+1) f.p s.u f.quiet f.triggered) {Rp Cp Cg : ℝ}
    (hRp : Rp≤s.ap/64) (hTop : OriginalMixedTopPastCoverage.OnFamily s.q s.L s.B s.δ s.rn s.ap Rp Cp Cg s.K
      (n+1) f.p s.u f.triggered)
    (φ : ℝ→ℝ) (hφ : QuietLift s.q s.L n (QuietHierarchyInitialCarrier.tag f.quiet f.p) φ) :
    let shoot := fun x:ℝ=>x-φ 0-Real.pi/4
    let V := schedule lambda (s.ent 0) cw s.hStar*(1+ell s.q s.L n)
    (∀ x∈Icc psiMinus psiPlus,relative (f.tags (shoot x) 1) n 0 (shoot x) φ=x ∧
      Section s.q s.L s.δ s.rn s.c s.C s.Cfr s.sEnt s.Λ 0 (s.ent 0) V (shoot x) 0 (s.tol 0) (s.Cz 0) (s.Mr 0)
        (s.A 0) (2*s.A 0) s.hStar s.bound s.rateBound (n+1) n (f.vorticities (shoot x)) (f.tags (shoot x))
        (f.initialTags (shoot x)) s.u φ ∧
      Past s.q s.L s.δ s.rn s.ap s.C s.hStar 0 (s.ent 0) V s.P.Tplus s.Cs (n+1) n (f.vorticities (shoot x))
        (f.tags (shoot x)) (f.initialTags (shoot x))) →
    ∃ J : Frame,State f shoot n J := by
  dsimp only
  intro hFirst
  let shoot := fun x:ℝ=>x-φ 0-Real.pi/4
  let v := fun x:ℝ=>fun _ : ℕ=>(⟨0,0,0,0,Rp,Cp,Cg,0,Circle.exp (shoot x)⟩:Donor)
  let J : Frame := ⟨psiMinus,psiPlus,0,id,shoot,φ,v⟩
  have hZero (x:ℝ) (m:ℕ) : exitTime s.q s.L m (v x m)=0 := by simp only [exitTime,v,time,mul_zero,add_zero]
  refine ⟨J,le_rfl,le_rfl,initial,hφ,Or.inl (fun x _=>hZero x n),?_⟩
  intro x hx
  have hTopRow := OriginalDonorHistoryConstruction.top hRp hap hCover f.p s.u hTop (shoot x)
  have hHist : histories f n (shoot x) (v x) := by
    intro m hnm hm
    have hmn : m=n := by omega
    subst m
    exact ⟨hTopRow,le_rfl⟩
  have hD := OriginalInitialSectionHistory.initial_difference f.p s.u f.quiet f.triggered hMatch (shoot x)
    (⟨n,by omega⟩:Fin ((n+1)+1)) (Nat.lt_succ_self n)
  obtain ⟨hRel,hSec,hPast⟩ := hFirst x hx
  have hCost : (0:ℝ)≤s.Cs*OriginalSectionSchedule.duration s.q s.L (n+1) (n+1) := by rw [OriginalSectionSchedule.top,mul_zero]
  change _ ∧ _ ∧ _ ∧ _ ∧ histories f n (shoot x) (v x) ∧ 0≤exitTime s.q s.L n (v x n) ∧ _
  simp only [J,Settings.deadline,kind,if_pos,hZero,id_eq]
  refine ⟨hRel.symm,rfl,le_rfl,hTarget,hHist,le_rfl,hCost,?_,hSec,hPast⟩
  intro t ht
  have heq : t=0 := le_antisymm ht.2 ht.1
  subst t
  change |physicalDifference s.q s.L n (f.tags (shoot x)) 0|≤s.hStar/2
  change physicalDifference s.q s.L n (f.tags (shoot x)) 0=0 at hD
  rw [hD,abs_zero]
  exact (half_pos hh).le

end EulerLean.Patch.OriginalAmplificationStart

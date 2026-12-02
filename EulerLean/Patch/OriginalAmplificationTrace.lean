import EulerLean.Patch.OriginalAmplificationState

/-! Select one member of the original parameter family and retain its
entire sequence of signed sections. All intervals use the same real
coordinate, so every older material estimate still applies to this member. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalAmplificationTrace
open Set Euler Vortex Scales OriginalAmplificationState ReceiverShootingPhaseInterval
open OriginalSectionTimeContinuity OriginalMaterialDonorQuery MaterialGeometricFirstExit
open MaterialCombinedGeometricStop SourceNormalizationJetsC1

def Retained {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (shoot : ℝ→ℝ) (r : ℕ) (x : ℝ) : Prop :=
  ∀ j≤r,∃ J : Frame,x∈Icc J.left J.right ∧ State f shoot j J

/-- Finite descent keeps every section on the final, original shot. -/
theorem retain {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (shoot : ℝ→ℝ) (r : ℕ) (J : Frame) (hStart : State f shoot r J)
    (hStep : ∀ k<r,∀ J : Frame,State f shoot (k+1) J →
      ∃ J' : Frame,J.left≤J'.left ∧ J'.right≤J.right ∧ State f shoot k J') :
    ∃ x∈Icc J.left J.right,Retained f shoot r x := by
  induction r generalizing J with
  | zero =>
    have hx : J.left∈Icc J.left J.right := left_mem_Icc.mpr hStart.2.2.1.1.le
    refine ⟨J.left,hx,?_⟩
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact ⟨J,hx,hStart⟩
  | succ k ih =>
    obtain ⟨J',ha,hb,hLower⟩ := hStep k (Nat.lt_succ_self k) J hStart
    obtain ⟨x,hx,hTrace⟩ := ih J' hLower (fun i hi=>hStep i (Nat.lt_succ_of_lt hi))
    have hxJ : x∈Icc J.left J.right := ⟨ha.trans hx.1,hx.2.trans hb⟩
    refine ⟨x,hxJ,?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with he|hlt
    · exact ⟨J,hxJ,he ▸ hStart⟩
    · exact hTrace j (Nat.le_of_lt_succ hlt)

/-- The terminal gap occurs on the same shot retained at every level. -/
theorem terminal_at {s : Settings} {N r : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (shoot : ℝ→ℝ) {x : ℝ} (hTrace : Retained f shoot r x)
    (hArc : 0≤s.P.Tplus) (hSch : s.Cs*OriginalSectionSchedule.duration s.q s.L 0 N<1/4) :
    let D := physicalDifference s.q s.L 0 (f.tags (shoot x))
    let t := firstTime D s.hStar
    x∈Icc psiMinus psiPlus ∧ t∈Ioo (0:ℝ) (1/4) ∧ D t=s.hStar ∧
      (∀ z∈Ico (0:ℝ) t,|D z|<s.hStar) ∧
      region s.q s.L s.δ s.rn s.C 0 (f.vorticities (shoot x) 1) (f.tags (shoot x) 1)
        (f.initialTags (shoot x)) Strict t := by
  obtain ⟨J,hx,hLeft,hRight,_,_,_,hAt⟩ := hTrace 0 (Nat.zero_le r)
  obtain ⟨_,_,_,_,_,_,_,_,_,hPast⟩ := hAt x hx
  obtain ⟨_,_,hT,hSchedule,hD,hBefore,_,hStrict,_⟩ := hPast
  exact ⟨⟨hLeft.trans hx.1,hx.2.trans hRight⟩,⟨hT.1,
    (le_add_of_nonneg_right (mul_nonneg (tau_pos s.q s.L 0).le hArc)).trans_lt (hSchedule.trans_lt hSch)⟩,
    hD,hBefore,hStrict⟩

end EulerLean.Patch.OriginalAmplificationTrace

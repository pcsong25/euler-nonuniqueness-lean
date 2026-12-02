import EulerLean.Patch.OriginalAmplificationState
import EulerLean.Patch.OriginalMeasuredPhaseInputs

/-! Restrict the original angle interval by the measured physical
phase laws, insert the same donor, and prove the next signed crossing. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalAmplificationAdvance
open Set Filter Euler Vortex Scales ReceiverShootingPhaseInterval CorrectedEnergyStatic
open OriginalDonorHistoryWindow OriginalDescendingPositiveSection OriginalFixedOrdinaryArcFamily
open MaterialGeometricFirstExit MaterialCombinedGeometricStop MaterialReceiverSectionPhase
open OriginalReceiverStoppedCharts OriginalFirstReceiverCrossing OriginalSectionTimeContinuity
open OriginalMaterialDonorQuery OriginalPhysicalPhaseRestriction StoppedWeightedReceiverCrossing
open SourceNormalizationJetsC1 OriginalAmplificationState OriginalDescendingReceiverEntry
open HierarchyQuietSelectedTriggeredInitializationC1
open scoped Topology

def atScale (s : Settings) (L : ℝ) : Settings := {s with L:=L}

theorem atScale_self (s : Settings) : atScale s s.L=s := rfl

/-- The original measured donor and the two source laws on the still
unrestricted previous interval. No crossing at the lower index is included. -/
def Measured {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀) (shoot : ℝ→ℝ)
    (k : ℕ) (J : Frame) (w : ℝ→Donor) (θ φ next : ℝ→ℝ) (T₀ A₀ : ℝ) : Prop :=
  let n := k+1
  let ti := fun x=>exitTime s.q s.L n (J.donors x n)
  let tOut := fun x=>exitTime s.q s.L k (w x)
  let μ := fun x=>f.tags (shoot x)
  let Ω := fun x=>f.vorticities (shoot x)
  let μ₀ := fun x=>f.initialTags (shoot x)
  ContinuousOn next (Icc J.left J.right) ∧ QuietLift s.q s.L k (QuietHierarchyInitialCarrier.tag f.quiet f.p) φ ∧
  ∀ x∈Icc J.left J.right,
    (w x).Rpair=s.P.Rpair ∧ (w x).Cpair=s.P.Cpair ∧ (w x).Cgrowth=s.P.Cgrowth ∧ (w x).Cgeometry=s.P.Cgeometry ∧
    (w x).rotation=Circle.exp (θ x) ∧ 0≤(w x).ζ ∧ (w x).ζ+(eta s.q s.L n)^2≤s.target ∧
    History s.q s.L s.δ s.rn s.ap s.K s.P.Ccover N k (w x) (Ω x 1) (μ x 1) (μ₀ x) s.u ∧
    ti x≤tOut x ∧ 0<tOut x ∧ tOut x≤s.Cs*OriginalSectionSchedule.duration s.q s.L n N ∧
    Entry s.q s.L s.δ s.rn s.ap s.C s.hStar (tOut x) N k (Ω x) (μ x) (μ₀ x) ∧
    next x=relative (μ x 1) k (tOut x) (θ x) φ ∧
    Timing s.q s.L T₀ n J.phase ti tOut x ∧ Direction s.q s.L A₀ k next tOut x

theorem eventually_advance (b : Settings) (hq : 3≤b.q) (hδ : 0<b.δ) (hδ₁ : b.δ≤1/64)
    (hrn : 0<b.rn) (hr : b.rn≤b.ap/64) (hap : 0<b.ap) (hap₁ : b.ap≤1/2)
    (hCg : 1≤b.P.Cgrowth) (hArc : 0≤b.P.Tplus) (hh : 0<b.hStar)
    (he₀ : 0≤b.ent 0) (he₁ : 0≤b.ent 1) (hRp : 0<b.P.Rpair) (hRrn : b.P.Rpair<3*b.rn/4)
    (hRap : b.P.Rpair≤b.ap/64) (hTarget : b.target≤min 1 (OutgoingPairGrowthGuardSmall.allowance b.P.Cgrowth))
    (hZ : b.target≤mStar/(32*b.Cz 1)) (hTol : b.tol 1≤mStar/(32*(1+2*b.A 1))) :
    ∀ᶠ L : ℝ in atTop,let s := atScale b L
    ∀ {N k : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀) (shoot : ℝ→ℝ),k+1<N →
    (∀ j : ℕ,s.B*ReferenceBox.width s.q L j<1/16) →
    QuietData s.q L s.B s.δ s.rn s.C N f.quiet f.p → TriggeredHierarchyEulerParameterFamily.TagData f.p (s.u 0) f.triggered →
    SelectedMaterialOrdinaryGeometry.OnFamily s.q L s.B s.K s.ap s.δ s.rn s.C s.Λ s.P.Cpair s.P.Cgrowth s.P.Cgeometry s.P.Ccover
      s.Cs s.c s.Cfr s.sEnt s.bound s.rateBound (s.Cz 1) (s.Mr 1) (s.ent 1) (s.A 1) (2*s.A 1) s.hStar (s.tol 1) N f.p s.u f.quiet f.triggered →
    s.Cs*OriginalSectionSchedule.duration s.q s.L k N<1 →
    ∀ (J : Frame),State f shoot (k+1) J → ∀ (w : ℝ→Donor) (θ φ next : ℝ→ℝ) (T₀ A₀ : ℝ),
    Measured f shoot k J w θ φ next T₀ A₀ →
    ∃ J' : Frame,J.left≤J'.left ∧ J'.right≤J.right ∧ State f shoot k J' := by
  filter_upwards [eventually_ge_atTop (0:ℝ),
    OriginalDescendingPositiveSection.eventually_on_phase (B:=b.B) hq hδ hδ₁ hrn hr hap hap₁ hCg hArc hh b.ent he₀ he₁ b.u] with L hL hRun
  let s := atScale b L
  dsimp only
  intro N k hq₀ f shoot hk hWidth hQ hTag hOrd hQuarter J hState w θ φ next T₀ A₀ hMeasured
  obtain ⟨hLeft,hRight,hWin,_,hPreviousLaw,hOld⟩ := hState
  obtain ⟨hn,hφ,hData⟩ := hMeasured
  let oldTime := fun x=>exitTime s.q L (k+1) (J.donors x (k+1))
  let newTime := fun x=>exitTime s.q L k (w x)
  have hLaws (x:ℝ) (hx:x∈Icc J.left J.right) :=
    (hData x hx).2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨a',b',m',ha',hb',hNext⟩ := from_measured hq hL J.phase next oldTime newTime hWin hn
    (fun x hx=>(hLaws x hx).1) (fun x hx=>(hLaws x hx).2) hPreviousLaw
  let v := fun x=>Function.update (J.donors x) k (w x)
  let J' : Frame := ⟨a',b',m',next,θ,φ,v⟩
  have hRow (x:ℝ) : v x k=w x := Function.update_self _ _ _
  have hSub : Icc a' b'⊆Icc J.left J.right := Icc_subset_Icc ha' hb'
  refine ⟨J',ha',hb',hLeft.trans ha',hb'.trans hRight,hNext,hφ,Or.inr ⟨A₀,?_⟩,?_⟩
  · intro x hx
    simpa only [J',hRow] using (hLaws x (hSub hx)).2
  · intro x hx
    have hx' := hSub hx
    obtain ⟨hRp',hCp',hCg',hGeo',hRot,hζ,hErr,hHist,hTime,hPos,hSchedule,hEntry,hPhase,_,_⟩ := hData x hx'
    have hAll := insert_history f k (shoot x) (J.donors x) (w x) (hOld x hx').2.2.2.2.1 hHist hTime
    have hPaid : (w x).ζ≤b.target := (le_add_of_nonneg_right (sq_nonneg _)).trans hErr
    have hAdmit := admits hNext hx
    rw [hPhase] at hAdmit
    have hk' : k<N := Nat.lt_trans (Nat.lt_succ_self k) hk
    let i : Fin (N+1) := ⟨k,Nat.lt_succ_of_le hk'.le⟩
    have hStep := hRun hWidth (C:=s.C) (K:=s.K) (Ccover:=s.P.Ccover) (c:=s.c) (Cfr:=s.Cfr)
      (sEnt:=s.sEnt) (Λ:=s.Λ) (bound:=s.bound) (rateBound:=s.rateBound) (Cz:=s.Cz 1) (Mr:=s.Mr 1)
      (A:=s.A 1) (Cboot:=2*s.A 1) (tol:=s.tol 1) f.p f.quiet f.triggered hQ hTag (shoot x) i (v x) (θ x) φ hk'
    dsimp only [i] at hStep
    rw [hRow] at hStep
    have hK := hStep hCg' (hRp' ▸ hRp) (hRp' ▸ hRrn) (hRp' ▸ hRap) hζ (hPaid.trans hZ)
      (hErr.trans hTarget) hTol (by rwa [hCp',hCg',hGeo']) (by
        intro m hkm hm
        have r := hAll m hkm hm
        refine ⟨r.1,?_⟩
        rw [←hRow x]
        exact r.2)
      hSchedule hQuarter hEntry hRot hφ hAdmit
    change _ ∧ _ ∧ _ ∧ _ ∧ histories f k (shoot x) (v x) ∧ _
    simp only [J',hRow,kind,if_neg hk.ne,Settings.deadline]
    exact ⟨hPhase,hRot,hζ,hPaid,hAll,hPos.le,hSchedule,hEntry.2.2.2.2.2,hK.1,hK.2⟩

end EulerLean.Patch.OriginalAmplificationAdvance

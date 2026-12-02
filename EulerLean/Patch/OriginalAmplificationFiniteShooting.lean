import EulerLean.Patch.OriginalAmplificationRelativeDirection
import EulerLean.Patch.OriginalAmplificationMeasuredTime
import EulerLean.Patch.OriginalAmplificationStart
import EulerLean.Patch.OriginalAmplificationCoreSupport
import EulerLean.Patch.OriginalAmplificationReference

/-! Starting with the actual first signed hit, descend to zero on
one original rotation. Uniform tolerances are chosen before the
hierarchy scale. All subsequent sections are conclusions of the induction. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalAmplificationFiniteShooting
open Set Filter Euler Vortex Scales CorrectedEnergyStatic ReceiverShootingPhaseInterval
open OriginalAmplificationState OriginalAmplificationAdvance OriginalAmplificationMeasuredArc
open OriginalFixedOrdinaryArcFamily OriginalReceiverStoppedCharts OriginalPhysicalPhaseRestriction
open OriginalMeasuredDirection OriginalAmplificationRelativeDirection OriginalAmplificationTrace
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialComparisonC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedAngularPatchC1 HierarchyQuietSelectedStableRateC1 HierarchyQuietSelectedScaledPhaseC1
open MaterialReceiverSectionPhase OriginalFirstReceiverCrossing SourceNormalizationJetsC1
open MaterialCombinedGeometricStop StoppedWeightedReceiverCrossing
open scoped Topology Interval

/-- These are the estimates supplied on the very same family by the
cofinal construction before the finite shooting starts. -/
def Data {s:Settings} {N:ℕ} {hq₀:1<s.q} (f:FiniteFamily s N hq₀)
    (Cb Cevt threshold arcTarget Rt Ct Gt:ℝ) : Prop :=
  QuietData s.q s.L s.B s.δ s.rn s.C N f.quiet f.p ∧
  TriggeredHierarchyEulerParameterFamily.TagData f.p (s.u 0) f.triggered ∧
  LowerMatchingData s.q s.L s.B N f.p s.u f.quiet f.triggered ∧
  InitialMeanData s.q s.L s.B N f.p s.u f.triggered ∧
  InitialComparisonData s.q s.L s.B N f.p s.u f.quiet f.triggered ∧
  SelectedCurrentConcentrationCapability s.q s.L s.B s.δ s.rn s.c s.C s.Cfr s.hStar s.sEnt N f.p s.u f.quiet f.triggered ∧
  QuietPatchBudgetData s.q s.L s.δ s.rn (2*s.C) N (f.quiet f.p).vorticity (QuietHierarchyInitialCarrier.tag f.quiet f.p) ∧
  QuietStableData s.q s.L (2*s.C) Cb N (QuietHierarchyInitialCarrier.tag f.quiet f.p) ∧
  QuietOffsetGrowthData s.q s.L Cevt N (QuietHierarchyInitialCarrier.tag f.quiet f.p) ∧
  SelectedMaterialOrdinaryGeometry.OnFamily s.q s.L s.B s.K s.ap s.δ s.rn s.C s.Λ s.P.Cpair s.P.Cgrowth s.P.Cgeometry s.P.Ccover
    s.Cs s.c s.Cfr s.sEnt s.bound s.rateBound (s.Cz 1) (s.Mr 1) (s.ent 1) (s.A 1) (2*s.A 1) s.hStar (s.tol 1) N f.p s.u f.quiet f.triggered ∧
  Ready s.q s.L s.B s.δ s.rn s.ap s.c s.C s.Cfr s.hStar s.sEnt s.K threshold arcTarget s.u s.P N f.quiet f.p f.triggered ∧
  OriginalMixedTopPastCoverage.OnFamily s.q s.L s.B s.δ s.rn s.ap Rt Ct Gt s.K N f.p s.u f.triggered

def Initial {s:Settings} {r:ℕ} {hq₀:1<s.q} (f:FiniteFamily s (r+1) hq₀) (φ:ℝ→ℝ) : Prop :=
  let shoot:=fun x:ℝ=>x-φ 0-Real.pi/4
  let V:=schedule lambda (s.ent 0) cw s.hStar*(1+ell s.q s.L r)
  QuietLift s.q s.L r (QuietHierarchyInitialCarrier.tag f.quiet f.p) φ ∧
  ∀ x∈Icc psiMinus psiPlus,let ψ:=shoot x
    relative (f.tags ψ 1) r 0 ψ φ=x ∧
    Section s.q s.L s.δ s.rn s.c s.C s.Cfr s.sEnt s.Λ 0 (s.ent 0) V ψ 0 (s.tol 0)
      (s.Cz 0) (s.Mr 0) (s.A 0) (2*s.A 0) s.hStar s.bound s.rateBound (r+1) r
      (f.vorticities ψ) (f.tags ψ) (f.initialTags ψ) s.u φ

def Selected {s:Settings} {r:ℕ} {hq₀:1<s.q} (f:FiniteFamily s (r+1) hq₀) (φ:ℝ→ℝ) (Ct x:ℝ) : Prop :=
  let shoot:=fun y:ℝ=>y-φ 0-Real.pi/4
  let ψ:=shoot x
  let H:=positiveTime f shoot 0 x
  let D:=physicalDifference s.q s.L 0 (f.tags ψ)
  let Csup:=max Ct (max s.C (max s.P.CArc s.P.Cpair))*(2:ℝ)^(2/5:ℝ)
  x∈Icc psiMinus psiPlus ∧ Retained f shoot r x ∧ H∈Ioo (0:ℝ) (1/4) ∧ D H=s.hStar ∧
  (∀t∈Ico (0:ℝ) H,|D t|<s.hStar) ∧
  (∀t∈Icc (0:ℝ) H,∀j≤r+1,∀i:Fin 4,OriginalTimewiseCoreSupport.CoreAt s.q s.L Csup j (f.tags ψ 1 j i t)) ∧
  OriginalAmplificationReference.Bounds s.q s.L s.δ 1 (r+1) (f.vorticities ψ 0) (f.tags ψ 0) ∧
  OriginalAmplificationReference.Bounds s.q s.L s.δ H (r+1) (f.vorticities ψ 1) (f.tags ψ 1)

theorem eventually_select (b:Settings) {a C₀ ε η Cb Cevt:ℝ}
    (hGeom:OriginalDonorScaleChoice.Admissible b.q b.rn b.ap b.δ)
    (hC:1≤b.C) (hc:b.c≤b.ap/4) (hEnt:0<b.sEnt) (hh:0<b.hStar) (hh₁:b.hStar≤1/32)
    (ha:a<0) (hC₀:0≤C₀) (hK:1024≤b.K)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData b.K a C₀ b.u)
    (hP:ReferenceData b.hStar b.K b.ap b.rn a b.u b.P)
    (hMode:∀i,1≤b.Cz i ∧ 0<b.Mr i ∧ 0<b.ent i ∧ 1≤b.A i) :
    ∃ tol:Fin 2→ℝ,(∀i,0<tol i ∧ tol i≤mStar/(32*(1+2*b.A i))) ∧
    ∃ admission>0,∃ arcTarget>0,∀ᶠ L:ℝ in atTop,
    let s:=atScale {b with tol:=tol,target:=admission} L
    ∀ {r:ℕ} {hq₀:1<s.q} (f:FiniteFamily s (r+1) hq₀) {Rt Ct Gt threshold:ℝ},
      Rt≤s.ap/64 → 0≤Ct →
      ∀ degrees:Finset ℕ,QuietNumericalData s.q L s.B ε s.δ s.rn η (2*s.C) degrees →
      (∀ j:ℕ,s.Cs*OriginalSectionSchedule.duration s.q L j (r+1)<1/4) →
      EntrySmall s.q L s.B s.C threshold →
      Data f Cb Cevt threshold arcTarget Rt Ct Gt → ∀φ,Initial f φ → ∃x,Selected f φ Ct x :=by
  have e (i:Fin 2):0≤b.ent i:=(hMode i).2.2.1.le
  have ca (i:Fin 2):0≤b.A i:=zero_le_one.trans (hMode i).2.2.2
  obtain ⟨σ,hσ,hσBudget,hClock⟩:=OriginalAmplificationMeasuredTime.eventually_on_state (ε:=ε) (η:=η)
    b hGeom hC hh hh₁ ha hC₀ hSource hP e ca (fun i=>(hMode i).2.1.le) (fun i=>(hMode i).1)
  let tol:=fun _:Fin 2=>σ
  let price:=fun i:Fin 2=>mStar/(1024*b.Cz i)
  have price_pos (i:Fin 2):0<price i:=div_pos (Real.exp_pos _) (mul_pos (by norm_num) (zero_lt_one.trans_le (hMode i).1))
  have hRef:=hP
  obtain ⟨_,_,hTa,_,hLong,_,_,hEnd,_,_,_,_,_,_,_,_,hRp₀,hRrn,hRap,hCp,hCg,_,_,_,_,hCover,_⟩:=hRef
  have hCov₀:0≤b.P.Ccover:=(by norm_num : (0:ℝ)≤2).trans hCover
  have hPlus:0≤b.P.Tplus:=(hTa.trans hLong).le
  let admission:=min (min 1 (OutgoingPairGrowthGuardSmall.allowance b.P.Cgrowth)) (min (price 0) (price 1))
  have hAdm:0<admission:=lt_min (lt_min zero_lt_one (OutgoingPairGrowthGuardSmall.exists_threshold hGeom.exponent hCg 0).1)
    (lt_min (price_pos 0) (price_pos 1))
  have hTo(i:Fin 2):admission≤price i:=by fin_cases i <;> exact (min_le_right _ _).trans (by first | exact min_le_left _ _ | exact min_le_right _ _)
  have hZ:admission≤mStar/(32*b.Cz 1):=(hTo 1).trans (div_le_div_of_nonneg_left (Real.exp_pos _).le
    (mul_pos (by norm_num) (zero_lt_one.trans_le (hMode 1).1)) (by linarith only [(hMode 1).1]))
  let b':={b with tol:=tol,target:=admission}
  obtain ⟨lim,hlim,hRelative⟩:=eventually_matched (Cb:=Cb) (Cevt:=Cevt) b' hGeom hC hh hh₁ (e 0) hP
  let arcTarget:=min (min σ lim) (min (1/32768) (admission/(1+432*(b.K+1))))
  have hTarget:0<arcTarget:=lt_min (lt_min hσ hlim) (lt_min (by norm_num) (div_pos hAdm (by linarith only [hK])))
  have hσ':arcTarget≤σ:=(min_le_left _ _).trans (min_le_left _ _)
  have hlim':arcTarget≤lim:=(min_le_left _ _).trans (min_le_right _ _)
  have hTiny:arcTarget≤1/32768:=(min_le_right _ _).trans (min_le_left _ _)
  have hPaid:arcTarget≤admission/(1+432*(b.K+1)):=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨tol,fun i=>⟨hσ,hσBudget i⟩,admission,hAdm,arcTarget,hTarget,?_⟩
  filter_upwards [hClock,hRelative,OriginalAmplificationMeasuredArc.eventually_family b' hGeom.exponent hGeom.macro_pos
    hGeom.macro_le hGeom.radius_pos hGeom.radius_le hGeom.separation_pos hGeom.separation_le hc hC (by linarith only [hK]) hh hEnt e hP,
    eventually_advance b' hGeom.exponent hGeom.macro_pos hGeom.macro_le hGeom.radius_pos hGeom.radius_le
      hGeom.separation_pos hGeom.separation_le hCg hPlus hh (e 0) (e 1) hRp₀ hRrn hRap (min_le_left _ _) hZ (hσBudget 1),
    OriginalInitialSectionHistory.eventually_past (B:=b.B) hGeom.exponent hGeom.macro_pos hGeom.macro_le
      hGeom.radius_pos hGeom.radius_le hGeom.separation_pos hGeom.separation_le b.ent (e 0) hPlus b.u] with L hClock hRel hArcs hAdvance hPast
  let s:=atScale b' L
  dsimp only
  intro r hq₀ f Rt Ct Gt threshold hRt hCt degrees hNum hSch hSmall hData φ hFirst
  obtain ⟨hQ,hTag,hLower,hMean,hComp,hConc,hBudget,hStable,hOffset,hOrd,hReady,hTop⟩:=hData
  let shoot:=fun x:ℝ=>x-φ 0-Real.pi/4
  have hShoot:Continuous shoot:=(continuous_id.sub continuous_const).sub continuous_const
  have hWidth:=hNum.2.2.2.2.2.2.2.2.2.1
  have hUnit (j:ℕ):s.Cs*OriginalSectionSchedule.duration s.q L j (r+1)<1:=(hSch j).trans (by norm_num)
  obtain ⟨J,hStart⟩:=OriginalAmplificationStart.start f hh hAdm.le hCov₀ hGeom.separation_le hLower
    hRt hTop φ hFirst.1 (by
      intro x hx
      obtain ⟨hr,hSec⟩:=hFirst.2 x hx
      exact ⟨hr,hSec,hPast hWidth f.p f.quiet f.triggered hTag hTop hRt (shoot x) φ r rfl (hUnit r) hSec⟩)
  have make (k:ℕ) (hk:k+1<r+1) (J:Frame) (hState:State f shoot (k+1) J):=
    hArcs f shoot hShoot hk degrees hNum hQ hTag hLower hConc hReady hSmall (hUnit _) J hState
  obtain ⟨x,_,hTrace⟩:=retain f shoot r J hStart (by
    intro k hk J hState
    have hk':k+1<r+1:=Nat.succ_lt_succ hk
    let ψ:=shoot ∘ parameter J.left J.right hState.2.2.1.1.le
    obtain ⟨sout,hArc⟩:=make k hk' J hState
    obtain ⟨φQ,θRef,hQuiet,hRef,hRelCont,hMatchPrice,hRep⟩:=hRel f hk' degrees hNum hQ hTag hLower hMean hComp
      hBudget hStable hOffset ψ sout hlim' (hUnit _).le hArc
    obtain ⟨θ,hθ,hShift,hAct,hHist⟩:=OriginalAmplificationActualDirection.on_arcs f ψ sout θRef
      hGeom.exponent hk'.le ha hK hSource hP hTag hTiny hPaid (hUnit _).le hArc hRef hRep
    have hTime:=hClock tol admission arcTarget (fun _=>⟨hσ.le,le_rfl⟩) hTo hσ' f shoot hk' degrees hNum hQ hTag hLower J hState sout hArc
    obtain ⟨w,next,hMeasured,_⟩:=OriginalActualSectionTransfer.of_original_arcs f shoot J hState sout θRef θ φQ
      hArc hQuiet hRef hθ hRelCont hMatchPrice hShift hAct hHist hTime
    exact hAdvance f shoot hk' hWidth hQ hTag hOrd (hUnit _) J hState w θ φQ next _ _ hMeasured)
  obtain ⟨hx,ht,hD,hBefore,_⟩:=terminal_at f shoot hTrace hPlus (hSch 0)
  have hCore:=OriginalAmplificationCoreSupport.on_retained f shoot hTrace hGeom.exponent
    (L_pos_of_log_eight_le hNum.1).le hGeom.radius_pos.le e (zero_le_one.trans hCp) hEnd.le hTag
    hCt hRt hGeom.separation_le hCov₀ hTop make
  have hRefs:=OriginalAmplificationReference.both f hGeom.exponent hNum.1 hNum.2.1 hGeom.macro_pos.le
    hGeom.macro_le (ht.2.le.trans (by norm_num)) hQ hTag (OriginalRetainedSectionGeometry.tested_at_zero f shoot hTrace hGeom.radius_pos.le)
  exact ⟨x,hx,hTrace,ht,hD,hBefore,hCore,hRefs⟩

end EulerLean.Patch.OriginalAmplificationFiniteShooting

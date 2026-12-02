import EulerLean.Patch.OriginalReceiverMeasuredTime
import EulerLean.Patch.OriginalAmplificationMeasuredArc

/-! Actual measured clock on the original finite shooting State. Both
receiver modes share one allowance chosen before the hierarchy scale. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalAmplificationMeasuredTime
open Set Filter Euler Vortex Scales ReceiverShootingPhaseInterval
open OriginalAmplificationState OriginalAmplificationAdvance OriginalAmplificationMeasuredArc
open OriginalFixedOrdinaryArcFamily OriginalPhysicalPhaseRestriction
open OriginalFirstCompactArc OriginalMeasuredSectionContinuity OriginalSectionTimeContinuity
open MaterialCombinedGeometricStop SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1
open scoped Topology

/-- The physical (5.26) law on the SAME surviving State interval. The
actual arc target, both residual tolerances and cutoff follow one σ. -/
theorem eventually_on_state (b : Settings) {a C₀ ε η:ℝ}
    (hGeom:OriginalDonorScaleChoice.Admissible b.q b.rn b.ap b.δ)
    (hC:1≤b.C) (hh:0<b.hStar) (hhMax:b.hStar≤1/32)
    (ha:a<0) (hC₀:0≤C₀)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData b.K a C₀ b.u)
    (hP:ReferenceData b.hStar b.K b.ap b.rn a b.u b.P)
    (hEnt:∀i:Fin 2,0≤b.ent i) (hA:∀i:Fin 2,0≤b.A i)
    (hMr:∀i:Fin 2,0≤b.Mr i) (hCz:∀i:Fin 2,1≤b.Cz i) :
    ∃σ>0,(∀i,σ≤mStar/(32*(1+2*b.A i))) ∧
      ∀ᶠL:ℝ in atTop,∀(tol:Fin 2→ℝ)(target arcTarget:ℝ),
      (∀i,0≤tol i ∧ tol i≤σ)→(∀i,target≤mStar/(1024*b.Cz i))→arcTarget≤σ→
      let s:=atScale {b with tol:=tol,target:=target} L
      ∀{N k:ℕ}{hq₀:1<s.q}(f:FiniteFamily s N hq₀)(shoot:ℝ→ℝ),k+1<N→
      ∀(degrees:Finset ℕ),QuietNumericalData s.q L s.B ε s.δ s.rn η (2*s.C) degrees→
      QuietData s.q L s.B s.δ s.rn s.C N f.quiet f.p→
      TriggeredHierarchyEulerParameterFamily.TagData f.p (s.u 0) f.triggered→
      LowerMatchingData s.q L s.B N f.p s.u f.quiet f.triggered→
      ∀(J:Frame)(hState:State f shoot (k+1) J)(sout:ℝ→ℝ),
      let ψ:=shoot ∘ parameter J.left J.right hState.2.2.1.1.le
      ArcFamily f ψ k arcTarget sout→
      ∀x∈Icc J.left J.right,
        let n:=k+1
        let τ:=tau s.q L n
        let te:=fun y=>OriginalDonorHistoryWindow.exitTime s.q L n (J.donors y n)
        let tout:=fun y=>time (positiveTime f ψ n y) τ (sout y)
        Timing s.q L (ell s.q L n/lambda+
          (Real.log s.hStar-(∫v in (0:ℝ)..s.hStar,SourceSectionDelayPrimitive.sourceD v))/lambda+s.P.Ta)
          n J.phase te tout x :=by
  classical
  have hrn:b.rn≤1/16:=by linarith only [hGeom.radius_le,hGeom.separation_le]
  obtain ⟨_,_,hTa,_,hLong,_,hbTa,_,_,_,_,_,_,_,hCtime,hCstate,_⟩:=hP
  have hArc:0≤b.P.Tplus:=(hTa.trans hLong).le
  have hCs:0≤b.Cs:=OriginalReceiverSectionSchedule.coefficient_nonneg (hEnt 0) hArc
  have hEach (i:Fin 2):=OriginalReceiverMeasuredTime.for_shooting
    (B:=b.B) (ε:=ε) (η:=η) (δ:=b.δ) (rn:=b.rn) (C:=b.C) (A:=b.A i) (Mr:=b.Mr i)
    (hStar:=b.hStar) (C₀:=C₀) (Csched:=1+b.Cs) (ap:=b.ap) (Tplus:=b.P.Tplus)
    (Ta:=b.P.Ta) (b:=b.P.b) (δarc:=b.P.δarc) (cstar:=b.P.cstar)
    (CgeoArc:=b.P.Cgeometry) (CArc:=b.P.CArc) (Ctime:=b.P.Ctime) (Cstate:=b.P.Cstate)
    (Rp:=b.P.Rpair) (Cp:=b.P.Cpair) (Cgrow:=b.P.Cgrowth) (Cboot:=2*b.A i)
    hGeom.exponent hGeom.macro_pos hGeom.macro_le hGeom.radius_pos hrn hC
    (hA i) (hMr i) hh hC₀ hhMax hArc hCtime.le hCstate (mul_nonneg (by norm_num) (hA i))
  choose σ hσ hTolBudget hRun using hEach
  let allowance:=min (σ 0) (σ 1)
  have hAllowance:0<allowance:=lt_min (hσ 0) (hσ 1)
  have hLe (i:Fin 2):allowance≤σ i:=by
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine ⟨allowance,hAllowance,fun i=>(hLe i).trans (hTolBudget i),?_⟩
  filter_upwards [(Filter.eventually_all).2 hRun,
    OriginalMeasuredPhaseInputs.eventually_clock (hStar:=b.hStar) hGeom.exponent b.ent (hEnt 0) hArc,
    OriginalSectionSchedule.eventually_inside_unit hGeom.exponent hCs] with L hRun hClock hUnit
  intro tol target arcTarget hTol hTarget hArcTarget
  let s:=atScale {b with tol:=tol,target:=target} L
  dsimp only
  intro N k hq₀ f shoot hk degrees hNum hQuiet hTag hLower J hState sout hFamily x hx
  let n:=k+1
  let i:=kind N n
  let te:=OriginalDonorHistoryWindow.exitTime s.q L n (J.donors x n)
  let ψ:=shoot ∘ parameter J.left J.right hState.2.2.1.1.le
  have hWin:=hState.2.2.1
  obtain ⟨hRel,_,_,hζ,_,hte,hPrevious,hPre,hSection,_⟩:=hState.2.2.2.2.2 x hx
  have hNative:=hClock n N te hte hPrevious
  have hSchedule:=OriginalReceiverSectionSchedule.from_previous_section i
    hGeom.exponent hNum.1 hk (hEnt 0) hArc hPrevious (hUnit n N)
  obtain ⟨_,_,_,_,_,hArcAt,hSo,hRoot,_⟩:=hFamily.2.2.2.2 x
  have hArcSmall:=OriginalMeasuredPhaseInputs.arc_mono (hArcTarget.trans (hLe i)) hArcAt
  have hPhase:=admits hWin hx
  rw [hRel] at hPhase
  have hζPrice: (J.donors x n).ζ≤mStar/(1024*b.Cz i):=hζ.trans (hTarget i)
  have hSo0:0≤sout x:=((sub_pos.mpr hbTa).trans hSo.1).le
  have hSoIcc:sout x∈Icc (0:ℝ) (b.P.Ta+b.P.b):=⟨hSo0,hSo.2.le⟩
  have hArcOriginal:=hArcSmall
  simp only [Function.comp_apply,parameter_eq hState.2.2.1.1.le hx,positiveTime] at hArcOriginal
  obtain ⟨v,hv,hHit,sout',hsout',_,hUnique,hTime⟩:=
    (hRun i) degrees hNum hQuiet hTag hLower ha hSource (shoot x) k hk
      te (b.ent i) (s.deadline N n) (J.direction x) (J.donors x n).ζ (tol i) (b.Cz i)
      b.Λ b.bound b.rateBound b.c b.Cfr b.sEnt J.quietPhase
      hte (hEnt i) hSchedule.1.le hNative.1.le (hNative.2 i).1
      hPre hSection b.P.reference b.P.rotation hArcOriginal
      hζPrice (hCz i) (hTol i).1 ((hTol i).2.trans (hLe i)) hPhase
  have hRootOriginal:=hRoot
  simp only [Function.comp_apply,parameter_eq hState.2.2.1.1.le hx,positiveTime] at hRootOriginal
  have hSame:sout x=sout':=hUnique (sout x) hSoIcc hRootOriginal
  rw [←hSame] at hTime
  change |time (firstTime (physicalDifference s.q L n (f.tags (shoot x))) s.hStar)
      (tau s.q L n) (sout x)/tau s.q L n-
    (te/tau s.q L n+ell s.q L n/lambda+
      ((Real.log s.hStar-(∫v in (0:ℝ)..s.hStar,SourceSectionDelayPrimitive.sourceD v))/lambda+s.P.Ta)-
      Real.log (SignedCoefficient.H (MaterialReceiverSectionPhase.relative (f.tags (shoot x) 1)
        n te (J.direction x) J.quietPhase))/lambda)|<7/128 at hTime
  change Timing s.q L _ n J.phase _ _ x
  unfold Timing
  simp only [positiveTime,Function.comp_apply,parameter_eq hState.2.2.1.1.le hx]
  rw [hRel]
  refine le_of_eq_of_le ?_ hTime.le
  apply congrArg abs
  dsimp only [s,atScale,te,n]
  ring

end EulerLean.Patch.OriginalAmplificationMeasuredTime

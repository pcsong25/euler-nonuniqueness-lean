import EulerLean.Patch.CofinalMeasuredFirstReceiver
import EulerLean.Patch.OriginalAmplificationFiniteShooting

/-! One fixed scale and one original rotation per finite cutoff.
The analytic constants, time budgets and both source orbits are
fixed before requesting an arbitrarily large common hierarchy scale. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CofinalOriginalAmplification
open Set Filter Euler Vortex Scales CorrectedEnergyStatic ReceiverShootingPhaseInterval
open OriginalAmplificationState OriginalAmplificationAdvance OriginalAmplificationFiniteShooting
open OriginalFixedOrdinaryArcFamily HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedScaledPhaseC1
open scoped Topology

def Choices (q Cfr hStar c rn ap δ:ℝ) (b:Settings) : Prop :=
  b.q=q ∧ b.Cfr=Cfr ∧ b.hStar=hStar ∧ b.c=c ∧ b.rn=rn ∧ b.ap=ap ∧ b.δ=δ ∧
  1≤b.C ∧ b.B=HierarchyQuietUnstableFacesC1.referenceConstant (2*b.C) ∧
  0<b.sEnt ∧ 0<b.target ∧ 1024≤b.K ∧
  (∀i,1≤b.Cz i ∧ 0<b.Mr i ∧ 0<b.ent i ∧ 1≤b.A i) ∧
  ∃ a<0,∃ C₀>0,TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData b.K a C₀ b.u ∧
    ReferenceData b.hStar b.K b.ap b.rn a b.u b.P

def AtCutoff (b:Settings) (L Cb threshold arcTarget Rt Ct Gt:ℝ) (r:ℕ) (hq₀:1<b.q) : Prop :=
  let s:=atScale b L
  ∃ f:FiniteFamily s (r+1) hq₀,
    Data f Cb (eventConstant (2*s.C)) threshold arcTarget Rt Ct Gt ∧
    (∀ψ,Theorem12EvolutionConclusions (f.triggered ψ)) ∧
    ∃ φ:ℝ→ℝ,∃x:ℝ,Initial f φ ∧ Selected f φ Ct x

theorem exists_family {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr) (hh:0<hStar) (hh₁:hStar≤1/32)
    (hc:0<c) (hc₁:c≤ap/4) (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδ₁:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hap₁:ap≤1/2) (hr:rn≤ap/64) (degrees:Finset ℕ) (Lbase:ℝ) :
    ∃ b:Settings,Choices q Cfr hStar c rn ap δ b ∧
    ∃ η∈Ioo (0:ℝ) 1,∃ Cb≥(1:ℝ),∃Rt>0,∃Ct≥(1:ℝ),∃Gt≥(1:ℝ),∃arcTarget>0,∃threshold>0,
    ∃hq₀:1<b.q,∀ Lrequest:ℝ,∃ L≥max Lbase Lrequest,
      QuietNumericalData b.q L b.B ε b.δ b.rn η (2*b.C) degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData b.q L
        (HierarchySourceBudgetSmallC1.sourceAllowance b.Cfr 0 0 0 1 lambda) b.c b.δ b.rn b.C ∧
      (∀ j N:ℕ,b.Cs*OriginalSectionSchedule.duration b.q L j N<1/4) ∧
      ∀r:ℕ,AtCutoff b L Cb threshold arcTarget Rt Ct Gt r hq₀ :=by
  obtain ⟨CQ,hCQ,η,hη,_,_,_,_,_,_,_,_,K,_,a,ha,u,C₀,hC₀,hSource,hKscale,
    Λ,_,sEnt,hEnt,_,_,Cb,hCb,_,_,_,_,_,_,_,_,P,hRef,Gmix,hGmix,hRmix,
    bound,_,rateBound,_,Cz,Mr,ent,A,hMode,hFamily⟩:=
    CofinalMeasuredFirstReceiver.exists_family_with_quiet hq hCfr hh hh₁ hc hc₁ ε hε hδ hδ₁ hrn hap hap₁ hr degrees Lbase
  let B:=HierarchyQuietUnstableFacesC1.referenceConstant (2*CQ)
  let grp:=HierarchyOutgoingPairGroupedCostC1.exists_constants hrn hap hap₁ hr (by norm_num : (0:ℝ)≤2)
  let Ct:=grp.choose_spec.2.2.2.choose_spec.2.2.choose_spec.2.2.2.choose
  have hCt:1≤Ct:=grp.choose_spec.2.2.2.choose_spec.2.2.choose_spec.2.2.2.choose_spec.1
  let b:Settings:=⟨q,0,B,δ,rn,ap,c,CQ,Cfr,hStar,sEnt,K,Λ,bound,rateBound,0,P,u,ent,fun _=>0,Cz,Mr,A⟩
  have hGeom:OriginalDonorScaleChoice.Admissible q rn ap δ:=⟨hq,hrn,hap,hap₁,hr,hδ,hδ₁⟩
  have hK:=OriginalDonorScaleChoice.scattering_threshold_le B hGeom (hKscale hGeom)
  obtain ⟨tol,hTol,admission,hA,arcTarget,htarget,hRun⟩:=
    eventually_select (ε:=ε) (η:=η) (Cb:=Cb) (Cevt:=eventConstant (2*CQ)) b hGeom hCQ hc₁ hEnt hh hh₁
      ha hC₀.le hK hSource hRef hMode
  let b':={b with tol:=tol,target:=admission}
  obtain ⟨threshold,hThreshold,hPick⟩:=hFamily tol hTol arcTarget htarget
  have hq₀:1<q:=(by norm_num : (1:ℝ)<3).trans_le hq
  refine ⟨b',⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hCQ,rfl,hEnt,hA,hK,hMode,a,ha,C₀,hC₀,hSource,hRef⟩,
    η,hη,Cb,hCb,grp.choose,grp.choose_spec.1,Ct,hCt,Gmix,hGmix,arcTarget,htarget,threshold,hThreshold,hq₀,?_⟩
  obtain ⟨L₀,hLarge⟩:=eventually_atTop.1 hRun
  intro Lrequest
  obtain ⟨L,hL,hNum,hQuiet,_,_,_,hSch,hSmall,hAt⟩:=hPick (max Lrequest L₀)
  have hReq:= (le_max_right _ _).trans hL
  have hLater:L₀≤L:=(le_max_right _ _).trans hReq
  refine ⟨L,max_le ((le_max_left _ _).trans hL) ((le_max_left _ _).trans hReq),hNum,hQuiet,hSch,?_⟩
  intro r
  obtain ⟨eQ,p,hQ,eT,hTop,hLower,hMean,_,_,hComp,hConc,hStable,hOffset,hBudget,hOrd,hReady,hMixed,hFirst⟩:=hAt (r+1)
  let f:FiniteFamily (atScale b' L) (r+1) hq₀:=⟨eQ,p,eT⟩
  have hData:Data f Cb (eventConstant (2*CQ)) threshold arcTarget grp.choose Ct Gmix:=
    ⟨hQ,hTop.2.1,hLower,hMean,hComp,hConc,hBudget,hStable,hOffset,hOrd 1,hReady,hMixed⟩
  obtain ⟨φ,hφ,hSections,_⟩:=hFirst ⟨r,by omega⟩ rfl
  have hInit:Initial f φ:=⟨hφ,hSections⟩
  obtain ⟨x,hx⟩:=hLarge L hLater f hRmix (zero_le_one.trans hCt) degrees hNum (fun j=>hSch j (r+1)) hSmall hData φ hInit
  exact ⟨f,hData,hTop.1,φ,x,hInit,hx⟩

end EulerLean.Patch.CofinalOriginalAmplification

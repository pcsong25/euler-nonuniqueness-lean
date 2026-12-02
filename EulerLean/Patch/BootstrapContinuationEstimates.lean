import EulerLean.Patch.BootstrapJointRegimeParameters

/-! The numerical witnesses for joint continuation. Every estimate below
refers to the same prepared Euler pair, regime and measured donor option.
The only bundled data are the real constants chosen before the scale. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapContinuationEstimates
open Set Filter Euler Vortex Scales BootstrapRegimeGeometry BootstrapFinitePair Definition41 BootstrapSectionTimes
open BootstrapGrowthComparisonChoice BootstrapArcParametersAll BootstrapScatteringDirection BootstrapChartAllowanceUniform
open ReceiverRemainderLedger SourceNormalizationJetsC1
open scoped Topology

structure Costs where
  pairRadius : ℝ
  pairCap : ℝ
  pairGrowth : ℝ
  pairTarget : ℝ
  A : ℝ
  M : ℝ
  Z : ℝ
  timeError : ℝ
  fieldError : ℝ
  decay : ℝ
  ledger : ℝ
  window : ℝ

def comparisonConstants (C:Constants) (d:Costs) (cw Cw ent:ℝ):BootstrapRegimeComparison.Constants:=
  comparison C (κ:=1/4) (by norm_num) le_rfl cw Cw ent d.A

/-- Equalities with the prescribed chart and inequalities between the actual
selected numerical witnesses. -/
structure Fixed (C:Constants) (r:Reference) (d:Costs) (δloc hStar δstar ε₀ Kfloor:ℝ):Prop where
  location : C.δloc=δloc
  exitHeight : C.hStar=hStar
  chart : C.δstar=δstar
  inner : C.cstar=1/8
  coneLower : C.c₀=1/8
  accuracy : C.ε₀=ε₀
  arcTube : C.δarc≤1/128
  outer : max Kfloor (max 1024 (8192/ε₀))≤C.Kout
  cone : 4≤C.c₀*C.Kout
  coneUpper : C.C₀=32
  rotation : 1≤C.Crot
  chartArc : C.Crot≤C.Carc
  arcPair : C.Carc≤C.Cpair
  quiet : C.BRef=HierarchyQuietUnstableFacesC1.referenceConstant (2*C.Crot)
  stable : C.CV=1+|HierarchySourceStableBoundC1.stableConstant (2*C.Crot)|
  action : C.CA=1+|HierarchySourceActionIntegralC1.actionConstant (2*C.Crot)|
  offset : 512*(2*C.C₀*C.Kout+12+2*C.C₀)≤C.Cχ
  pair : 0<d.pairRadius ∧ 1≤d.pairCap ∧ d.pairCap≤C.Cpair ∧ 1≤d.pairGrowth ∧ 0<d.pairTarget
  growth : 1≤d.A ∧ 1≤d.M ∧ 0<d.Z ∧ 0<d.timeError ∧ 0<d.fieldError
  error : 0<d.decay ∧ d.decay≤1 ∧ 0<d.ledger
  flight : 0<d.window ∧ d.window<r.Ta ∧ r.Ta+d.window<C.Tplus

def sourceCap (C:Constants) (B:BootstrapRegimeComparison.Constants) (Cfr:ℝ):ℝ:=
  HierarchySourceBudgetSmallC1.sourceAllowance Cfr C.hStar B.sEnt B.Cw B.cw lambda

def Estimates {q L:ℝ} {N:ℕ} {hq:1<q} (C:Constants) (B:BootstrapRegimeComparison.Constants)
    (r:Reference) (d:Costs) (h:Pair q L N hq) (H Cfr Cevt tol:ℝ):Prop:=
  ArcOnRegime C r h H d.window tol ∧ Proposition44.PairOutput C r h H d.pairRadius d.pairCap d.pairGrowth (d.pairTarget/2) ∧
  BootstrapStrictComparisonSchedule.Bounds C B h H (BootstrapCommonGraphs.selected (κ:=1/4) (by norm_num) le_rfl).τStar ∧
  Outputs C B h H (sourceCap C B Cfr) ∧ Proposition45Parameters.conclusion (H:=H) C h ∧
  ∀n<N,∀te:ℝ,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
    ‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖<d.Z ∧
    Proposition56.OnPaths C B h r n H te d.A d.M d.Z d.decay Cevt d.ledger d.fieldError tol ∧
    Proposition51.Step C B h r n H te C.BRef d.A d.M d.Z d.timeError Cevt tol

theorem choose {cw Cw ent q δloc hStar δstar ε₀ Cfr:ℝ} (hcw:0<cw) (hCw:cw<Cw) (hent:0<ent)
    (supply:BootstrapScalarLeadingSupply.Holds cw Cw ent) (h3:3≤q)
    (hloc:0<δloc) (hlocMax:δloc<1/64) (hstar:0<hStar) (hu:2*hStar≤1/16)
    (hδ:0<δstar) (hδMax:δstar≤1/16) (hε:0<ε₀) (hεMax:ε₀≤1/16)
    (hfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr) (degrees:Finset ℕ) (Kfloor:ℝ):
    ∃(C:Constants) (r:Reference) (d:Costs),r.valid C ∧ Fixed C r d δloc hStar δstar ε₀ Kfloor ∧
    let B:=comparisonConstants C d cw Cw ent
    B.admissible ∧ ∀Cevt≥(1:ℝ),
      Tendsto (fun L:ℝ=>⨆n:ℕ,deltaAt q L d.decay Cevt d.ledger 2 (B.Csched*(1+ell q L n)) n) atTop (𝓝 0) ∧
      ∀tol>0,∀Lbase:ℝ,∃L≥Lbase,Real.log 8≤L ∧ BootstrapInitialRegime.Realized q L C B r ∧
      ∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {ψ:ℝ},Prepared h C.BRef (r.orbit r.Ta) ψ →
        BootstrapFiniteInitialAction.Bounds C h ∧ ∀H,Regime C B r h H → Estimates C B r d h H Cfr Cevt tol:=by
  obtain ⟨C,r,hr,hl,hs,hd,hcs,hc₀,he,ha,hK,hcone,hC₀,hrot,hArc,hRef,hV,hA,hχ,
      R,hR,P,hP,hRaw,hPair,G,hG,target,htarget,A,hAmp,M,hM,Z,hZ,T,hT,F,hF,hB,
      c,hc,hc1,J,hJ,w,hw,hwTa,hwEnd,scales⟩:=
    BootstrapJointRegimeParameters.on_leading hcw hCw hent supply h3 hloc hlocMax hstar hu hδ hδMax hε hεMax hfr degrees Kfloor
  let d:Costs:=⟨R,P,G,target,A,M,Z,T,F,c,J,w⟩
  refine ⟨C,r,d,hr,⟨hl,hs,hd,hcs,hc₀,he,ha,hK,hcone,hC₀,hrot,hArc,hPair,hRef,hV,hA,hχ,
    ⟨hR,hP,hRaw,hG,htarget⟩,⟨hAmp,hM,hZ,hT,hF⟩,⟨hc,hc1,hJ⟩,⟨hw,hwTa,hwEnd⟩⟩,hB,?_⟩
  intro Cevt hEvt
  obtain ⟨limit,work⟩:=scales Cevt hEvt
  refine ⟨limit,?_⟩
  intro tol htol Lbase
  obtain ⟨L,hL,hlog,init,action,rows⟩:=work tol htol Lbase
  refine ⟨L,hL,hlog,init,?_⟩
  intro N hq h ψ prep
  refine ⟨action prep,?_⟩
  intro H reg
  obtain ⟨arc,pair,clock,other⟩:=rows reg
  obtain ⟨small,field,steps⟩:=other ψ prep
  exact ⟨arc,pair,clock,by simpa only [sourceCap,comparisonConstants,comparison,hs] using small,field,steps⟩

end EulerLean.Patch.BootstrapContinuationEstimates

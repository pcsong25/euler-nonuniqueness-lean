import EulerLean.Patch.Proposition56
import EulerLean.Patch.Proposition44OnRegime
import EulerLean.Patch.BootstrapStrictComparisonSchedule
import EulerLean.Patch.BootstrapFiniteInitialAction

/-! The common scale in Proposition 4.6. The leading weights precede the
choice of the actual isolated orbit. Its arc and pair concentration constants
precede the auxiliary cap. All quantitative improvements apply to the same
original prefix and the same finite pair, at one scale for every cutoff. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapJointRegimeParameters
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales ClusterCorrectedTransport
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapChartAllowanceUniform BootstrapArcParametersAll BootstrapLeadingChartAllowance
open BootstrapReferenceParameters BootstrapScatteringDirection BootstrapGrowthComparisonChoice
open ReceiverRemainderLedger
open scoped Topology

/-- Parameters in the conclusion include the actual quiet box, outgoing section,
patch constants and the preselection of the single finite-cutoff-independent L. -/
theorem on_leading {cw Cw ent:ℝ} (hcw:0<cw) (hCw:cw<Cw) (hent:0<ent)
    (supply:BootstrapScalarLeadingSupply.Holds cw Cw ent):
    ∀{q δloc hStar δstar ε₀ Cfr:ℝ},3≤q →
    0<δloc → δloc<1/64 → 0<hStar → 2*hStar≤1/16 → 0<δstar → δstar≤1/16 → 0<ε₀ → ε₀≤1/16 →
    max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr → ∀(degrees:Finset ℕ) (Kfloor:ℝ),
    ∃(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C ∧ C.δloc=δloc ∧ C.hStar=hStar ∧ C.δstar=δstar ∧
    C.cstar=1/8 ∧ C.c₀=1/8 ∧ C.ε₀=ε₀ ∧ C.δarc≤1/128 ∧ max Kfloor (max 1024 (8192/ε₀))≤C.Kout ∧
    4≤C.c₀*C.Kout ∧ C.C₀=32 ∧ 1≤C.Crot ∧ C.Crot≤C.Carc ∧ C.BRef=HierarchyQuietUnstableFacesC1.referenceConstant (2*C.Crot) ∧
    C.CV=1+|HierarchySourceStableBoundC1.stableConstant (2*C.Crot)| ∧
    C.CA=1+|HierarchySourceActionIntegralC1.actionConstant (2*C.Crot)| ∧
    512*(2*C.C₀*C.Kout+12+2*C.C₀)≤C.Cχ ∧ ∃Rpair>0,∃CpRaw≥(1:ℝ),CpRaw≤C.Cpair ∧ C.Carc≤C.Cpair ∧ ∃Cgrow≥(1:ℝ),∃target>0,
    ∃A≥(1:ℝ),∃M≥(1:ℝ),∃Z>0,∃Ct>0,∃Cz>0,let B:=comparison C (κ:=1/4) (by norm_num) le_rfl cw Cw ent A
    let K:=BootstrapCommonGraphs.selected (κ:=1/4) (by norm_num) le_rfl
    B.admissible ∧ ∃c>0,c≤1 ∧ ∃Cled>0,∃w>0,w<r.Ta ∧ r.Ta+w<C.Tplus ∧ ∀Cevt≥(1:ℝ),
    Tendsto (fun L:ℝ=>⨆n:ℕ,deltaAt q L c Cevt Cled 2 (B.Csched*(1+ell q L n)) n) atTop (𝓝 0) ∧
    ∀accuracy>0,∀Lbase:ℝ,∃L≥Lbase,Real.log 8≤L ∧ BootstrapInitialRegime.Realized q L C B r ∧
    (∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {ψ:ℝ},Prepared h C.BRef (r.orbit r.Ta) ψ → BootstrapFiniteInitialAction.Bounds C h) ∧
    ∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ},Regime C B r h H →
      ArcOnRegime C r h H w accuracy ∧ Proposition44.PairOutput C r h H Rpair CpRaw Cgrow (target/2) ∧
      BootstrapStrictComparisonSchedule.Bounds C B h H K.τStar ∧
      ∀ψ:ℝ,Prepared h C.BRef (r.orbit r.Ta) ψ →
      let Ccap:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar ent Cw cw lambda
      Outputs C B h H Ccap ∧ Proposition45Parameters.conclusion (H:=H) C h ∧
      ∀n<N,∀te:ℝ,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
        ‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖<Z ∧
        Proposition56.OnPaths C B h r n H te A M Z c Cevt Cled Cz accuracy ∧
        Proposition51.Step C B h r n H te C.BRef A M Z Ct Cevt accuracy := by
  intro q δloc hStar δstar ε₀ Cfr h3 hd hdm hh hu hs hsm he hem hfr degrees Kfloor
  have hκ:(0:ℝ)<1/4:=by norm_num
  let lead:BootstrapRegimeComparison.Constants:=⟨cw,Cw,1,1,1,1/4,1,ent,1,1⟩
  have hLead:lead.admissible:=⟨hcw,hCw,zero_lt_one,zero_lt_one,zero_lt_one,hκ,le_rfl,zero_lt_one,hent,zero_lt_one,zero_lt_one⟩
  obtain ⟨Kout,hK,hfloor,δPair,_,_,_,r,δarc,Tplus,_,hArc,_,Ctech,htech,Carc,hMonotone,Rpair,hR,_,_,ηp,_,_,_,CpRaw,hCp,
      Cgrow,hCg,target,htar,hr,hCarc,hRaw,hcone,hoff,late⟩:=
    proposition_4_4_ordered h3 hd hdm hh hu hs hsm he hem lead hLead hfr degrees Kfloor
  let base:=constants δloc hStar δstar (1/8) δarc Kout Tplus ε₀ 1 1 1 1 1 1 1 1
  let cap:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar ent Cw cw lambda
  let χ:=max (BootstrapChartConcentration.analyticConstants base Ctech cap).Cχ (512*(2*base.C₀*base.Kout+12+2*base.C₀))
  let C:=laterConstants base Ctech cap Carc (max Carc CpRaw) χ
  have hstatic:r.valid C:=hr
  have hOut:1024≤C.Kout:=(le_max_left ..).trans hK
  obtain ⟨A,hA,M,hM,Z,hZ,Ct,hCt,Cz,hCz,hB,hcap,c,hc,hc1,Cled,hled,steps⟩:=
    Proposition56.on_leading hcw hCw hent supply hκ le_rfl h3 C r hstatic rfl hOut hu hsm hArc hcone
  let B:=comparison C hκ le_rfl cw Cw ent A
  obtain ⟨w,hw,hwT,hwE,scales⟩:=late B hB
  refine ⟨C,r,hstatic,rfl,rfl,rfl,rfl,rfl,rfl,hArc,max_le hfloor hK,hcone,rfl,htech,hMonotone,rfl,rfl,rfl,hoff,Rpair,hR,CpRaw,hCp,hRaw,hCarc,
    Cgrow,hCg,target,htar,A,hA,M,hM,Z,hZ,Ct,hCt,Cz,hCz,hB,c,hc,hc1,Cled,hled,w,hw,hwT,hwE,?_⟩
  intro Cevt hEvt
  obtain ⟨limits,estimates⟩:=steps Cevt hEvt
  refine ⟨limits,?_⟩
  intro accuracy ha Lbase
  have point:=BootstrapMeasuredOutgoingSection.at_outgoing h3 hstatic B hu hsm hArc hcone hOut hZ
  have clocks:=BootstrapStrictComparisonSchedule.eventually_on_regime hκ le_rfl h3 C r hstatic rfl hu hsm hArc hcone hcw hCw hent hA
  have actions:=BootstrapFiniteInitialAction.eventually_all h3 C hstatic.1 rfl htech rfl (r.orbit r.Ta)
  obtain ⟨L₀,hL₀⟩:=eventually_atTop.1 ((estimates C.BRef accuracy ha).and (point.and (clocks.and actions)))
  obtain ⟨L,hL,hlog,_,_,initial,geometry⟩:=scales accuracy ha (max Lbase L₀)
  obtain ⟨grows,near,clock,actions⟩:=hL₀ L ((le_max_right ..).trans hL)
  refine ⟨L,(le_max_left ..).trans hL,hlog,initial,fun hp=>actions hp,?_⟩
  intro N hq h H reg
  obtain ⟨arc,pairs,prepared⟩:=geometry reg
  refine ⟨arc,pairs,clock reg,?_⟩
  intro ψ hp
  obtain ⟨chart,external⟩:=prepared ψ hp
  refine ⟨chart,external,?_⟩
  intro n hn te hit
  have donor:=near reg hn hit _ reg.2.2.choose_spec.1
  exact ⟨donor.2.2.2.2.1,grows reg (BootstrapOriginalLowerData.of_prepared h3 hp hn)
    (BootstrapDonorImpulse.initiallyZero_of_prepared reg hp) (BootstrapOriginalAdjacentLine.of_prepared hp hn) hn hit⟩

/-- The jointly realized constants and histories. -/
theorem exists_parameters :
    ∃cw>0,∃Cw>cw,∃ent>0,∀{q δloc hStar δstar ε₀ Cfr:ℝ},3≤q →
    0<δloc → δloc<1/64 → 0<hStar → 2*hStar≤1/16 → 0<δstar → δstar≤1/16 → 0<ε₀ → ε₀≤1/16 →
    max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr → ∀(degrees:Finset ℕ) (Kfloor:ℝ),
    ∃(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C ∧ C.δloc=δloc ∧ C.hStar=hStar ∧ C.δstar=δstar ∧
    C.cstar=1/8 ∧ C.c₀=1/8 ∧ C.ε₀=ε₀ ∧ C.δarc≤1/128 ∧ max Kfloor (max 1024 (8192/ε₀))≤C.Kout ∧
    4≤C.c₀*C.Kout ∧ C.C₀=32 ∧ 1≤C.Crot ∧ C.BRef=HierarchyQuietUnstableFacesC1.referenceConstant (2*C.Crot) ∧
    C.CV=1+|HierarchySourceStableBoundC1.stableConstant (2*C.Crot)| ∧
    C.CA=1+|HierarchySourceActionIntegralC1.actionConstant (2*C.Crot)| ∧
    512*(2*C.C₀*C.Kout+12+2*C.C₀)≤C.Cχ ∧ ∃Rpair>0,∃CpRaw≥(1:ℝ),CpRaw≤C.Cpair ∧ C.Carc≤C.Cpair ∧ ∃Cgrow≥(1:ℝ),∃target>0,
    ∃A≥(1:ℝ),∃M≥(1:ℝ),∃Z>0,∃Ct>0,∃Cz>0,let B:=comparison C (κ:=1/4) (by norm_num) le_rfl cw Cw ent A
    let K:=BootstrapCommonGraphs.selected (κ:=1/4) (by norm_num) le_rfl
    B.admissible ∧ ∃c>0,c≤1 ∧ ∃Cled>0,∃w>0,w<r.Ta ∧ r.Ta+w<C.Tplus ∧ ∀Cevt≥(1:ℝ),
    Tendsto (fun L:ℝ=>⨆n:ℕ,deltaAt q L c Cevt Cled 2 (B.Csched*(1+ell q L n)) n) atTop (𝓝 0) ∧
    ∀accuracy>0,∀Lbase:ℝ,∃L≥Lbase,Real.log 8≤L ∧ BootstrapInitialRegime.Realized q L C B r ∧
    (∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {ψ:ℝ},Prepared h C.BRef (r.orbit r.Ta) ψ → BootstrapFiniteInitialAction.Bounds C h) ∧
    ∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ},Regime C B r h H →
      ArcOnRegime C r h H w accuracy ∧ Proposition44.PairOutput C r h H Rpair CpRaw Cgrow (target/2) ∧
      BootstrapStrictComparisonSchedule.Bounds C B h H K.τStar ∧
      ∀ψ:ℝ,Prepared h C.BRef (r.orbit r.Ta) ψ →
      let Ccap:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar ent Cw cw lambda
      Outputs C B h H Ccap ∧ Proposition45Parameters.conclusion (H:=H) C h ∧
      ∀n<N,∀te:ℝ,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
        ‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖<Z ∧
        Proposition56.OnPaths C B h r n H te A M Z c Cevt Cled Cz accuracy ∧
        Proposition51.Step C B h r n H te C.BRef A M Z Ct Cevt accuracy := by
  obtain ⟨cw,hcw,Cw,hCw,ent,hent,supply⟩:=BootstrapScalarLeadingSupply.exists_leading
  refine ⟨cw,hcw,Cw,hCw,ent,hent,?_⟩
  intro q δloc hStar δstar ε₀ Cfr h3 hd hdm hh hu hs hsm he hem hfr degrees Kfloor
  obtain ⟨C,r,hr,hloc,hstar,hδ,hcs,hc₀,hε,harc,hK,hcone,hC₀,hrot,_,late⟩:=
    on_leading hcw hCw hent supply h3 hd hdm hh hu hs hsm he hem hfr degrees Kfloor
  exact ⟨C,r,hr,hloc,hstar,hδ,hcs,hc₀,hε,harc,hK,hcone,hC₀,hrot,late⟩

end EulerLean.Patch.BootstrapJointRegimeParameters

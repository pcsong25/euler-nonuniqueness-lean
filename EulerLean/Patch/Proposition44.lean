import EulerLean.Patch.BootstrapNativePairParameters
import EulerLean.Patch.BootstrapNativePairStrict

/-! Printed Proposition4.4 on one genuine static native construction.
All arc and pair estimates use the same original histories, measured
sections, rotation and physical clock, uniformly before every cutoff. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.Proposition44
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapChartConcentration BootstrapChartAllowanceUniform BootstrapStaticCompatibility
open scoped ENNReal Topology

/-- Actual improved pair quantity, support and printed cone at EVERY
closed tested query; the true technical full-age stage is retained on
positive prefixes at its unchanged raw allowance. -/
def PairOutput {q L:ℝ} {N:ℕ} {hq:1<q} (C:Constants) (r:Reference) (h:Pair q L N hq)
    (H Rpair CpRaw Cgrow E:ℝ):Prop:=
  ∀n≤N,∀tout:ℝ,outgoing q L N n H C.hStar C.Rout (tags h)=some tout→
  ∀turn:ℕ→Circle,Matched C r h H turn→
  (∀T∈Icc tout H,BootstrapNativePairStrict.Improvement C h n tout T (turn n*r.baseDirection)) ∧
  ∀T S:ℝ,0<S→tout+tau q L n*S≤T→T≤H→
    BootstrapNativePairRawConcentration.Output C h r n tout T S Rpair CpRaw Cgrow E (turn n)

/-- ONE fixed K/reference/technical/arc/raw-pair tuple precedes the
common cofinal L and all histories, cutoffs, stages and tested endpoints.
The entire prior static/chart/arc/crossing output is retained FIRST. -/
theorem exists_parameters {q δloc hStar δstar ε₀ Cfr : ℝ} (h3 : 3≤q)
    (hlo : 0<δloc) (hloMax : δloc<1/64) (hh : 0<hStar) (hU : 2*hStar≤1/16)
    (hδ : 0<δstar) (hδMax : δstar≤1/16) (hε : 0<ε₀) (hεMax : ε₀≤1/16)
    (B : BootstrapRegimeComparison.Constants) (hB : B.admissible)
    (hfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr) (degrees : Finset ℕ) (Kfloor:ℝ) :
    ∃ K ≥ max 1024 (8192/ε₀), Kfloor≤K ∧ ∃ (δPair : ℝ), 0<δPair ∧ δPair≤1 ∧
    Scales.NativeCompanionCostMargins.base (1/8) K<δPair ∧
    ∃ (r : Reference) (δarc Tplus : ℝ), 0<δarc ∧ δarc≤1/128 ∧ r.Ta<Tplus ∧
    let base := BootstrapReferenceParameters.constants δloc hStar δstar (1/8) δarc K Tplus ε₀
      1 1 1 1 1 1 1 1
    let Ccap := HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar B.sEnt B.Cw B.cw lambda
    ∃ Ctech ≥ 1, ∃ Carc ≥ 1,
    let Cinit := BootstrapArcMaterial.entryAllowance (2*Carc)
    ∃ Rpair > 0, Rpair < 3*(1/128:ℝ)/4 ∧ Rpair ≤ ((1/2:ℝ)/2)/32 ∧
    ∃ ηPair > 0, ηPair<1 ∧ ηPair<Rpair ∧ ∃ CpRaw ≥ 1, ∃ Cgrow ≥ 1, ∃ target > 0,
    let Cpair := max Carc CpRaw
    let χ := max (analyticConstants base Ctech Ccap).Cχ (512*(2*base.C₀*base.Kout+12+2*base.C₀))
    let C := laterConstants base Ctech Ccap Carc Cpair χ
    r.valid C ∧ Carc≤C.Cpair ∧ CpRaw≤C.Cpair ∧ 4≤C.c₀*C.Kout ∧ 512*(2*C.C₀*C.Kout+12+2*C.C₀)≤C.Cχ ∧
    ∃ w > 0, w<r.Ta ∧ r.Ta+w<C.Tplus ∧ ∀ accuracy > 0, ∀ Lbase : ℝ,
    ∃ L ≥ Lbase, Real.log 8≤L ∧ BootstrapOrderedPairParameters.PairAt q L ε₀ K Cinit Rpair CpRaw Cgrow target ∧
    BootstrapNativePairParameters.CostsAt q L C δPair ∧
    BootstrapInitialRegime.Realized q L C B r ∧
    ∀ {N : ℕ} {hq₀ : 1<q} {h : Pair q L N hq₀} {H ψ : ℝ},
      Regime C B r h H → Prepared h C.BRef (r.orbit r.Ta) ψ →
      (Outputs C B h H Ccap ∧ Proposition45Parameters.conclusion (H:=H) C h ∧
        ArcOutput C r h H ∧ ∀ n : ℕ, n<N → ∀ ts : ℝ,
        positive q L N n H C.hStar C.Rout (tags h)=some ts →
        ∀ turn : ℕ→Circle, Matched C r h H turn → CrossingOutput C r h H ts w accuracy n turn) ∧
      PairOutput C r h H Rpair CpRaw Cgrow (target/2) := by
  obtain ⟨K,hK,hFloor,δPair,hδP,hδP1,hBase,r,δarc,Tplus,hda,hdaMax,hTa,
    Ctech,hTech,Carc,hCarc,Rpair,hR,hRr,hRl,ηPair,hη,hη1,hηR,CpRaw,hCp,
    Cgrow,hCg,target,hTarget,hvalid,hCarcPair,hRawPair,hcone,hχ,w,hw,hwTa,hwEnd,hFamily⟩:=
      BootstrapNativePairParameters.exists_parameters h3 hlo hloMax hh hU hδ hδMax hε hεMax B hB hfr degrees Kfloor
  let base:=BootstrapReferenceParameters.constants δloc hStar δstar (1/8) δarc K Tplus ε₀ 1 1 1 1 1 1 1 1
  let Ccap:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar B.sEnt B.Cw B.cw lambda
  let χ:=max (analyticConstants base Ctech Ccap).Cχ (512*(2*base.C₀*base.Kout+12+2*base.C₀))
  let C:=laterConstants base Ctech Ccap Carc (max Carc CpRaw) χ
  have hE:0<target/2:=div_pos hTarget (by norm_num)
  have hET:target/2≤target:=by linarith only [hTarget]
  have hK16:16≤C.Kout:=(by norm_num:(16:ℝ)≤1024).trans ((le_max_left _ _).trans hK)
  have hStrict:=BootstrapNativePairStrict.eventually_on_regime h3 hvalid B hCarc hCarcPair rfl
    hU hδMax hdaMax hcone rfl rfl hεMax hK hE
  have hRaw:=BootstrapNativePairRawConcentration.eventually_on_regime h3 hvalid B hCarc rfl
    hU hδMax hdaMax hcone hK16 hE
  obtain ⟨A,hA⟩:=eventually_atTop.1 (hStrict.and hRaw)
  refine ⟨K,hK,hFloor,δPair,hδP,hδP1,hBase,r,δarc,Tplus,hda,hdaMax,hTa,
    Ctech,hTech,Carc,hCarc,Rpair,hR,hRr,hRl,ηPair,hη,hη1,hηR,CpRaw,hCp,
    Cgrow,hCg,target,hTarget,hvalid,hCarcPair,hRawPair,hcone,hχ,w,hw,hwTa,hwEnd,?_⟩
  intro accuracy hAccuracy Lbase
  obtain ⟨L,hL,hLog,hPair,hCosts,hZero,hAll⟩:=hFamily accuracy hAccuracy (max Lbase A)
  have hPaid:=hA L ((le_max_right _ _).trans hL)
  refine ⟨L,(le_max_left _ _).trans hL,hLog,hPair,hCosts,hZero,?_⟩
  intro N hq₀ h H ψ hg hp
  have hOld:=hAll hg hp
  refine ⟨hOld,?_⟩
  intro n hn tout hout turn hm
  refine ⟨?_,?_⟩
  · intro T ht
    exact hPaid.1 hg hOld.2.2.1 hn hout ht hRr hRawPair hET hPair turn hm
  · intro T S hS hEnd hTH
    exact hPaid.2 hg hOld.2.2.1 hn hout hS hEnd hTH hET hPair turn hm

end EulerLean.Patch.Proposition44

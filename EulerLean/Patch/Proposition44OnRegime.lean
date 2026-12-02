import EulerLean.Patch.BootstrapArcParametersAll
import EulerLean.Patch.Proposition44

/-! Proposition 4.4 on every common stopped interval. Only the two leading
weights and the entrance time enter the geometry selection. All other
comparison constants can be chosen after the geometric reference and allowances. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapChartConcentration BootstrapChartAllowanceUniform BootstrapStaticCompatibility
open BootstrapLeadingChartAllowance BootstrapArcParametersAll
open scoped ENNReal Topology

/-- The raw technical output keeps CpRaw. Only the physical bootstrap
allowance is max Carc CpRaw, chosen before L. No existing Regime or
OutgoingStageData is widened and no existential orbit is identified. -/
theorem proposition_4_4_ordered {q δloc hStar δstar ε₀ Cfr : ℝ} (h3 : 3≤q)
    (hlo : 0<δloc) (hloMax : δloc<1/64) (hh : 0<hStar) (hU : 2*hStar≤1/16)
    (hδ : 0<δstar) (hδMax : δstar≤1/16) (hε : 0<ε₀) (hεMax : ε₀≤1/16)
    (lead : BootstrapRegimeComparison.Constants) (hLead : lead.admissible)
    (hfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr) (degrees : Finset ℕ) (Kfloor:ℝ) :
    ∃ K ≥ max 1024 (8192/ε₀), Kfloor≤K ∧ ∃ (δPair : ℝ), 0<δPair ∧ δPair≤1 ∧
    Scales.NativeCompanionCostMargins.base (1/8) K<δPair ∧
    ∃ (r : Reference) (δarc Tplus : ℝ), 0<δarc ∧ δarc≤1/128 ∧ r.Ta<Tplus ∧
    let base := BootstrapReferenceParameters.constants δloc hStar δstar (1/8) δarc K Tplus ε₀
      1 1 1 1 1 1 1 1
    let Ccap := HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar lead.sEnt lead.Cw lead.cw lambda
    ∃ Ctech ≥ 1, ∃ Carc ≥ Ctech,
    let Cinit := BootstrapArcMaterial.entryAllowance (2*Carc)
    ∃ Rpair > 0, Rpair < 3*(1/128:ℝ)/4 ∧ Rpair ≤ ((1/2:ℝ)/2)/32 ∧
    ∃ ηPair > 0, ηPair<1 ∧ ηPair<Rpair ∧ ∃ CpRaw ≥ 1, ∃ Cgrow ≥ 1, ∃ target > 0,
    let Cpair := max Carc CpRaw
    let χ := max (analyticConstants base Ctech Ccap).Cχ (512*(2*base.C₀*base.Kout+12+2*base.C₀))
    let C := laterConstants base Ctech Ccap Carc Cpair χ
    r.valid C ∧ Carc≤C.Cpair ∧ CpRaw≤C.Cpair ∧ 4≤C.c₀*C.Kout ∧ 512*(2*C.C₀*C.Kout+12+2*C.C₀)≤C.Cχ ∧
    ∀ D:BootstrapRegimeComparison.Constants,let B:=withLeading lead D
    B.admissible → ∃ w > 0, w<r.Ta ∧ r.Ta+w<C.Tplus ∧ ∀ accuracy > 0, ∀ Lbase : ℝ,
    ∃ L ≥ Lbase, Real.log 8≤L ∧ BootstrapOrderedPairParameters.PairAt q L ε₀ K Cinit Rpair CpRaw Cgrow target ∧
    BootstrapNativePairParameters.CostsAt q L C δPair ∧
    BootstrapInitialRegime.Realized q L C B r ∧
    ∀ {N : ℕ} {hq₀ : 1<q} {h : Pair q L N hq₀} {H : ℝ}, Regime C B r h H →
      ArcOnRegime C r h H w accuracy ∧ Proposition44.PairOutput C r h H Rpair CpRaw Cgrow (target/2) ∧
      ∀ψ:ℝ,Prepared h C.BRef (r.orbit r.Ta) ψ →
        Outputs C B h H Ccap ∧ Proposition45Parameters.conclusion (H:=H) C h := by
  obtain ⟨Kmin,hKmin,δPair,hδP,hδP1,hPair⟩ :=
    SourceSeparatedBootstrap.exists_pair_constants h3 hε (hεMax.trans (by norm_num))
      (show (0:ℝ)<1/128 by norm_num) (show (0:ℝ)<1/2 by norm_num) le_rfl
      (by norm_num) (show (0:ℝ)<1/16 by norm_num) (by norm_num)
  obtain ⟨Kcost,hCost⟩ := eventually_atTop.1
    (Scales.NativeCompanionCostMargins.eventually_K (by norm_num:(0:ℝ)<1/8) hδP)
  let K := max Kmin (max Kcost (max Kfloor (max 1024 (8192/ε₀))))
  have hKminK:Kmin≤K:=le_max_left _ _
  have hCostK:Kcost≤K:=(le_max_left _ _).trans (le_max_right _ _)
  have hFloor:Kfloor≤K:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hStrong:max 1024 (8192/ε₀)≤K:=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK : max 1024 (4096/ε₀)≤K := max_le
    ((le_max_left _ _).trans hStrong)
    ((div_le_div_of_nonneg_right (by norm_num:(4096:ℝ)≤8192) hε.le).trans ((le_max_right _ _).trans hStrong))
  have hBase:= (hCost K hCostK).2
  obtain ⟨r,δarc,Tplus,hda,hdaMax,hTa,href⟩ :=
    BootstrapReferenceUniformGap.exists_reference hlo hloMax hh hU hδ hδMax hε hεMax K hK
  let base := BootstrapReferenceParameters.constants δloc hStar δstar (1/8) δarc K Tplus ε₀
    1 1 1 1 1 1 1 1
  let Ccap := HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar lead.sEnt lead.Cw lead.cw lambda
  obtain ⟨hv,hCone⟩ := href 1 1 1 1 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
  obtain ⟨Ctech,hTech,Carc,hRotArc,hStatic⟩ := BootstrapArcParametersAll.of_reference_ordered h3 base hv lead hLead hfr
    hU hδMax (by norm_num [base,BootstrapReferenceParameters.constants]) hdaMax hCone degrees
  have hCarc:1≤Carc:=hTech.trans hRotArc
  let Cinit := BootstrapArcMaterial.entryAllowance (2*Carc)
  have hCinit : 0≤Cinit := zero_le_one.trans (le_max_left _ _)
  obtain ⟨Rpair,hR,hRr,hRl,ηPair,hη,hη1,hηR,CpRaw,hCp,hFactory⟩ := hPair Cinit hCinit
  obtain ⟨Cgrow,hCg,target,hTarget,hScale⟩ := hFactory K hKminK
  let Cpair:=max Carc CpRaw
  have hCpair:1≤Cpair:=hCp.trans (le_max_right _ _)
  obtain ⟨hvalid,hcone,hχ,hLate⟩ := hStatic Cpair hCpair
  let χ := max (analyticConstants base Ctech Ccap).Cχ (512*(2*base.C₀*base.Kout+12+2*base.C₀))
  let C := laterConstants base Ctech Ccap Carc Cpair χ
  have hc:C.c₀=1/8:=rfl
  have hCK:C.Kout=K:=rfl
  have hNative:∀ᶠL:ℝ in atTop,BootstrapNativePairParameters.CostsAt q L C δPair:=
    SourceNativePairSmallCosts.eventually_small h3 C hvalid.1 rfl hdaMax hcone
      (by simpa only [hc,hCK] using hBase)
  have hE:0<target/2:=half_pos hTarget
  have hET:target/2≤target:=half_le_self hTarget.le
  have hK16:16≤C.Kout:=(by norm_num:(16:ℝ)≤1024).trans ((le_max_left _ _).trans hStrong)
  refine ⟨K,hStrong,hFloor,δPair,hδP,hδP1,hBase,r,δarc,Tplus,hda,hdaMax,hTa,
    Ctech,hTech,Carc,hRotArc,Rpair,hR,hRr,hRl,ηPair,hη,hη1,hηR,CpRaw,hCp,
    Cgrow,hCg,target,hTarget,hvalid,le_max_left _ _,le_max_right _ _,hcone,hχ,?_⟩
  intro D
  let B:=withLeading lead D
  dsimp only
  intro hB
  obtain ⟨w,hw,hwTa,hwEnd,hShared⟩:=hLate D hB
  refine ⟨w,hw,hwTa,hwEnd,?_⟩
  have hStrict:=BootstrapNativePairStrict.eventually_on_regime h3 hvalid B hCarc (le_max_left Carc CpRaw)
    rfl hU hδMax hdaMax hcone rfl rfl hεMax hStrong hE
  have hRaw:=BootstrapNativePairRawConcentration.eventually_on_regime h3 hvalid B hCarc rfl
    hU hδMax hdaMax hcone hK16 hE
  obtain ⟨A,hA⟩:=eventually_atTop.1 (hNative.and (hStrict.and hRaw))
  intro accuracy hAccuracy Lbase
  obtain ⟨Lp,hLp,hUse⟩:=hScale Lbase
  obtain ⟨L,hL,hLog,hZero,hAll⟩:=hShared accuracy hAccuracy (max Lp A)
  have hPair:BootstrapOrderedPairParameters.PairAt q L ε₀ K Cinit Rpair CpRaw Cgrow target:=hUse L ((le_max_left _ _).trans hL)
  obtain ⟨hCosts,hS,hR'⟩:=hA L ((le_max_right _ _).trans hL)
  refine ⟨L,hLp.trans ((le_max_left _ _).trans hL),hLog,hPair,hCosts,hZero,?_⟩
  intro N hq₀ h H hg
  obtain ⟨hArc,hPrepared⟩:=hAll hg
  refine ⟨hArc,?_,hPrepared⟩
  intro n hn tout hout turn hm
  refine ⟨?_,?_⟩
  · intro T ht
    exact hS hg hArc.1 hn hout ht hRr (le_max_right _ _) hET hPair turn hm
  · intro T S hS hEnd hTH
    exact hR' hg hArc.1 hn hout hS hEnd hTH hET hPair turn hm

/-- The original on-regime form of Proposition 4.4. -/
theorem proposition_4_4 {q δloc hStar δstar ε₀ Cfr : ℝ} (h3 : 3≤q)
    (hlo : 0<δloc) (hloMax : δloc<1/64) (hh : 0<hStar) (hU : 2*hStar≤1/16)
    (hδ : 0<δstar) (hδMax : δstar≤1/16) (hε : 0<ε₀) (hεMax : ε₀≤1/16)
    (lead : BootstrapRegimeComparison.Constants) (hLead : lead.admissible)
    (hfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr) (degrees : Finset ℕ) (Kfloor:ℝ) :
    ∃ K ≥ max 1024 (8192/ε₀), Kfloor≤K ∧ ∃ (δPair : ℝ), 0<δPair ∧ δPair≤1 ∧
    Scales.NativeCompanionCostMargins.base (1/8) K<δPair ∧
    ∃ (r : Reference) (δarc Tplus : ℝ), 0<δarc ∧ δarc≤1/128 ∧ r.Ta<Tplus ∧
    let base := BootstrapReferenceParameters.constants δloc hStar δstar (1/8) δarc K Tplus ε₀
      1 1 1 1 1 1 1 1
    let Ccap := HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar lead.sEnt lead.Cw lead.cw lambda
    ∃ Ctech ≥ 1, ∃ Carc ≥ 1,
    let Cinit := BootstrapArcMaterial.entryAllowance (2*Carc)
    ∃ Rpair > 0, Rpair < 3*(1/128:ℝ)/4 ∧ Rpair ≤ ((1/2:ℝ)/2)/32 ∧
    ∃ ηPair > 0, ηPair<1 ∧ ηPair<Rpair ∧ ∃ CpRaw ≥ 1, ∃ Cgrow ≥ 1, ∃ target > 0,
    let Cpair := max Carc CpRaw
    let χ := max (analyticConstants base Ctech Ccap).Cχ (512*(2*base.C₀*base.Kout+12+2*base.C₀))
    let C := laterConstants base Ctech Ccap Carc Cpair χ
    r.valid C ∧ Carc≤C.Cpair ∧ CpRaw≤C.Cpair ∧ 4≤C.c₀*C.Kout ∧ 512*(2*C.C₀*C.Kout+12+2*C.C₀)≤C.Cχ ∧
    ∀ D:BootstrapRegimeComparison.Constants,let B:=withLeading lead D
    B.admissible → ∃ w > 0, w<r.Ta ∧ r.Ta+w<C.Tplus ∧ ∀ accuracy > 0, ∀ Lbase : ℝ,
    ∃ L ≥ Lbase, Real.log 8≤L ∧ BootstrapOrderedPairParameters.PairAt q L ε₀ K Cinit Rpair CpRaw Cgrow target ∧
    BootstrapNativePairParameters.CostsAt q L C δPair ∧
    BootstrapInitialRegime.Realized q L C B r ∧
    ∀ {N : ℕ} {hq₀ : 1<q} {h : Pair q L N hq₀} {H : ℝ}, Regime C B r h H →
      ArcOnRegime C r h H w accuracy ∧ Proposition44.PairOutput C r h H Rpair CpRaw Cgrow (target/2) ∧
      ∀ψ:ℝ,Prepared h C.BRef (r.orbit r.Ta) ψ →
        Outputs C B h H Ccap ∧ Proposition45Parameters.conclusion (H:=H) C h := by
  obtain ⟨K,hK,hfloor,δPair,hd,hmax,hbase,r,δarc,Tplus,ha,haMax,hT,rot,hrot,arc,harc,late⟩:=
    proposition_4_4_ordered h3 hlo hloMax hh hU hδ hδMax hε hεMax lead hLead hfr degrees Kfloor
  exact ⟨K,hK,hfloor,δPair,hd,hmax,hbase,r,δarc,Tplus,ha,haMax,hT,rot,hrot,arc,hrot.trans harc,late⟩

end EulerLean.Patch

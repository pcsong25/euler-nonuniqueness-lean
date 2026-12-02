import EulerLean.Patch.BootstrapLeadingChartAllowance
import EulerLean.Patch.BootstrapStaticCompatibility

/-! On the original histories the incoming material and both transverse
section conclusions depend only on the common regime. Their constants are
chosen before the adjustable comparison estimates. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapArcParametersAll
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapReferenceParameters BootstrapChartConcentration BootstrapChartAllowanceUniform
open SourceSectionRadius SourceNormalizationJetsC1 BootstrapArcCentroidJets
open scoped ENNReal Topology

open BootstrapStaticCompatibility BootstrapLeadingChartAllowance

def ArcOnRegime {q L:ℝ} {N:ℕ} {hq:1<q} (C:Constants) (r:Reference) (h:Pair q L N hq) (H w accuracy:ℝ) : Prop :=
  ArcOutput C r h H ∧ ∀n:ℕ,n<N → ∀ts:ℝ,positive q L N n H C.hStar C.Rout (tags h)=some ts →
    ∀turn:ℕ→Circle,Matched C r h H turn → CrossingOutput C r h H ts w accuracy n turn

/-- One given geometric reference feeds all later analytic choices. -/
theorem of_reference_ordered {q Cfr:ℝ} (h3:3≤q) (base:Constants) {r:Reference} (hbase:r.valid base)
    (lead:BootstrapRegimeComparison.Constants)(hLead:lead.admissible)
    (hfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hU:2*base.hStar≤1/16)(hδMax:base.δstar≤1/16)(hcstar:base.cstar≤1)
    (hdaMax:base.δarc≤1/128)(hcone:4≤base.c₀*base.Kout)(degrees:Finset ℕ) :
    let Ccap:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr base.hStar lead.sEnt lead.Cw lead.cw lambda
      ∃Ctech≥1,∃Carc≥Ctech,∀Cpair:ℝ,1≤Cpair→
      let χ:=max (analyticConstants base Ctech Ccap).Cχ (512*(2*base.C₀*base.Kout+12+2*base.C₀))
      let C:=laterConstants base Ctech Ccap Carc Cpair χ
      r.valid C ∧ 4≤C.c₀*C.Kout ∧ (512*(2*C.C₀*C.Kout+12+2*C.C₀)≤C.Cχ) ∧
      ∀D:BootstrapRegimeComparison.Constants,let B:=withLeading lead D
      B.admissible → ∃w>0,w<r.Ta ∧ r.Ta+w<C.Tplus ∧∀accuracy>0,∀Lbase:ℝ,∃L:ℝ,Lbase≤L ∧ Real.log 8≤L ∧
        BootstrapInitialRegime.Realized q L C B r ∧
        ∀{N:ℕ}{hq₀:1<q}{h:Pair q L N hq₀}{H:ℝ},Regime C B r h H →
          ArcOnRegime C r h H w accuracy ∧ ∀ψ:ℝ,Prepared h C.BRef (r.orbit r.Ta) ψ →
            Outputs C B h H Ccap ∧ Proposition45Parameters.conclusion (H:=H) C h := by
  have hda:0<base.δarc:=hbase.1.2.2.2.2.2.1
  let Ccap:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr base.hStar lead.sEnt lead.Cw lead.cw lambda
  obtain ⟨Ctech,hTech,hNative⟩:=BootstrapLeadingChartAllowance.exists_constants h3 base lead hbase.1 hLead hfr
    hU hδMax hcstar hdaMax hcone degrees
  let D:=laterConstants base Ctech Ccap 1 1 (analyticConstants base Ctech Ccap).Cχ
  have hD:r.valid D:=BootstrapChartAllowanceUniform.reference_valid hbase hTech le_rfl le_rfl le_rfl
  obtain ⟨raw,hRaw,hArc⟩:=BootstrapArcMaterial.exists_native_improvements h3 r D hD
  let Carc:=max Ctech raw
  have hCarc:1≤Carc:=hTech.trans (le_max_left ..)
  refine ⟨Ctech,hTech,Carc,le_max_left ..,?_⟩
  intro Cpair hCpair
  let χ:=max (analyticConstants base Ctech Ccap).Cχ (512*(2*base.C₀*base.Kout+12+2*base.C₀))
  let C:=laterConstants base Ctech Ccap Carc Cpair χ
  have hχ:(analyticConstants base Ctech Ccap).Cχ≤χ:=le_max_left _ _
  have hχImpulse:512*(2*C.C₀*C.Kout+12+2*C.C₀)≤C.Cχ:=le_max_right _ _
  have hv:r.valid C:=BootstrapChartAllowanceUniform.reference_valid hbase hTech hCarc hCpair hχ
  refine ⟨hv,hcone,hχImpulse,?_⟩
  intro D'
  let B:=withLeading lead D'
  dsimp only
  intro hB
  obtain ⟨w,hw,hwTa,hwEnd,hCross⟩:=lemma_5_8 h3 hv B hU hδMax hdaMax hcone
  refine ⟨w,hw,hwTa,hwEnd,?_⟩
  intro accuracy hAccuracy Lbase
  have hPatch:∀st,1≤C.patchAllowance st:=by
    intro st;cases st
    · exact hTech
    · exact hCarc
    · exact hCpair
  have hZero:=BootstrapInitialRegime.eventually_zero h3 hv hPatch hB
  have hImpulse:=Proposition45.eventually_all_cutoffs h3 hv hdaMax hcone hχImpulse (r.orbit r.Ta)
  have hArcNow:=hArc C B rfl rfl rfl rfl hU hδMax hda hdaMax hcone (le_max_right Ctech raw)
  obtain ⟨A,hAfter⟩:=eventually_atTop.mp (hZero.and (hImpulse.and (hArcNow.and (hCross accuracy hAccuracy))))
  obtain ⟨L,hLarge,hL,hChart⟩:=hNative Carc hCarc Cpair hCpair χ hχ D' hB (max Lbase A)
  obtain ⟨hz,hi,ha,hc⟩:=hAfter L ((le_max_right _ _).trans hLarge)
  refine ⟨L,(le_max_left _ _).trans hLarge,hL,?_,?_⟩
  · intro hq₀ N p ψ
    obtain ⟨h,he,hr⟩:=BootstrapInitialRegime.exists_pair (ψ:=ψ) hq₀ (r.orbit r.Ta) p
    exact ⟨h,he,hr,hz ⟨p,he⟩⟩
  · intro N hq₀ h H hg
    refine ⟨⟨?_,?_⟩,fun ψ hp=>⟨hChart hg hp,hi hg hp⟩⟩
    · intro t ht n hs
      exact ha hg ht hs
    · intro n hn ts hit turn hm
      exact hc hg hn hit turn hm

/-- Uniform arc and chart selection for any later pair allowance. -/
theorem of_reference {q Cfr:ℝ} (h3:3≤q) (base:Constants) {r:Reference} (hbase:r.valid base)
    (lead:BootstrapRegimeComparison.Constants)(hLead:lead.admissible)
    (hfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hU:2*base.hStar≤1/16)(hδMax:base.δstar≤1/16)(hcstar:base.cstar≤1)
    (hdaMax:base.δarc≤1/128)(hcone:4≤base.c₀*base.Kout)(degrees:Finset ℕ) :
    let Ccap:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr base.hStar lead.sEnt lead.Cw lead.cw lambda
      ∃Ctech≥1,∃Carc≥1,∀Cpair:ℝ,1≤Cpair→
      let χ:=max (analyticConstants base Ctech Ccap).Cχ (512*(2*base.C₀*base.Kout+12+2*base.C₀))
      let C:=laterConstants base Ctech Ccap Carc Cpair χ
      r.valid C ∧ 4≤C.c₀*C.Kout ∧ (512*(2*C.C₀*C.Kout+12+2*C.C₀)≤C.Cχ) ∧
      ∀D:BootstrapRegimeComparison.Constants,let B:=withLeading lead D
      B.admissible → ∃w>0,w<r.Ta ∧ r.Ta+w<C.Tplus ∧∀accuracy>0,∀Lbase:ℝ,∃L:ℝ,Lbase≤L ∧ Real.log 8≤L ∧
        BootstrapInitialRegime.Realized q L C B r ∧
        ∀{N:ℕ}{hq₀:1<q}{h:Pair q L N hq₀}{H:ℝ},Regime C B r h H →
          ArcOnRegime C r h H w accuracy ∧ ∀ψ:ℝ,Prepared h C.BRef (r.orbit r.Ta) ψ →
            Outputs C B h H Ccap ∧ Proposition45Parameters.conclusion (H:=H) C h := by
  dsimp only
  obtain ⟨rot,hr,arc,ha,late⟩:=of_reference_ordered h3 base hbase lead hLead hfr hU hδMax hcstar hdaMax hcone degrees
  exact ⟨rot,hr,arc,hr.trans ha,late⟩

end EulerLean.Patch.BootstrapArcParametersAll

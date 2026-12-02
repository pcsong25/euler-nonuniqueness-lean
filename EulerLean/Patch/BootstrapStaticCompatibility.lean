import EulerLean.Patch.BootstrapChartAllowanceUniform
import EulerLean.Patch.BootstrapInitialRegime
import EulerLean.Patch.Proposition45Parameters
import EulerLean.Patch.BootstrapArcMaterialImprovement
import EulerLean.Patch.Lemma58

/-! Static compatibility of the original native geometric and analytic
allowances. All later pair constants remain selectable after the one
small-chart technical witness and the inherited compact-arc allowance. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapStaticCompatibility
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapReferenceParameters BootstrapChartConcentration BootstrapChartAllowanceUniform
open SourceSectionRadius SourceNormalizationJetsC1 BootstrapArcCentroidJets
open scoped ENNReal Topology

/-- Actual incoming strict improvements, only as an output. -/
def ArcOutput {q L:ℝ}{N:ℕ}{hq:1<q} (C:Constants)(r:Reference)(h:Pair q L N hq)(H:ℝ) : Prop :=
  ∀t∈Icc (0:ℝ) H,∀n:ℕ,inStage q L N n H C.hStar C.Rout (tags h) 1 .arc t→
∃ ts ≤ t, positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
          let S := (t-ts)/tau q L n
          S ∈ Icc 0 C.Tplus ∧
          (∀ i, BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n) (tags h 1 n i t)
              ≤ C.Carc ∧
            SourceEssentialSupport.essentialSupport (tags h 1 n i t) ⊆
              Metric.ball (center (tags h 1 n i t)) ((C.cstar/64)*d q L n)) ∧
          Metric.infDist (centered h 1 n t) (SourceArcSetGeometry.arcSet C.Tplus r.config) < C.δarc/2 ∧
          ∀ turn : ℕ → Circle, Matched C r h H turn →
            ‖centered h 1 n t-SourceArcCenteredReference.reference (turn n) r.orbit S‖ < C.δarc/2

/-- The complete actual measured section output of the native Lemma5.8. -/
def CrossingOutput {q L:ℝ}{N:ℕ}{hq:1<q} (C:Constants)(r:Reference)(h:Pair q L N hq)
    (H ts w ε:ℝ)(n:ℕ)(turn:ℕ→Circle) : Prop :=
  let τ:=tau q L n
(∀ S ∈ Icc (0:ℝ) C.Tplus, ts+τ*S ≤ H → ∀ s ∈ Icc (0:ℝ) S,
          ‖state h n ts s-RotationNormalization.rotateConfiguration (turn n) (r.config s)‖ < ε ∧
          Metric.infDist (state h n ts s) (SourceArcSetGeometry.arcSet C.Tplus r.config) < C.δarc/2) ∧
        (ts+τ*(r.Ta+w) ≤ H → ∃ tout ∈ Ioo ts (ts+τ*(r.Ta+w)),
          outgoing q L N n H C.hStar C.Rout (tags h) = some tout ∧
          let u := (tout-ts)/τ
          radius (centers h 1 n tout) = (d q L n)^2*C.Rout ∧ |u-r.Ta| < ε ∧
          ‖centered h 1 n tout-RotationNormalization.rotateConfiguration (turn n) (r.config r.Ta)‖ < ε ∧
          (r.gstar/4)*|u-r.Ta| ≤ |radius (state h n ts r.Ta)-C.Rout| ∧
          (∃ g ≥ ((d q L n)^2/τ)*(r.gstar/4), HasDerivAt (fun t => radius (centers h 1 n t)) g tout) ∧
          ∀ t ∈ Icc ts (ts+τ*(r.Ta+w)), radius (centers h 1 n t) = (d q L n)^2*C.Rout → t=tout)

/-- One given geometric reference feeds all later analytic choices. -/
theorem of_reference {q Cfr:ℝ} (h3:3≤q) (base:Constants) {r:Reference} (hbase:r.valid base)
    (B:BootstrapRegimeComparison.Constants)(hB:B.admissible)
    (hfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hU:2*base.hStar≤1/16)(hδMax:base.δstar≤1/16)(hcstar:base.cstar≤1)
    (hdaMax:base.δarc≤1/128)(hcone:4≤base.c₀*base.Kout)(degrees:Finset ℕ) :
    let Ccap:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr base.hStar B.sEnt B.Cw B.cw lambda
      ∃Ctech≥1,∃Carc≥1,∀Cpair:ℝ,1≤Cpair→
      let χ:=max (analyticConstants base Ctech Ccap).Cχ (512*(2*base.C₀*base.Kout+12+2*base.C₀))
      let C:=laterConstants base Ctech Ccap Carc Cpair χ
      r.valid C ∧ 4≤C.c₀*C.Kout ∧ (512*(2*C.C₀*C.Kout+12+2*C.C₀)≤C.Cχ) ∧
      ∃w>0,w<r.Ta ∧ r.Ta+w<C.Tplus ∧∀accuracy>0,∀Lbase:ℝ,∃L:ℝ,Lbase≤L ∧ Real.log 8≤L ∧
        BootstrapInitialRegime.Realized q L C B r ∧
        ∀{N:ℕ}{hq₀:1<q}{h:Pair q L N hq₀}{H ψ:ℝ},
          Regime C B r h H→Prepared h C.BRef (r.orbit r.Ta) ψ→
          Outputs C B h H Ccap ∧ Proposition45Parameters.conclusion (H:=H) C h ∧
          ArcOutput C r h H ∧∀n:ℕ,n<N→∀ts:ℝ,
          positive q L N n H C.hStar C.Rout (tags h)=some ts→
          ∀turn:ℕ→Circle,Matched C r h H turn→CrossingOutput C r h H ts w accuracy n turn := by
  have hda:0<base.δarc:=hbase.1.2.2.2.2.2.1
  let Ccap:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr base.hStar B.sEnt B.Cw B.cw lambda
  obtain ⟨Ctech,hTech,hNative⟩:=BootstrapChartAllowanceUniform.exists_constants h3 base B hbase.1 hB hfr
    hU hδMax hcstar hdaMax hcone degrees
  let D:=laterConstants base Ctech Ccap 1 1 (analyticConstants base Ctech Ccap).Cχ
  have hD:r.valid D:=BootstrapChartAllowanceUniform.reference_valid hbase hTech le_rfl le_rfl le_rfl
  obtain ⟨Carc,hCarc,hArc⟩:=BootstrapArcMaterial.exists_native_improvements h3 r D hD
  refine ⟨Ctech,hTech,Carc,hCarc,?_⟩
  intro Cpair hCpair
  let χ:=max (analyticConstants base Ctech Ccap).Cχ (512*(2*base.C₀*base.Kout+12+2*base.C₀))
  let C:=laterConstants base Ctech Ccap Carc Cpair χ
  have hχ:(analyticConstants base Ctech Ccap).Cχ≤χ:=le_max_left _ _
  have hχImpulse:512*(2*C.C₀*C.Kout+12+2*C.C₀)≤C.Cχ:=le_max_right _ _
  have hv:r.valid C:=BootstrapChartAllowanceUniform.reference_valid hbase hTech hCarc hCpair hχ
  obtain ⟨w,hw,hwTa,hwEnd,hCross⟩:=lemma_5_8 h3 hv B hU hδMax hdaMax hcone
  refine ⟨hv,hcone,hχImpulse,w,hw,hwTa,hwEnd,?_⟩
  intro accuracy hAccuracy Lbase
  have hPatch:∀st,1≤C.patchAllowance st:=by
    intro st;cases st
    · exact hTech
    · exact hCarc
    · exact hCpair
  have hZero:=BootstrapInitialRegime.eventually_zero h3 hv hPatch hB
  have hImpulse:=Proposition45.eventually_all_cutoffs h3 hv hdaMax hcone hχImpulse (r.orbit r.Ta)
  have hArcNow:=hArc C B rfl rfl rfl rfl hU hδMax hda hdaMax hcone (le_refl Carc)
  obtain ⟨A,hAfter⟩:=eventually_atTop.mp (hZero.and (hImpulse.and (hArcNow.and (hCross accuracy hAccuracy))))
  obtain ⟨L,hLarge,hL,hChart⟩:=hNative Carc hCarc Cpair hCpair χ hχ (max Lbase A)
  obtain ⟨hz,hi,ha,hc⟩:=hAfter L ((le_max_right _ _).trans hLarge)
  refine ⟨L,(le_max_left _ _).trans hLarge,hL,?_,?_⟩
  · intro hq₀ N p ψ
    obtain ⟨h,he,hr⟩:=BootstrapInitialRegime.exists_pair (ψ:=ψ) hq₀ (r.orbit r.Ta) p
    exact ⟨h,he,hr,hz ⟨p,he⟩⟩
  · intro N hq₀ h H ψ hg hp
    refine ⟨hChart hg hp,hi hg hp,?_,?_⟩
    · intro t ht n hs
      exact ha hg ht hs
    · intro n hn ts hit turn hm
      exact hc hg hn hit turn hm

theorem exists_parameters {q δloc hStar δstar ε₀ Cfr:ℝ} (h3:3≤q)
    (hlo:0<δloc)(hloMax:δloc<1/64)(hh:0<hStar)(hU:2*hStar≤1/16)
    (hδ:0<δstar)(hδMax:δstar≤1/16)(hε:0<ε₀)(hεMax:ε₀≤1/16)
    (K:ℝ)(hK:max 1024 (4096/ε₀)≤K)
    (B:BootstrapRegimeComparison.Constants)(hB:B.admissible)
    (hfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)(degrees:Finset ℕ) :
    ∃(r:Reference)(cstar δarc Tplus:ℝ),0<cstar ∧ cstar≤1/8 ∧ 0<δarc ∧ δarc≤1/128 ∧
      r.Ta<Tplus ∧
      let base:=constants δloc hStar δstar cstar δarc K Tplus ε₀ 1 1 1 1 1 1 1 1
      let Ccap:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar B.sEnt B.Cw B.cw lambda
      ∃Ctech≥1,∃Carc≥1,∀Cpair:ℝ,1≤Cpair→
      let χ:=max (analyticConstants base Ctech Ccap).Cχ (512*(2*32*K+12+2*32))
      let C:=laterConstants base Ctech Ccap Carc Cpair χ
      r.valid C ∧ 4≤C.c₀*C.Kout ∧ (512*(2*C.C₀*C.Kout+12+2*C.C₀)≤C.Cχ) ∧
      ∃w>0,w<r.Ta ∧ r.Ta+w<C.Tplus ∧∀accuracy>0,∀Lbase:ℝ,∃L:ℝ,Lbase≤L ∧ Real.log 8≤L ∧
        BootstrapInitialRegime.Realized q L C B r ∧
        ∀{N:ℕ}{hq₀:1<q}{h:Pair q L N hq₀}{H ψ:ℝ},
          Regime C B r h H→Prepared h C.BRef (r.orbit r.Ta) ψ→
          Outputs C B h H Ccap ∧ Proposition45Parameters.conclusion (H:=H) C h ∧
          ArcOutput C r h H ∧∀n:ℕ,n<N→∀ts:ℝ,
          positive q L N n H C.hStar C.Rout (tags h)=some ts→
          ∀turn:ℕ→Circle,Matched C r h H turn→CrossingOutput C r h H ts w accuracy n turn := by
  obtain ⟨r,cstar,δarc,Tplus,hcs,hcsMax,hda,hdaMax,hTa,href⟩:=
    BootstrapReferenceParameters.exists_reference hlo hloMax hh hU hδ hδMax hε hεMax K hK
  let base:=constants δloc hStar δstar cstar δarc K Tplus ε₀ 1 1 1 1 1 1 1 1
  obtain ⟨hbase,hcone⟩:=href 1 1 1 1 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
  refine ⟨r,cstar,δarc,Tplus,hcs,hcsMax,hda,hdaMax,hTa,?_⟩
  exact of_reference h3 base hbase B hB hfr hU hδMax (hcsMax.trans (by norm_num)) hdaMax hcone degrees

end EulerLean.Patch.BootstrapStaticCompatibility

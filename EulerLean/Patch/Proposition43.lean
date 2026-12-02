import EulerLean.Patch.BootstrapChartWeightedConcentration
import EulerLean.Patch.BootstrapArcMaterialScaling

/-! The physical conclusion of Proposition 4.3 on the native stopped
chart. At an active level the signed weighted calculation supplies the
same four physical patch bounds at every full physical age. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 BootstrapSectionTimes
open BootstrapChartConcentration BootstrapChartWeightedConcentration
open SourceNormalizationJetsC1
open scoped ENNReal Topology

namespace Proposition43

theorem weighted_quantity {q L H te S Ccap : ℝ} {N n : ℕ} {hq : 1 < q}
    {h : Pair q L N hq} {C : Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    (hg : Regime C B r h H) (hn : n < N) (hact : ActiveData C B h te S Ccap n)
    (hT : 0 < te+tau q L n*S) (hend : te+tau q L n*S ≤ H)
    {t : ℝ} (ht : t ∈ Icc 0 (te+tau q L n*S)) (i : Fin 4) :
    BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n) (tags h 1 n i t) ≤ C.Crot := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hconc⟩ := hact
  have hτ := tau_pos q L n
  have htH : t ∈ Icc (0:ℝ) H := ⟨ht.1,ht.2.trans hend⟩
  obtain ⟨hp,hpos,hm,he⟩ := BootstrapArcMaterial.probability_at hg 1 htH n i
  rw [←BootstrapFiniteMaterial.quantity_congr he (d_pos q L n)]
  let τ := tau q L n
  let μ := canonicalTags h 1 n
  let f := CanonicalSpatialRescaling.density (d q L n) 1 (μ i t)
  have hs : t/τ ∈ Icc (0:ℝ) ((te+τ*S)/τ) :=
    ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
  have htime : time 0 (tau q L n) (t/τ)=t := by
    change time 0 τ (t/τ)=t
    rw [time,zero_add,mul_div_cancel₀ _ (show τ ≠ 0 from hτ.ne')]
  obtain ⟨hI,hD,hID,_,_,h24,hcar,_,_⟩ := (hconc hT).1 (t/τ) hs i
  simp only [ClusterCorrectedTransport.centers,SourceNormalizationExteriorC1.components,htime] at hI hD hID h24 hcar
  change 0 ≤ variance f at hI
  change 0 ≤ deficit (eta q L n) f at hD
  change variance f+deficit (eta q L n) f ≤ C.Crot*(eta q L n)^2 at hID
  exact (BootstrapPatchQuantity.of_normalized (d_pos q L n) (eta_pos q L n) hs.1
    (hp 1) (hp ⊤) hpos hm (BootstrapChartMaterial.macro_carrier hg 1 htH hn.le i)
    ((le_add_of_nonneg_right hD).trans hID) ((le_add_of_nonneg_left hI).trans hID) h24 hcar).2

end Proposition43

theorem proposition_4_3 {q Cfr : ℝ} (h3 : 3 ≤ q)
    (base : Constants) (B : BootstrapRegimeComparison.Constants) (hbase : base.positive) (hB : B.admissible)
    (hfr : max 1 HierarchySourceDefectBoundC1.shapeConstant ≤ Cfr)
    (hU : 2*base.hStar ≤ 1/16) (hδ : base.δstar ≤ 1/16) (hc : base.cstar ≤ 1)
    (ha : base.δarc ≤ 1/128) (hk : 4 ≤ base.c₀*base.Kout) :
    let Ccap := HierarchySourceBudgetSmallC1.sourceAllowance Cfr base.hStar B.sEnt B.Cw B.cw lambda
    ∃ Ctech ≥ (1:ℝ), let C := analyticConstants base Ctech Ccap
      ∀ Lbase : ℝ, ∃ L ≥ Lbase, Real.log 8 ≤ L ∧
        ∀ {N : ℕ} {hq : 1 < q} {h : Pair q L N hq} {H : ℝ} {r : Reference},
          Regime C B r h H → ∀ {ψ : ℝ} {v : VortexState}, Prepared h C.BRef v ψ →
          (∀ T ∈ Icc (0:ℝ) H, ∀ n ≤ N, ∀ mode : Fin 2,
            inStage q L N n H C.hStar C.Rout (tags h) mode .chart T → Bounds C h T n mode) ∧
          ∀ n < N, ∃ (Φ : BootstrapRegimeComparison.Phases n) (G : BootstrapRegimeComparison.Graphs n),
            ∀ {te S : ℝ}, outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
            0 ≤ S → te+tau q L n*S ≤ H →
            inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (te+tau q L n*S) →
            BootstrapRegimeComparison.At C B h n Φ G te (te+tau q L n*S) ∧
            ActiveData C B h te S Ccap n ∧ ∀ t ∈ Icc (0:ℝ) (te+tau q L n*S), ∀ i : Fin 4,
              BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n) (tags h 1 n i t) ≤ C.Crot := by
  dsimp only
  obtain ⟨Ctech,hC,hchoose⟩ := BootstrapChartWeightedConcentration.exists_constants h3 base B hbase hB
    hfr hU hδ hc ha hk ∅
  refine ⟨Ctech,hC,?_⟩
  intro Lbase
  obtain ⟨L,hL,hlog,hAll⟩ := hchoose Lbase
  refine ⟨L,hL,hlog,?_⟩
  intro N hq h H r hg ψ v hp
  obtain ⟨hphysical,hcurrent⟩ := hAll hg hp
  refine ⟨fun _ ht _ hn mode hchart => hphysical ht hn mode hchart,?_⟩
  intro n hn
  obtain ⟨Φ,G,hrec⟩ := hcurrent n hn
  refine ⟨Φ,G,?_⟩
  intro te S hout hS hend hchart
  obtain ⟨hAt,_,hdata⟩ := hrec hout hS hend hchart
  refine ⟨hAt,hdata,?_⟩
  intro t ht i
  by_cases hT : 0 < te+tau q L n*S
  · exact Proposition43.weighted_quantity hg hn hdata hT hend ht i
  · exact ((hphysical ⟨ht.1.trans ht.2,hend⟩ hn.le 1 hchart).1 t ht).1 i

end EulerLean.Patch

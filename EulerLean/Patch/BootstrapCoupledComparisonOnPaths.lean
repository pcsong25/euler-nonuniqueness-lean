import EulerLean.Patch.BootstrapUniformCoupledComparison

/-! Lemma 5.4. The coarser maximum and the fine impulse are estimated on the
same original receiver clock using the same retained phases and material graphs. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoupledComparisonOnPaths
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1
open SourceNormalizationJetsC1 ReceiverImpulseWeightedIntegral ReceiverFineWeightedIntegral
open scoped Topology

theorem eventually_on_prefix {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q→∀(C:BootstrapRegimeGeometry.Constants)
      (B:BootstrapRegimeComparison.Constants) (r:Reference),C.positive → B.admissible →
      C.cstar=1/8 → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      B.κ=κ → B.Λ=K.Λ → ∃M≥(1:ℝ),∀ᶠ L:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq}
      {H:ℝ},Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h →
      ∀n<N,∀(Φ:Phases n) (G:Graphs n) (te S:ℝ),outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      0≤S → let T:=time te (tau q L n) S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) →
      (∀s∈Ioo (0:ℝ) S,BootstrapCoarserMaximumTransfer.AtTime h B n Φ G te s M) ∧
        BootstrapFineImpulseInequality.Bound h B n Φ G te S M := by
  dsimp only
  intro q h3 C B r hC hB hcs hu hδ ha hk hw hΛ
  obtain ⟨M,hM,paid⟩:=BootstrapUniformCoupledComparison.eventually_on_prefix hκ hκmax h3 C r hC
  exact ⟨M,hM,paid B hB hcs hu hδ ha hk hw hΛ⟩

end EulerLean.Patch.BootstrapCoupledComparisonOnPaths

import EulerLean.Patch.BootstrapStrictScalarGuards

/-! The scalar supplier fixes its physical lower threshold independently of the
comparison tuple used to establish the geometric and analytic estimates. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapScalarLeadingSupply
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapOutgoingPairReference
open SourceNormalizationJetsC1 BootstrapScatteringDirection BootstrapRegimeComparison
open CurrentWeightedDifferenceIntegral ReceiverShootingPhaseInterval ReceiverFineWeightedIntegral ReceiverMaterialSupremum
open scoped Topology

def Holds (cw Cw ent:ℝ):Prop:=
    ∀{κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4),
      let K:=BootstrapCommonGraphs.selected hκ hκmax
      ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∃ζ₀>0,∀(B:BootstrapRegimeComparison.Constants),B.admissible → C.cstar=1/8 → B.κ=κ → B.Λ=K.Λ →
      ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → BootstrapOriginalLowerData.Matching h n →
      n<N → BootstrapOriginalAdjacentLine.InitialGap h n → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      0≤S → let t:=time te (tau q L n)
      t S≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (t S) →
      (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (t s)) →
      ‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖≤ζ₀ →
      ∀θ:ℝ,Circle.exp θ=turn h (n+1) te → let ψ:=BootstrapSignedSectionTime.phase h n te θ Φ
      let a:=rate h te n Φ
      let σ:=epsilon q L n
      let Δ:=fun v=>(actualDifference q L te n (tags h) Φ v).1.2.1
      let EU:=(errors σ (components q L B.κ B.Λ te S n (tags h) Φ G a)).1
      EU≤Cw-1 ∧ (∀v∈Icc (0:ℝ) S,|weight a v*Δ v|<Cw*σ) ∧
      ∀z∈Icc psiMinus psiPlus,∀k:ℤ,ψ=z+(k:ℝ)*Real.pi →
        ∀v∈Icc ent S,cw*σ<weight a v*Δ v

theorem exists_leading : ∃cw>0,∃Cw>cw,∃ent>0,Holds cw Cw ent:=
  BootstrapStrictScalarGuards.exists_leading

end EulerLean.Patch.BootstrapScalarLeadingSupply

import EulerLean.Patch.BootstrapStoredGrowth

/-! Strict scalar comparison guards, in the literal variables of
Definition 4.1, with all entrance allowances fixed before the orbit. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapStrictScalarGuards
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapOutgoingPairReference
open SourceNormalizationJetsC1 BootstrapScatteringDirection BootstrapRegimeComparison
open CurrentWeightedDifferenceIntegral ReceiverShootingPhaseInterval ReceiverFineWeightedIntegral ReceiverMaterialSupremum
open scoped Topology

theorem exists_leading :
    ∃cw>0,∃Cw>cw,∃ent>0,∀{κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4),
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
        ∀v∈Icc ent S,cw*σ<weight a v*Δ v := by
  obtain ⟨cw,hw,Cw,hW,ent,he,grow⟩:=BootstrapGrowthImprovement.eventually_on_paths
  refine ⟨cw,hw,Cw,hW,ent,he,?_⟩
  intro κ hκ hκmax
  dsimp only
  intro q h3 C r hr hOut hu hδ ha hk
  obtain ⟨Z,hZ,forB⟩:=grow hκ hκmax h3 C r hr hOut hu hδ ha hk
  refine ⟨Z,hZ,?_⟩
  intro B hB hcs hwκ hΛ
  filter_upwards [forB B hB hcs hwκ hΛ,eventually_gt_atTop (0:ℝ)] with L hpre hL
  intro N n hq h H te S Φ G hg hz hm hn gap hd hS hend hc hats hnear θ hθ
  obtain ⟨upper,lower⟩:=hpre hg hz hm hn gap hd hS hend hc hats hnear θ hθ
  have hte:=(BootstrapOutgoingPairGeometry.entry_mem hg hn hd).1
  have eqs:=BootstrapStoredGrowth.identify hg hte hend hc Φ
  refine ⟨BootstrapStoredGrowth.supremum hg hL hte hS hend hc (hats S ⟨hS,le_rfl⟩) upper,?_,?_⟩
  · intro v hv
    obtain ⟨_,hwgt,hD⟩:=eqs v hv
    rw [hwgt,hD]
    exact (upper v hv).trans_lt (mul_lt_mul_of_pos_right (by linarith: Cw-1<Cw) (epsilon_pos hL q n))
  · intro z hI k hk v hv
    obtain ⟨_,hwgt,hD⟩:=eqs v ⟨he.le.trans hv.1,hv.2⟩
    rw [hwgt,hD]
    exact lower z hI k hk v hv

end EulerLean.Patch.BootstrapStrictScalarGuards

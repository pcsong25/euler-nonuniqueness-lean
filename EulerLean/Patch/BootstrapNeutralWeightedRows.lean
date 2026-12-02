import EulerLean.Patch.BootstrapCoupledWeightedCaps
import EulerLean.Patch.BootstrapStoredGrowth
import EulerLean.Patch.BootstrapStoredEntrance

/-! Weighted coarse and impulse suprema on the same true retained paths.
All row coefficients precede the choice of comparison guard heights. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNeutralWeightedRows
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapRegimeComparison
open SourceNormalizationJetsC1 BootstrapReceiverComponentCaps BootstrapCoupledPrice
open scoped Topology

theorem eventually_on_prefix {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      C.cstar=1/8 → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∃D≥(1:ℝ),∀(B:BootstrapRegimeComparison.Constants),B.admissible → B.κ=κ → B.Λ=K.Λ →
      ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → BootstrapOriginalLowerData.Matching h n → n<N →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
      let T:=time te (tau q L n) S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) →
      let v:=values B h n Φ G te S
      let J:=D*(epsilon q L n+(eta q L n)^2)+D*feedback q L n*total v
      (v.impulse:ℝ)≤J ∧ (v.coarse:ℝ)≤J := by
  dsimp only
  intro q h3 C r hr hcs hu hδ ha hk
  obtain ⟨M,hM,source⟩:=BootstrapUniformCoupledComparison.eventually_on_prefix hκ hκmax h3 C r hr.1
  obtain ⟨D,hD,rows⟩:=BootstrapCoupledWeightedCaps.from_rows M (zero_le_one.trans hM)
  refine ⟨D,hD,?_⟩
  intro B hB hκeq hΛ
  have hCs:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hr.1.2.2.2.2.2.2.2.1.le
  filter_upwards [source B hB hcs hu hδ ha hk hκeq hΛ,
    BootstrapStoredEntrance.eventually_small hκ hκmax h3 C r hr hu hδ ha hk B hB hcs hκeq hΛ 1 zero_lt_one,
    BootstrapChartClock.eventually_preentry_clock h3 C B hCs zero_lt_one,
    BootstrapComparisonRateFloor.eventually_rates h3 C hr.1 hu hδ,eventually_ge_atTop (Real.log 8)]
    with L source initial age floor hl
  intro N n hq h H te S Φ G hg hz hm hn hd hS hend hc hats
  let τ:=tau q L n
  have hτ:0<τ:=tau_pos q L n
  have hte:=BootstrapOutgoingPairGeometry.entry_mem hg hn hd
  have hat:=hats S ⟨hS,le_rfl⟩
  have hzAt:At C B h n Φ G te te:=by simpa only [time,mul_zero,add_zero] using hats 0 ⟨le_rfl,hS⟩
  have h0:=initial hg hz hm hn hd hzAt.1 (hzAt.2.1 te ⟨le_rfl,le_rfl⟩)
  have ha₀:te/τ≤1:=(age hg hn te hte (fun t d=>(Option.some.inj (hd.symm.trans d)).le)).le
  obtain ⟨hco,hxi⟩:=source hg hz n hn Φ G te S hd hS hend hc hats
  have hlow (s:ℝ) (hs:s∈Icc (0:ℝ) S):lambda/2≤rate h te n Φ s:=by
    rw [(BootstrapStoredGrowth.identify hg hte.1 hend hc Φ s hs).1]
    have hst:time te τ s≤time te τ S:=add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)
    exact (floor hg ⟨add_nonneg hte.1 (mul_nonneg hτ.le hs.1),hst.trans hend⟩
      (BootstrapCoarserCharts.charts_on_prefix hc le_rfl hst 1)).1
  exact rows h3 hl hS ⟨div_nonneg hte.1 hτ.le,ha₀⟩ hat
    ((ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>hlow s (Ioo_subset_Icc_self hs))) hco hxi
    (by simpa only [one_mul] using h0)

end EulerLean.Patch.BootstrapNeutralWeightedRows

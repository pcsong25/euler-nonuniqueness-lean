import EulerLean.Patch.Proposition51

/-! The two clocks and the large Wiener strip in the original comparison
improve on the same closed chart, with the coefficient chosen after the
physical geometry. These margins apply to every retained graph. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapStrictComparisonSchedule
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open SourceNormalizationJetsC1 BootstrapRegimeComparison BootstrapGrowthComparisonChoice
open WeightedWienerSpace CircularMultiplier

def Bounds {q L:ℝ} {N:ℕ} {hq:1<q} (C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants)
    (h:Pair q L N hq) (H τmax:ℝ) : Prop :=
  (∀n<N,∀te:ℝ,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
    te/tau q L n<B.Cclock*L*((n:ℝ)+2)^2*timeRatio q L n ∧
    ∀S:ℝ,Proposition51.Chart C h n H te S → S<B.Csched*(1+ell q L n)) ∧
  ∀{n:ℕ} {T:ℝ},T∈Icc (0:ℝ) H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
    ∀(j:Fin n) (t:ℝ),t∈Icc (0:ℝ) T → let s:=t/tau q L j
    s<τmax ∧ B.κ/4<B.κ/2-B.Λ*s ∧ ∀G:Graphs n,GraphData B h n G t → ∀(i:Fin 4) (m:Fin 2),
      let η:=eta q L j
      let f:=coefficients (weight (B.κ/4) 1) (G j i m (s/η^2))
      wienerNorm (B.κ-B.Λ*s) 1 f≤B.Cg*η^2 ∧ B.Cg*η^2<2*B.Cg*η^2

theorem eventually_on_regime {q κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) (h3:3≤q) (C:BootstrapRegimeGeometry.Constants)
    (r:Reference) (hr:r.valid C) (hcs:C.cstar=1/8) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) {cw Cw ent A:ℝ} (hcw:0<cw) (hCw:cw<Cw) (hent:0<ent) (hA:1≤A):
    let B:=comparison C hκ hκmax cw Cw ent A
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀ᶠ L:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ},Regime C B r h H → Bounds C B h H K.τStar := by
  let B:=comparison C hκ hκmax cw Cw ent A
  let K:=BootstrapCommonGraphs.selected hκ hκmax
  obtain ⟨hB,hcap⟩:=admissible C hr.1 hκ hκmax hcw hCw hent hA
  have hCs:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hr.1.2.2.2.2.2.2.2.1.le
  have hτ:0<K.τStar:=(BootstrapCommonGraphs.valid hκ hκmax).2.2.2.2.2.2.2.2.1
  have hRef:=hr.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.le
  filter_upwards [BootstrapStrictEventClock.eventually_age h3 C B hCs,
    BootstrapPositiveDeadline.chart_before_deadline h3 C B hu hδ hRef,
    BootstrapStrictGraphGuards.eventually_on_chart hκ hκmax h3 C B hr.1 hB hcs hu hδ ha hk rfl rfl le_rfl,
    BootstrapCoarserClock.eventually_strip h3 C B hr.1 hB hτ,eventually_ge_atTop (Real.log 8)] with L age schedule graph strip hl
  intro N hq h H hg
  constructor
  · intro n hn te hit
    refine ⟨age hg hn hit,?_⟩
    intro S chart
    exact (schedule hg hn hit chart.2.1 chart.2.2).trans_le
      (mul_le_mul_of_nonneg_right hcap (add_nonneg zero_le_one (ell_nonneg h3 hl n)))
  · intro n T ht hc j t htime
    obtain ⟨hshort,hradius⟩:=strip hg ht hc j j.isLt t htime
    exact ⟨hshort,hradius,fun G hg' i m=>graph hg ht hc htime hg' j i m⟩

end EulerLean.Patch.BootstrapStrictComparisonSchedule

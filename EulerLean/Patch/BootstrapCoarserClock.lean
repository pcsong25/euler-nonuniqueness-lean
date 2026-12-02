import EulerLean.Patch.BootstrapChartClock
import EulerLean.Patch.BootstrapDonorSections

/-! A receiver that is still in its chart has consumed arbitrarily little
time on each strictly coarser clock, counting from physical time zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserClock
open Set Filter Scales BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry
open BootstrapRegimeComparison Definition41 BootstrapChartClock
open scoped Topology

theorem eventually_short {q : ℝ} (h3 : 3≤q) (C : BootstrapRegimeGeometry.Constants)
    (B : BootstrapRegimeComparison.Constants) (hCs : 0≤B.Csched+C.Tplus) {ε:ℝ} (hε : 0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H T:ℝ} {r:Reference},
      Regime C B r h H → T∈Icc (0:ℝ) H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      ∀j<n,∀t∈Icc (0:ℝ) T,t/tau q L j<ε := by
  filter_upwards [SourceComparisonShortClock.eventually_finite_schedule h3 hCs hε] with L hclock
  intro N n hq h H T r hg hT hc j hj t ht
  obtain ⟨hn,hbefore⟩:=hc.resolve_left (by decide)
  have hcap : T≤cappedOutgoing C h H n := by
    cases ho:outgoing q L N n H C.hStar C.Rout (tags h) with
    | none => simpa [cappedOutgoing,ho] using hT.2
    | some tout =>
      obtain ⟨ts,hts,hpos,_⟩:=BootstrapDonorSections.predecessor hg hn ho
      simpa [cappedOutgoing,ho] using (hbefore ts hpos).trans hts.2
  have hs := ((ht.2.trans hcap).trans (capped_outgoing_le hg hclock.1 hn.le)).trans
    (mul_le_mul_of_nonneg_left (OriginalSectionSchedule.le_inclusive h3 hclock.1 n N) hCs)
  exact hclock.2.2 j n N hj t ht.1 hs

theorem eventually_strip {q : ℝ} (h3 : 3≤q) (C : BootstrapRegimeGeometry.Constants)
    (B : BootstrapRegimeComparison.Constants) (hC : C.positive) (hB : B.admissible)
    {τStar:ℝ} (hτ : 0<τStar) :
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H T:ℝ} {r:Reference},
      Regime C B r h H → T∈Icc (0:ℝ) H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      ∀j<n,∀t∈Icc (0:ℝ) T,t/tau q L j<τStar ∧ B.κ/4<B.κ/2-B.Λ*(t/tau q L j) := by
  have hκ:=hB.2.2.2.2.2.1
  have hΛ:=hB.2.2.2.2.2.2.2.1
  have hCs:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hC.2.2.2.2.2.2.2.1.le
  have hε:=lt_min hτ (div_pos hκ (mul_pos (by norm_num : (0:ℝ)<4) hΛ))
  filter_upwards [eventually_short h3 C B hCs hε] with L hshort
  intro N n hq h H T r hg hT hc j hj t ht
  have he:=lt_min_iff.mp (hshort hg hT hc j hj t ht)
  have hh:=(lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) hΛ)).mp he.2
  exact ⟨he.1,by linarith only [hh]⟩

end EulerLean.Patch.BootstrapCoarserClock

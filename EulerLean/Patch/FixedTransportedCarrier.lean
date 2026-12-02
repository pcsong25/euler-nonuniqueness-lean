import EulerLean.Patch.TransportedCarrierLimit
import EulerLean.Patch.ShortTimeTransportCarrier
import EulerLean.Euler.RestartedIntervalFlow
import Mathlib.Topology.Sequences

/-!
# Actual closed fixed-ball carriers and restart propagation

A good physical prefix requires the SAME actual transported density to
vanish AE outside one fixed closed ball at EVERY earlier physical time.
The original RLF and initial L1 datum derive actual strong L1 classes.
The proved raw L1 carrier-limit theorem with CONSTANT centers therefore
makes the good-prefix set closed and compact. No pointwise density limit,
centroid/first-moment information or future carrier is assumed.

At an endpoint with a strictly smaller fixed carrier, the actual restarted
RLF and exact transport retain the original field/maps/density. A genuine
local physical speed bound and the proved active-trajectory first-exit
lemma provide a positive right extension, without a time-scaling factor.

The final generic propagation theorem constructs a positive initial good
prefix, takes its ACTUAL compact maximum, and contradicts maximality by
that true restart extension. Its endpoint-improvement hypothesis is an
explicit conditional calculus interface; the prescribed-patch application
must derive it from genuine nonlinear uniqueness and an actual interior
analytic carrier. No PDE, uniqueness or concentration claim is made by
this generic leaf, and no hidden hitting-time/closure oracle is supplied.
-/

noncomputable section
namespace EulerLean.Patch.FixedTransportedCarrier
open Set Filter MeasureTheory
open scoped Topology

def goodTimes (T r : ℝ) (b : Plane) (μ : ℝ → Plane → ℝ) : Set (Icc (0 : ℝ) T) :=
  {τ | ∀ t ∈ Icc (0 : ℝ) (τ : ℝ), ∀ᵐ x ∂(volume : Measure Plane),
    x ∉ Metric.closedBall b r → μ t x = 0}

theorem isClosed_goodTimes {T r : ℝ} {b : Plane} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X) (h1 : MemLp μ₀ 1 volume) :
    IsClosed (goodTimes T r b μ) := by
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Integrable (μ t) volume :=
    memLp_one_iff_integrable.mp
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htransport h1 t ht).1
  apply IsSeqClosed.isClosed
  intro ts τ hts hlim
  have hreal : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 (τ : ℝ)) :=
    (continuous_subtype_val.tendsto τ).comp hlim
  have hend := CenteredCarrierLimit.closed_carrier_of_l1_limit
    (fun n => hm (ts n) (ts n).property) (hm τ τ.property)
    (TransportedCarrierLimit.integral_norm_sub_tendsto_zero hflow htransport h1
      τ.property (fun n => (ts n).property) hreal) tendsto_const_nhds
    (fun n => hts n (ts n) ⟨(ts n).property.1,le_rfl⟩)
  intro t ht
  by_cases he : t = (τ : ℝ)
  · subst t
    exact hend
  · have hlt : t < (τ : ℝ) := lt_of_le_of_ne ht.2 he
    obtain ⟨n,hn⟩ := (hreal.eventually (lt_mem_nhds hlt)).exists
    exact hts n t ⟨ht.1,hn.le⟩

theorem isCompact_goodTimes {T r : ℝ} {b : Plane} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X) (h1 : MemLp μ₀ 1 volume) :
    IsCompact (goodTimes T r b μ) := (isClosed_goodTimes hflow htransport h1).isCompact

theorem exists_right_extension {T t₀ ρ r U : ℝ} {b : Plane}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) T) (ht₀T : t₀ < T)
    (hρ : 0 ≤ ρ ∧ ρ < r) (hU : 0 ≤ U)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b ρ → μ t₀ x = 0)
    (hspeed : ∀ t ∈ Icc t₀ T, ∀ x ∈ Metric.closedBall b r, ‖u t x‖ ≤ U) :
    ∃ δ > 0, t₀+δ ≤ T ∧ ∀ t ∈ Icc t₀ (t₀+δ), ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall b r → μ t x = 0 := by
  let D := T-t₀
  have hD : 0 < D := sub_pos.mpr ht₀T
  have hEnd : t₀+D ≤ T := by dsimp only [D]; linarith
  have hrestart := Flow.RestartedIntervalFlow.regularFlow hflow ht₀.1 hD.le hEnd
  have htr := Flow.RestartedIntervalFlow.exactTransport hflow ht₀.1 hD.le hEnd htransport
  let δ := min D ((r-ρ)/(2*(U+1)))
  have hden : 0 < 2*(U+1) := by positivity
  have hδ : 0 < δ := lt_min hD (div_pos (sub_pos.mpr hρ.2) hden)
  have hδD : δ ≤ D := min_le_left _ _
  have hsmall : ρ+U*δ < r := by
    have hh := (le_div_iff₀ hden).mp (min_le_right D ((r-ρ)/(2*(U+1))))
    change δ*(2*(U+1)) ≤ r-ρ at hh
    nlinarith only [hh,hδ.le,hρ.2]
  have hh := ShortTimeTransportCarrier.fixed_carrier hrestart htr ⟨hδ.le,hδD⟩ hρ hU hs
    (by
      intro s hs x hx
      exact hspeed (t₀+s) ⟨by linarith only [hs.1],by linarith only [hs.2,hδD,hEnd]⟩ x hx)
    hsmall
  refine ⟨δ,hδ,by linarith only [hδD,hEnd],?_⟩
  intro t ht
  have hts : t-t₀ ∈ Icc (0 : ℝ) δ := ⟨sub_nonneg.mpr ht.1,by linarith only [ht.2]⟩
  filter_upwards [hh (t-t₀) hts] with x hx
  intro hout
  have hzero := hx (fun hin => hout (Metric.closedBall_subset_closedBall
    (by nlinarith only [mul_le_mul_of_nonneg_left hts.2 hU,hsmall.le]) hin))
  simpa only [Flow.RestartedIntervalFlow.density,add_sub_cancel] using hzero

theorem carrier_of_prefix_improvement {T ρ₀ ρ r U : ℝ} {b : Plane}
    (hT : 0 < T) (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ < r) (hρ : 0 ≤ ρ ∧ ρ < r) (hU : 0 ≤ U)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X) (h1 : MemLp μ₀ 1 volume)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b ρ₀ → μ₀ x = 0)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall b r, ‖u t x‖ ≤ U)
    (hImprove : ∀ s > 0, s ≤ T →
      (∀ t ∈ Icc (0 : ℝ) s, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall b r → μ t x = 0) →
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b ρ → μ s x = 0) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall b r → μ t x = 0 := by
  let δ := min T ((r-ρ₀)/(2*(U+1)))
  have hden : 0 < 2*(U+1) := by positivity
  have hδ : 0 < δ := lt_min hT (div_pos (sub_pos.mpr hρ₀.2) hden)
  have hδT : δ ≤ T := min_le_left _ _
  have hsmall : ρ₀+U*δ < r := by
    have hh := (le_div_iff₀ hden).mp (min_le_right T ((r-ρ₀)/(2*(U+1))))
    change δ*(2*(U+1)) ≤ r-ρ₀ at hh
    nlinarith only [hh,hδ.le,hρ₀.2]
  have hinitial := ShortTimeTransportCarrier.fixed_carrier hflow htransport
    ⟨hδ.le,hδT⟩ hρ₀ hU hs (fun t ht => hspeed t ⟨ht.1,ht.2.trans hδT⟩) hsmall
  let δ' : Icc (0 : ℝ) T := ⟨δ,hδ.le,hδT⟩
  have hδgood : δ' ∈ goodTimes T r b μ := by
    intro t ht
    filter_upwards [hinitial t ht] with x hx
    intro hout
    exact hx (fun hin => hout (Metric.closedBall_subset_closedBall
      (by nlinarith only [mul_le_mul_of_nonneg_left ht.2 hU,hsmall.le]) hin))
  obtain ⟨τ,hτgood,hmax⟩ := (isCompact_goodTimes hflow htransport h1).exists_isMaxOn
    ⟨δ',hδgood⟩ continuous_subtype_val.continuousOn
  have hτ : 0 < (τ : ℝ) := hδ.trans_le (hmax hδgood)
  have he : (τ : ℝ) = T := by
    apply le_antisymm τ.property.2
    by_contra hn
    have hτT : (τ : ℝ) < T := lt_of_not_ge hn
    have hend := hImprove τ hτ τ.property.2 hτgood
    obtain ⟨ε,hε,hεT,hExt⟩ := exists_right_extension τ.property hτT hρ hU
      hflow htransport hend (fun t ht => hspeed t ⟨τ.property.1.trans ht.1,ht.2⟩)
    let τ' : Icc (0 : ℝ) T := ⟨(τ : ℝ)+ε,by linarith only [τ.property.1,hε],hεT⟩
    have hτ'good : τ' ∈ goodTimes T r b μ := by
      intro t ht
      by_cases hb : t ≤ (τ : ℝ)
      · exact hτgood t ⟨ht.1,hb⟩
      · exact hExt t ⟨(lt_of_not_ge hb).le,ht.2⟩
    have hh : (τ : ℝ)+ε ≤ (τ : ℝ) := hmax hτ'good
    linarith only [hh,hε]
  intro t ht
  exact hτgood t ⟨ht.1,by simpa only [he] using ht.2⟩

end EulerLean.Patch.FixedTransportedCarrier

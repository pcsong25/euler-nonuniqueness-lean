import EulerLean.Patch.TransportedCanonicalReference
import EulerLean.Patch.ShortTimeTransportCarrier
import EulerLean.Patch.SourceEssentialSupport
import EulerLean.Patch.StoppedHierarchySeparation

/-!
# A genuine positive initial hierarchy-carrier interval

Source PDF pp.28--30, initialization of the common stopped geometry.
Initial half-radius configuration carriers and the original canonical
transport produce ONE positive prefix before ALL finite tags and times.
The existing active-trajectory barrier and genuine inverse MP transfer
give current carriers. The actual pointwise reference is constructed by
the all-label canonical flow; it is not evaluated at an exceptional RLF
label. Both field and reference speeds use initial L1-plus-Lq data.

A strict unused quarter-radius margin puts the TRUE density-measure
support inside the OPEN configuration ball. No future carrier, reference
ODE, good-prefix certificate or concentration estimate is an input.
The initial prefix may depend on N. Uniform stopped continuation and
simultaneous growth remain separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.InitialHierarchyCarrier
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

theorem exists_positive_prefix {T q L δ M : ℝ} (hT : 0 < T) (hq : 2 < q)
    (hL : 0 ≤ L) (hδ : 0 < δ) (N : ℕ)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (hM : (eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hInitial : ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Scales.R L k : Plane) (δ*Scales.R L k/2) → μ₀ k j y=0) :
    ∃ τ > 0, τ ≤ T ∧ ∀ t ∈ Icc (0 : ℝ) τ, ∀ k ≤ N, ∀ j,
      (∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall
        (TransportedCanonicalReference.reference T Ω t+(Scales.R L k : Plane))
        (3*δ*Scales.R L k/4) → μ k j t y=0) ∧
      SourceEssentialSupport.essentialSupport (μ k j t) ⊆ Metric.ball
        (TransportedCanonicalReference.reference T Ω t+(Scales.R L k : Plane)) (δ*Scales.R L k) := by
  let U := (kernelConjugateConstant q+1)*M
  have hM0 : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans hM
  have hU : 0 ≤ U := mul_nonneg (by linarith [kernelConjugateConstant_nonneg q]) hM0
  have hQ : MemLp Ω₀ (ENNReal.ofReal q) volume :=
    Flow.RegularFlowStrongTransport.memLp_of_one_top hΩ1 hΩTop (by linarith)
  have hSpeed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) : ‖canonicalVelocity (Ω t) x‖ ≤ U := by
    have hc1 := Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hΩ1 t ht
    have hcQ := Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hQ t ht
    apply norm_canonicalVelocity_le_of_norms_le hq hc1.1 hcQ.1
    simpa only [hc1.2,hcQ.2] using hM
  have hRef := TransportedCanonicalReference.bounds hT hq hflow hΩtr hΩ1 hΩTop hM
  let τ := min T (δ*Scales.R L N/(8*(U+1)))
  have hDen : 0 < 8*(U+1) := by positivity
  have hτ : 0 < τ := lt_min hT (div_pos (mul_pos hδ (Scales.R_pos L N)) hDen)
  have hτT : τ ≤ T := min_le_left _ _
  have hTime : 8*(U+1)*τ ≤ δ*Scales.R L N := by
    have hh := (le_div_iff₀ hDen).mp (min_le_right T (δ*Scales.R L N/(8*(U+1))))
    nlinarith only [hh]
  have hSmall (k : ℕ) (hk : k ≤ N) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) :
      2*U*t ≤ δ*Scales.R L k/4 := by
    have hRadius := mul_le_mul_of_nonneg_left (StoppedHierarchySeparation.radius_antitone hL hk) hδ.le
    have hUt := mul_le_mul_of_nonneg_left ht.2 hU
    nlinarith only [hTime,hRadius,hUt,hτ.le]
  refine ⟨τ,hτ,hτT,?_⟩
  intro t ht k hk j
  have hR : 0 < δ*Scales.R L k := mul_pos hδ (Scales.R_pos L k)
  have hFixed := ShortTimeTransportCarrier.fixed_carrier
    (ρ := δ*Scales.R L k/2) (R := δ*Scales.R L k) (c := (Scales.R L k : Plane))
    hflow (htr k hk j)
    ⟨hτ.le,hτT⟩ ⟨(half_pos hR).le,by linarith only [hR]⟩ hU (hInitial k hk j)
    (fun s hs x _ => hSpeed s ⟨hs.1,hs.2.trans hτT⟩ x)
    (by have hh := hSmall k hk τ ⟨hτ.le,le_rfl⟩; nlinarith only [hh,hR,hU,hτ.le]) t ht
  have hZ := (hRef.2.2.2 t ⟨ht.1,ht.2.trans hτT⟩).2.2
  have hCarrier : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall
      (TransportedCanonicalReference.reference T Ω t+(Scales.R L k : Plane))
      (3*δ*Scales.R L k/4) → μ k j t y=0 := by
    filter_upwards [hFixed] with y hy hout
    apply hy
    intro hin
    apply hout
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hTriangle : ‖y-(TransportedCanonicalReference.reference T Ω t+(Scales.R L k : Plane))‖ ≤
        ‖y-(Scales.R L k : Plane)‖+‖TransportedCanonicalReference.reference T Ω t‖ := by
      simpa only [sub_add_eq_sub_sub,add_comm] using
        norm_sub_le (y-(Scales.R L k : Plane)) (TransportedCanonicalReference.reference T Ω t)
    have hIn : ‖y-(Scales.R L k : Plane)‖ ≤ δ*Scales.R L k/2+U*t := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
    have hh := hSmall k hk t ht
    change ‖TransportedCanonicalReference.reference T Ω t‖ ≤ U*t at hZ
    linarith only [hTriangle,hIn,hZ,hh]
  refine ⟨hCarrier,?_⟩
  have hm := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow
    (htr k hk j) (h1 k hk j) t ⟨ht.1,ht.2.trans hτT⟩).1
  exact (SourceEssentialSupport.support_subset_closed hm.aestronglyMeasurable Metric.isClosed_closedBall
    hCarrier).trans (Metric.closedBall_subset_ball (by linarith only [hR]))

end EulerLean.Patch.InitialHierarchyCarrier

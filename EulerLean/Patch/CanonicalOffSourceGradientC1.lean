import EulerLean.Patch.OffSourceGradientC1
import EulerLean.Euler.IntervalCanonicalFieldRegularity

/-!
# Genuine material C1 gradients for actual bounded canonical transport

Source PDF p.31, the first temporal regularity of each transported tag's
off-source field. The SAME actual canonical RLF transports the total
vorticity and the signed or unsigned tag. Initial total L1/L-infinity
membership gives true current memberships and conserved norms, then the
existing strong L1/L3 transport and singular-convolution stability prove
joint continuity of the actual canonical velocity. Its finite coarse
speed is also derived, before applying the operator transport FTC.

Thus no velocity continuity, speed, strong current density path, rate
continuity, temporal gradient derivative or material budget is an input.
The genuine compact active pole gap and actual observer AC/interior C1
remain geometric hypotheses. The original tag's actual spatial gradient
along that observer is C1 and has the literal D²K[a'-u] integral as its
derivative at EVERY interior time. No endpoint jet, higher time derivative
or joint C-infinity exterior regularity is asserted.
-/

noncomputable section
namespace EulerLean.Patch.CanonicalOffSourceGradientC1
open Set Filter MeasureTheory Euler OffSourceGradientOperatorTransport
open scoped ENNReal Topology

theorem gradient_c1 {T : ℝ} (hT : 0 < T)
    {K : Set (Plane × Plane)} (hK : IsCompact K) (hgap : K ⊆ OffSourceGradientTransport.offDiagonal)
    {a : ℝ → Plane} (ha : AbsolutelyContinuousOnInterval a 0 T) (haC1 : ContDiffOn ℝ 1 a (Ioo 0 T))
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ y ∂(volume : Measure Plane), μ t y ≠ 0 → (a t,y) ∈ K) :
    ContinuousOn (materialRate a μ (fun t => canonicalVelocity (Ω t))) (Ioo 0 T) ∧
      (∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt
        (fun s => fderiv ℝ (canonicalVelocity (μ s)) (a s))
        (materialRate a μ (fun s => canonicalVelocity (Ω s)) t) t) ∧
      ContDiffOn ℝ 1 (fun s => fderiv ℝ (canonicalVelocity (μ s)) (a s)) (Ioo 0 T) := by
  have h3₀ : MemLp Ω₀ 3 volume := by
    simpa using Flow.RegularFlowStrongTransport.memLp_of_one_top hΩ1 hΩTop (by norm_num : (1 : ℝ) ≤ 3)
  have h1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : MemLp (Ω t) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hΩ1 t ht).1
  have h3 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : MemLp (Ω t) 3 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr h3₀ t ht).1
  have hTop (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : MemLp (Ω t) ⊤ volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hΩTop t ht).1
  have hc1 : Continuous (fun t : Icc (0 : ℝ) T => (h1 t t.property).toLp (Ω t)) :=
    Flow.RegularFlowStrongTransport.continuous_toLp_one hflow hΩtr hΩ1
  let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hc3 : Continuous (fun t : Icc (0 : ℝ) T => (h3 t t.property).toLp (Ω t)) :=
    Flow.RegularFlowStrongTransport.continuous_toLp_three hflow hΩtr hΩ1 hΩTop
  have hu := IntervalCanonicalFieldRegularity.continuousOn_spacetime h1 h3 hc1 hc3 hTop
  let M := (eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ ⊤ volume).toReal
  have hM : ∀ t ∈ Icc (0 : ℝ) T,
      (eLpNorm (Ω t) 1 volume).toReal+(eLpNorm (Ω t) ⊤ volume).toReal ≤ M := by
    intro t ht
    rw [(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hΩ1 t ht).2,
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hΩTop t ht).2]
  have hb := IntervalCanonicalFieldRegularity.field_bounds hT.le h1 hTop hM
  have hh := OffSourceGradientC1.gradient_c1 hT hK hgap ha haC1 hflow htr hμ₀ hc hμ hu hb.1 hb.2.2.1 hTube
  exact ⟨hh.1,hh.2.2.2⟩

end EulerLean.Patch.CanonicalOffSourceGradientC1

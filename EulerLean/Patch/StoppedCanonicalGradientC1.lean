import EulerLean.Patch.StoppedHierarchyTube
import EulerLean.Patch.CanonicalOffSourceGradientC1

/-!
# Actual interior C1 gradients from the stopped canonical geometry

Source: PDF pages30--32, off-source material differentiation. The actual
closed-time observer/reference continuity and CURRENT stopped carriers
CONSTRUCT the compact active off-pole tube; none is supplied as an oracle.
The SAME canonical RLF transports both total vorticity and the tag.
Initial total1/top yields the true velocity continuity and finite speed,
and actual tag transport yields its strongL1 path before rate continuity
and the original operator FTC prove EVERY-interior-time differentiation.

No velocity/rate continuity, current density norm, matrix derivative,
endpoint observer jet, inverse-map point continuity or future PDE is an
input. The observer's interior C1 and stopped localization are actual
geometric data. No reference-trajectory ODE or joint spacetime C-infinity
is inferred from these hypotheses.
-/

noncomputable section
namespace EulerLean.Patch.StoppedCanonicalGradientC1
open Set MeasureTheory Euler OffSourceGradientOperatorTransport
open scoped ENNReal

theorem gradient_c1 {T L δ:ℝ} (hT:0<T) (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) {n k:ℕ} (hnk:n≠k)
    {a Z:ℝ→Plane} (ha:AbsolutelyContinuousOnInterval a 0 T)
    (haC1:ContDiffOn ℝ 1 a (Ioo 0 T)) (hZ:ContinuousOn Z (Icc (0:ℝ) T))
    (hobs:∀t∈Icc (0:ℝ) T,a t∈Metric.closedBall
      (Z t+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htr:Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀:Integrable μ₀ volume) (hc:HasCompactSupport μ₀)
    (hμ:AEStronglyMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hcarrier:∀t∈Icc (0:ℝ) T,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ t y=0):
    ContinuousOn (materialRate a μ (fun t=>canonicalVelocity (Ω t))) (Ioo 0 T) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt
        (fun s=>fderiv ℝ (canonicalVelocity (μ s)) (a s))
        (materialRate a μ (fun s=>canonicalVelocity (Ω s)) t) t) ∧
      ContDiffOn ℝ 1 (fun s=>fderiv ℝ (canonicalVelocity (μ s)) (a s)) (Ioo 0 T):=by
  have haC:ContinuousOn a (Icc (0:ℝ) T):=by
    simpa only [uIcc_of_le hT.le] using ha.continuousOn
  obtain ⟨K,hK,hgap,hTube⟩:=StoppedHierarchyTube.exists_compact_active_tube
    hL hδ hδmax hnk haC hZ hobs hcarrier
  exact CanonicalOffSourceGradientC1.gradient_c1 hT hK hgap ha haC1
    hflow hΩtr hΩ1 hΩTop htr hμ₀ hc hμ hTube

end EulerLean.Patch.StoppedCanonicalGradientC1

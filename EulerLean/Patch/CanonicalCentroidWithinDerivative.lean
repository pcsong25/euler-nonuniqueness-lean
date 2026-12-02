import EulerLean.Patch.CanonicalCentroidC1
import EulerLean.Foundation.ClosedIntervalDerivative

/-!
# Actual centroid jets within the original closed time interval

Source PDF pp.30--32. The SAME original canonical RLF/total and tag
transport derive genuine velocity-average integrability, its CLOSED
continuity and centroid AC/interior jets. Actual AC FTC comes FIRST;
closed-interval derivative calculus then gives the original centroid's
HasDerivWithinAt and derivWithin at EVERY closed time, including endpoints.
These are derivatives WITHIN Icc, not global derivatives of arbitrary
outside-slab values. No endpoint material Jacobian or full Lemma4.2 is
claimed, and no incoming rate, continuity, integral or jet is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalCentroidWithinDerivative
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem at_closed_time {T : ℝ} (hT : 0<T)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X)
    (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {μ : ℝ→Plane→ℝ} {μ₀ : Plane→ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))) :
    ∀ t∈Icc (0:ℝ) T,
      Integrable (fun x:Plane=>μ t x • canonicalVelocity (Ω t) x) volume ∧
      HasDerivWithinAt (centroid μ) (centroidRate μ (fun s=>canonicalVelocity (Ω s)) t) (Icc 0 T) t ∧
      derivWithin (centroid μ) (Icc 0 T) t=centroidRate μ (fun s=>canonicalVelocity (Ω s)) t := by
  have hData:=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop htr h1 hc hμ
  have hRateI : Integrable (centroidRate μ (fun s=>canonicalVelocity (Ω s)))
      ((volume:Measure ℝ).restrict (Icc 0 T)):=hData.1.integrableOn_compact isCompact_Icc
  have hJet : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (centroid μ) (centroidRate μ (fun s=>canonicalVelocity (Ω s)) t) t:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun t ht=>hData.2.2.2.1 t ht)
  have hFTC:=PlanarACIntegralEquation.eq_integral hT.le hData.2.1 hRateI hJet
  have hWithin:=ClosedIntervalDerivative.of_integral_eq hT.le hData.1 hFTC
  intro t ht
  exact ⟨hData.2.2.1 t ht,hWithin t ht,(hWithin t ht).derivWithin (uniqueDiffOn_Icc hT t ht)⟩

end EulerLean.Patch.CanonicalCentroidWithinDerivative

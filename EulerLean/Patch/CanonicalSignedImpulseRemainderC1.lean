import EulerLean.Patch.CanonicalSignedImpulseDynamicsC1
import EulerLean.Patch.SourceGroupedImpulseRemainder

/-!
# Actual generated-impulse derivative with the grouped neutral-pair remainder

Source PDF43--44, the pointwise input before the Gronwall step for (5.5).
The SAME original canonical-total/tag transport and ordinary initial data
first produce the TRUE raw signed-impulse derivative, not an assigned ODE.
Actual current probability/Top data follow from the genuine original
inverse-measure-preserving transport and the INITIAL probability data.

At the queried interior physical time, ONE honest convex region contains
the base and a genuine common AE carrier ball. The literal hardcoded
exterior has actual ambient C2 and an actual Hessian cap at EVERY point
of that whole region. The proved static grouped remainder then applies
to the SAME actual weighted integrals and centroids. The output bounds
norm(Iprime-DV(base)I) by H*abs(Gamma) times BOTH pair products and ALL four
actual variances. The linear generated-impulse term is retained.

No current norm/probability, desired impulse/rate/error law, segment
clearance, initial-zero or growth certificate is supplied. There is no
clock/frame restart, phase choice, endpoint ordinary derivative, temporal
pair-growth estimate, Gronwall/scales or full (5.5)/(5.14) conclusion.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalSignedImpulseRemainderC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField
open scoped ENNReal Topology

/-- Genuine original-flow dynamics and actual current probabilities give
an actual derivative remainder while retaining both neutral pair products. -/
theorem bound_at {T:ℝ} (hT:0<T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (Γ:ℝ) (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ i x) (hmass:∀i,(∫x:Plane,μ₀ i x)=1) :
    let w:=fun i=>Γ*strength i
    let ω:=ClusterVarianceDynamics.clusterVorticity w μ
    let V:=ClusterVarianceDynamics.exteriorField w μ (fun t=>canonicalVelocity (Ω t))
    let I:=centroid ω
    ∀{t:ℝ},t∈Ioo (0:ℝ) T→∀{S:Set Plane} {H:ℝ} {d:Plane} {R:ℝ},
      Convex ℝ S→(∀z∈S,ContDiffAt ℝ 2 (V t) z)→
      (∀z∈S,‖fderiv ℝ (fderiv ℝ (V t)) z‖≤H)→0≤R→
      (∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall d R→μ i t x=0)→
      Metric.closedBall d R⊆S→∀{b:Plane},b∈S→
      let y:=fun i=>CorrectedEnergyStatic.center (μ i t)
      HasDerivAt I (centroidRate ω V t) t ∧
      ‖deriv I t-fderiv ℝ (V t) b (I t)‖≤H*|Γ| *
        (‖GeneralPairs.d₁ y‖*(‖GeneralPairs.m₁ y-b‖+‖GeneralPairs.d₁ y‖)+
          ‖GeneralPairs.d₂ y‖*(‖GeneralPairs.m₂ y-b‖+‖GeneralPairs.d₂ y‖)+
          ∑i:Fin 4,CorrectedEnergyStatic.variance (μ i t)) := by
  dsimp only
  let w:=fun i=>Γ*strength i
  let ω:=ClusterVarianceDynamics.clusterVorticity w μ
  let V:=ClusterVarianceDynamics.exteriorField w μ (fun t=>canonicalVelocity (Ω t))
  obtain ⟨_,_,_,_,_,hD,_⟩:=CanonicalSignedImpulseDynamicsC1.four_tag
    hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀ htr h1 hTop hc hμ
  intro t ht S H d R hS hSmooth hH hR hCarrier hSub b hb
  have hCurrent (i:Fin 4):=IntervalClusterEnergy.transported_patch_properties
    hT hflow (htr i) (h1 i) (hTop i) (hpos i) (hmass i) (Ioo_subset_Icc_self ht)
  have hBound:=SourceGroupedImpulseRemainder.four_tag hS hSmooth hH
    (fun i=>(hCurrent i).2.1) (fun i=>(hCurrent i).2.2.1) (fun i=>(hCurrent i).2.2.2)
    hR hCarrier hSub hb Γ
  refine ⟨hD t ht,?_⟩
  rw [(hD t ht).deriv]
  exact hBound.2.2.2.2.2

end EulerLean.Patch.CanonicalSignedImpulseRemainderC1

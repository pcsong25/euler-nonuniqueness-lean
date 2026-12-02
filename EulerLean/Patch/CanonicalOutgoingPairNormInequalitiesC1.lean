import EulerLean.Patch.CanonicalOutgoingPairComparisonC1
import EulerLean.Patch.CanonicalOutgoingPairErrorRegularityC1

/-!
# Actual outgoing pair norm inequalities on the same contained interval

Source PDF41--42, the two scalar rows of (5.6). Genuine original
canonical transport and the SAME retained fixed-rotation reference give
four complex error paths and their closed AC. The zero-safe AE derivative
bounds for their SUMS of norms combine with actual one-query comparison
at every interior time. All original normalized variances and caps remain
literal quantities; no quantitative envelope, cost, growth or nonexit is
assumed. Geometry and whole-region caps are honest stopped-interval data.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalOutgoingPairNormInequalitiesC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField
open SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem source_data {T d Γ τ S tin:ℝ} (hT:0<T) (hd:0<d) (hΓ:0<Γ)
    (hτ:τ=d^2/Γ) (hS:0≤S) (htin:0≤tin) (hEnd:tin+τ*S≤T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ i x)
    (hmass:∀i,(∫x:Plane,μ₀ i x)=1)
    {K a:ℝ} (hK:16≤K) (ha:a<0) (u:ℝ→VortexState)
    (hu:∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)
    (hA₀:Intrinsic.A (u 0).1 (u 0).2=1) (hV₀:ActualSaddle.V (u 0).1 (u 0).2=0)
    (hU₀:0<ActualSaddle.U (u 0).1 (u 0).2) (hC₀:0<Intrinsic.C (u 0).1 (u 0).2)
    (hR₀:Intrinsic.R (u 0).1 (u 0).2=8*K^2)
    (_hDir:OutgoingAsymptotics.outDirection u=1) (qrot:Circle)
    {ap:ℝ} (hap:0<ap) (hapmax:ap≤1/2) (r D A H:ℝ→ℝ)
    (hSizes:∀s∈Ioo (0:ℝ) S,0<r s ∧ r s≤ap/8 ∧ 4≤D s ∧ D s≤(K+s)/2)
    (hPair:∀s∈Ioo (0:ℝ) S,
      let ν:=SourceNormalizationExteriorC1.components tin τ d μ
      let y:=fun v i=>TransportMoment.centroid (ν i) v
      (ap≤‖GeneralPairs.d₁ (y s)‖ ∧ ‖GeneralPairs.d₁ (y s)‖≤2) ∧
      (ap≤‖GeneralPairs.d₂ (y s)‖ ∧ ‖GeneralPairs.d₂ (y s)‖≤2) ∧ D s≤‖GeneralPairs.q (y s)‖)
    (hCarrier:∀s∈Ioo (0:ℝ) S,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (TransportMoment.centroid (μ i) (time tin τ s)) (d*r s)→μ i (time tin τ s) x=0)
    (W:ℝ→Set Plane) (hW:∀s∈Ioo (0:ℝ) S,Convex ℝ (W s))
    (hObs:∀s∈Ioo (0:ℝ) S,∀i:Fin 4,
      Metric.closedBall (TransportMoment.centroid (μ i) (time tin τ s)) (2*(d*r s))⊆W s)
    (hRefMem:∀s∈Ioo (0:ℝ) S,
      CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin (time tin τ s)∈W s)
    (hC:∀s∈Ioo (0:ℝ) S,∀x∈W s,ContDiffAt ℝ 2
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s)) x)
    (hA:∀s∈Ioo (0:ℝ) S,∀x∈W s,‖fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s)) x‖≤A s)
    (hH:∀s∈Ioo (0:ℝ) S,∀x∈W s,‖fderiv ℝ (fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s))) x‖≤H s):
    let ν:=SourceNormalizationExteriorC1.components tin τ d μ
    let y:=fun s i=>TransportMoment.centroid (ν i) s
    let c:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin
    let z:=SourceArcCenteredReference.reference qrot u
    let δd₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
    let δd₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
    let δm₁:=fun s=>GeneralPairs.m₁ (y s)-d⁻¹ • c (time tin τ s)-GeneralPairs.m₁ (z s)
    let δm₂:=fun s=>GeneralPairs.m₂ (y s)-d⁻¹ • c (time tin τ s)-GeneralPairs.m₂ (z s)
    let Ev:=fun s=>‖δd₁ s‖+‖δd₂ s‖
    let Em:=fun s=>‖δm₁ s‖+‖δm₂ s‖
    let Vsum:=fun s=>∑i,CorrectedEnergyStatic.variance (ν i s)
    let BV:=fun s=>(192/(D s)^3)*Ev s+(768/(D s)^4)*Em s+
      (67584/(D s)^4)*Vsum s+2*(τ*A s)+(τ*d*H s)*Vsum s
    let BM:=fun s=>(1/ap^2+20/(D s)^2)*Ev s+(64/(D s)^3)*Em s+
      (1024/ap^3+τ*d*H s/2)*Vsum s+(τ*A s)*(4*(K+s)+Em s)
    (∀s∈Icc (0:ℝ) S,∀i,
      Integrable (fun x:Plane=>μ i (time tin τ s) x • x) volume ∧
      Integrable (fun x:Plane=>ν i s x • x) volume ∧
      y s i=d⁻¹ • TransportMoment.centroid (μ i) (time tin τ s)) ∧
    (∀f∈({δd₁,δd₂,δm₁,δm₂}:Set (ℝ→Plane)),
      AbsolutelyContinuousOnInterval f 0 S ∧
      ∀s∈Ioo (0:ℝ) S,HasDerivAt f (deriv f s) s) ∧
    AbsolutelyContinuousOnInterval Ev 0 S ∧ AbsolutelyContinuousOnInterval Em 0 S ∧
    (∀s:ℝ,0≤Ev s ∧ 0≤Em s) ∧
    (∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),deriv Ev s≤2*BV s) ∧
    ∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),deriv Em s≤2*BM s:=by
  dsimp only
  let ν:=SourceNormalizationExteriorC1.components tin τ d μ
  let y:=fun s i=>TransportMoment.centroid (ν i) s
  let c:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin
  let z:=SourceArcCenteredReference.reference qrot u
  let δd₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
  let δd₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
  let δm₁:=fun s=>GeneralPairs.m₁ (y s)-d⁻¹ • c (time tin τ s)-GeneralPairs.m₁ (z s)
  let δm₂:=fun s=>GeneralPairs.m₂ (y s)-d⁻¹ • c (time tin τ s)-GeneralPairs.m₂ (z s)
  let Ev:=fun s=>‖δd₁ s‖+‖δd₂ s‖
  let Em:=fun s=>‖δm₁ s‖+‖δm₂ s‖
  let Vsum:=fun s=>∑i,CorrectedEnergyStatic.variance (ν i s)
  let BV:=fun s=>(192/(D s)^3)*Ev s+(768/(D s)^4)*Em s+
      (67584/(D s)^4)*Vsum s+2*(τ*A s)+(τ*d*H s)*Vsum s
  let BM:=fun s=>(1/ap^2+20/(D s)^2)*Ev s+(64/(D s)^3)*Em s+
      (1024/ap^3+τ*d*H s/2)*Vsum s+(τ*A s)*(4*(K+s)+Em s)
  have hReg:=CanonicalOutgoingPairErrorRegularityC1.source_data hT hd hΓ hτ hS htin hEnd
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hc hμ ha u
    (fun t ht=>(hu t ht).2) (fun t ht=>(hu t ht).1) qrot
  have hBounds (s:ℝ) (hs:s∈Ioo (0:ℝ) S):
      ‖deriv δd₁ s‖≤BV s ∧ ‖deriv δd₂ s‖≤BV s ∧
      ‖deriv δm₁ s‖≤BM s ∧ ‖deriv δm₂ s‖≤BM s:=by
    have hp:=CanonicalOutgoingPairComparisonC1.at_time hT hd hΓ hτ hS htin hEnd
      hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hc hμ hpos hmass
      hK ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ _hDir qrot hs (hSizes s hs).1 hap hapmax
      (hSizes s hs).2.1 (hSizes s hs).2.2.1 (hSizes s hs).2.2.2 (hPair s hs)
      (hCarrier s hs) (hW s hs) (hObs s hs) (hRefMem s hs) (hC s hs) (hA s hs) (hH s hs)
    exact hp.2.2.2.2.2
  refine ⟨hReg.1,hReg.2.1,hReg.2.2.1,hReg.2.2.2.1,hReg.2.2.2.2.1,?_,?_⟩
  · filter_upwards [hReg.2.2.2.2.2.1,ae_restrict_mem measurableSet_Ioo] with s hsD hs
    exact hsD.trans ((add_le_add (hBounds s hs).1 (hBounds s hs).2.1).trans_eq (two_mul (BV s)).symm)
  · filter_upwards [hReg.2.2.2.2.2.2,ae_restrict_mem measurableSet_Ioo] with s hsD hs
    exact hsD.trans ((add_le_add (hBounds s hs).2.2.1 (hBounds s hs).2.2.2).trans_eq (two_mul (BM s)).symm)

end EulerLean.Patch.CanonicalOutgoingPairNormInequalitiesC1

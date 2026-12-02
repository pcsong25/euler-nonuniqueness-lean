import EulerLean.Patch.CanonicalFourTagPairDynamicsC1
import EulerLean.Patch.SourceMeanCenter
import EulerLean.Euler.IntervalContinuousFlow
import EulerLean.Euler.CanonicalStability

/-!
# Actual whole-cluster exterior trajectory anchored at the original source mean

Source PDF41--42, the exterior trajectory c_ext in the outgoing-pair
comparison. The SAME original canonical-total RLF transports total Omega
and the FOUR signed Gamma tags. Their actual difference density is
transported by that TOTAL flow; it is not assumed to solve its own Euler
transport. Genuine current L1/L3 kernel integrability identifies its
canonical field with total velocity minus the WHOLE cluster BEFORE the
existing pointwise continuous-flow construction is used.

The curve is the actual forward exterior flow through the inverse image
of the literal arithmetic four-tag mean at the supplied physical tout.
Pointwise inverse identities anchor EVERY point, without assuming the
arbitrary original RLF is regular at a specially chosen label. Genuine
first moments of the original tags precede the mean interpretation.
Original density age and physical time remain unchanged.

Closed AC/C0, interior C1 and EVERY-interior true exterior ODE are proved
from ordinary original initial data. No remote RLF/Euler equation, current
norm, field identity, assigned trajectory/jet, phase, outgoing geometry,
clock reset or numerical speed/growth law is input. Gamma is any real.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalClusterExteriorReferenceC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

def reference (T:ℝ) (Ω:ℝ→Plane→ℝ) (Γ:ℝ) (μ:Fin 4→ℝ→Plane→ℝ) (tout:ℝ) : ℝ→Plane :=
  let V:=ClusterVarianceDynamics.exteriorField (fun j=>Γ*Vortex.ConfigurationField.strength j) μ
    (fun s=>canonicalVelocity (Ω s))
  fun t=>IntervalContinuousFlow.forward T V t
    (IntervalContinuousFlow.inverse T V tout (SourceMeanCenter.center μ tout))

theorem source_data {T:ℝ} (hT:0<T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (Γ:ℝ) (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    {tout:ℝ} (hout:tout∈Icc (0:ℝ) T) :
    let w:=fun j:Fin 4=>Γ*Vortex.ConfigurationField.strength j
    let ν:=fun t x=>Ω t x-ClusterVarianceDynamics.clusterVorticity w μ t x
    let ν₀:=fun x=>Ω₀ x-ClusterEnergy.vorticity w μ₀ x
    let V:=ClusterVarianceDynamics.exteriorField w μ (fun s=>canonicalVelocity (Ω s))
    let c:=reference T Ω Γ μ tout
    (∀t∈Icc (0:ℝ) T,∀i,Integrable (fun x:Plane=>μ i t x • x) volume) ∧
    Flow.ExactTransportOn T ν ν₀ X ∧
    (∀t∈Icc (0:ℝ) T,MemLp (ν t) 1 volume ∧ MemLp (ν t) 3 volume) ∧
    (∀t∈Icc (0:ℝ) T,∀x,V t x=canonicalVelocity (ν t) x) ∧
    c tout=SourceMeanCenter.center μ tout ∧
    AbsolutelyContinuousOnInterval c 0 T ∧ ContinuousOn c (Icc (0:ℝ) T) ∧
    ContDiffOn ℝ 1 c (Ioo (0:ℝ) T) ∧
    ∀t∈Ioo (0:ℝ) T,HasDerivAt c (V t (c t)) t := by
  dsimp only
  let w:=fun j:Fin 4=>Γ*Vortex.ConfigurationField.strength j
  let ω:=ClusterVarianceDynamics.clusterVorticity w μ
  let ω₀:=ClusterEnergy.vorticity w μ₀
  let ν:=fun t x=>Ω t x-ω t x
  let ν₀:=fun x=>Ω₀ x-ω₀ x
  let V:=ClusterVarianceDynamics.exteriorField w μ (fun s=>canonicalVelocity (Ω s))
  let c:=reference T Ω Γ μ tout
  have hωtr:Flow.ExactTransportOn T ω ω₀ X:=
    TransportedClusterCanonicalRegularity.exactTransportOn w htr
  have hνtr:Flow.ExactTransportOn T ν ν₀ X:=by
    intro t ht
    filter_upwards [hΩtr t ht,hωtr t ht] with a ha hb
    change Ω t (X t a)-ω t (X t a)=Ω₀ a-ω₀ a
    rw [ha,hb]
  have hω1:MemLp ω₀ 1 volume:=ClusterEnergy.memLp_vorticity w μ₀ h1
  have hωTop:MemLp ω₀ ⊤ volume:=ClusterEnergy.memLp_vorticity w μ₀ hTop
  have hν1:MemLp ν₀ 1 volume:=hΩ1.sub hω1
  have hνTop:MemLp ν₀ ⊤ volume:=hΩTop.sub hωTop
  have hΩ3:MemLp Ω₀ 3 volume:=by
    simpa using Flow.RegularFlowStrongTransport.memLp_of_one_top hΩ1 hΩTop (by norm_num : (1:ℝ)≤3)
  have hω3:MemLp ω₀ 3 volume:=by
    simpa using Flow.RegularFlowStrongTransport.memLp_of_one_top hω1 hωTop (by norm_num : (1:ℝ)≤3)
  have hVeq (t:ℝ) (ht:t∈Icc (0:ℝ) T) (x:Plane):V t x=canonicalVelocity (ν t) x:=by
    have hO1:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hΩ1 t ht).1
    have hO3:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hΩ3 t ht).1
    have hW1:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hωtr hω1 t ht).1
    have hW3:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hωtr hω3 t ht).1
    exact (canonicalVelocity_sub (by norm_num : (2:ℝ)<3) hO1 (by simpa using hO3)
      hW1 (by simpa using hW3) x).symm
  obtain ⟨hC,U,hU,A,hA,B,hB,hRange,hSpeed,hMod⟩:=
    TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hT.le
      (fun _=>(1:ℝ)) (μ:=fun _=>ν) (μ₀:=fun _=>ν₀) hflow
      (fun _=>hνtr) (fun _=>hν1) (fun _=>hνTop)
  have hUnit:ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _:Unit=>ν)=ν:=by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [hUnit] at hC hSpeed hMod
  have hVC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) T ×ˢ univ):=
    hC.congr (fun p hp=>hVeq p.1 hp.1 p.2)
  have hVS:∀t∈Icc (0:ℝ) T,∀x,‖V t x‖≤U:=by
    intro t ht x
    rw [hVeq t ht x]
    exact hSpeed t ht x
  have hVM:∀t∈Icc (0:ℝ) T,∀x y,‖x-y‖≤A→
      ‖V t x-V t y‖≤B*Osgood.osgoodModulus A ‖x-y‖:=by
    intro t ht x y hxy
    rw [hVeq t ht x,hVeq t ht y]
    exact hMod t ht x y hxy
  have hClass:ContDiff ℝ 1 c:=
    IntervalContinuousFlow.contDiff_forward hT hU hA hB hRange.le hVC hVS hVM _
  have hAnchor:c tout=SourceMeanCenter.center μ tout:=
    (IntervalContinuousFlow.inverse_identities hT hU hA hB hRange.le hVC hVS hVM hout _).2
  have hDyn:=CanonicalFourTagPairDynamicsC1.source_data hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀ htr h1 hTop hc hμ
  refine ⟨fun t ht i=>(hDyn.2.1 t ht i).1,hνtr,?_,hVeq,hAnchor,
    hClass.contDiffOn.absolutelyContinuousOnInterval,hClass.continuous.continuousOn,hClass.contDiffOn,?_⟩
  · intro t ht
    exact ⟨(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hνtr hν1 t ht).1,
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hνtr (hΩ3.sub hω3) t ht).1⟩
  · intro t ht
    exact IntervalContinuousFlow.hasDerivAt_forward hT hU hA hB hRange.le hVC hVS hVM
      (Ioo_subset_Icc_self ht) _

end EulerLean.Patch.CanonicalClusterExteriorReferenceC1

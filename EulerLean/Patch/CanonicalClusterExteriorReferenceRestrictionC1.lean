import EulerLean.Patch.CanonicalClusterExteriorReferenceC1
import EulerLean.Patch.TransportedCanonicalReferenceRestrictionC1

/-!
# The same anchored whole-cluster exterior trajectory on every prefix

Source PDF41--42. The original total flow transports the remainder
obtained by removing ALL four signed tags. Genuine initial one/Top
classes construct its continuous bounded Osgood field; no exterior Euler
or regular Lagrangian flow is assumed. Pointwise forward uniqueness on
the prefix and true inverse identities identify BOTH horizon choices.
The literal arithmetic mean at the SAME physical anchor is unchanged.

This retains the original exterior path when a genuine stopped prefix
is used, including times before the anchor. No independent flow choices
are definitionally identified, no exceptional original label is queried,
and no physical clock, density age, reference point or phase is reset.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalClusterExteriorReferenceRestrictionC1
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

theorem reference_eq_on_prefix {T H:ℝ} (hT:0<T) (hTH:T≤H)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn H Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (Γ:ℝ) (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn H (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    {tout:ℝ} (hout:tout∈Icc (0:ℝ) T):
    ∀t∈Icc (0:ℝ) T,
      CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tout t=
        CanonicalClusterExteriorReferenceC1.reference H Ω Γ μ tout t:=by
  have hH:0<H:=hT.trans_le hTH
  have htH {t:ℝ} (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) H:=⟨ht.1,ht.2.trans hTH⟩
  let w:=fun j:Fin 4=>Γ*Vortex.ConfigurationField.strength j
  let ν:=fun t x=>Ω t x-ClusterVarianceDynamics.clusterVorticity w μ t x
  let ν₀:=fun x=>Ω₀ x-ClusterEnergy.vorticity w μ₀ x
  let V:=ClusterVarianceDynamics.exteriorField w μ (fun t=>canonicalVelocity (Ω t))
  have hData:=CanonicalClusterExteriorReferenceC1.source_data hH hflow hΩtr hΩ1 hΩTop
    Γ μ μ₀ htr h1 hTop hc hμ (htH hout)
  have hνtr:Flow.ExactTransportOn H ν ν₀ X:=hData.2.1
  have hν1:MemLp ν₀ 1 volume:=hΩ1.sub (ClusterEnergy.memLp_vorticity w μ₀ h1)
  have hνTop:MemLp ν₀ ⊤ volume:=hΩTop.sub (ClusterEnergy.memLp_vorticity w μ₀ hTop)
  have hVeq:∀t∈Icc (0:ℝ) H,∀x,V t x=canonicalVelocity (ν t) x:=hData.2.2.2.1
  obtain ⟨hu,U,hU,A,hA,C,hC,hRange,hSpeed,hMod⟩:=
    TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hH.le
      (fun _=>(1:ℝ)) (μ:=fun _=>ν) (μ₀:=fun _=>ν₀) hflow
      (fun _=>hνtr) (fun _=>hν1) (fun _=>hνTop)
  have hUnit:ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _:Unit=>ν)=ν:=by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [hUnit] at hu hSpeed hMod
  have hVC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) H×ˢuniv):=
    hu.congr (fun p hp=>hVeq p.1 hp.1 p.2)
  have hVS:∀t∈Icc (0:ℝ) H,∀x,‖V t x‖≤U:=by
    intro t ht x
    rw [hVeq t ht x]
    exact hSpeed t ht x
  have hVM:∀t∈Icc (0:ℝ) H,∀x y,‖x-y‖≤A→
      ‖V t x-V t y‖≤C*Osgood.osgoodModulus A ‖x-y‖:=by
    intro t ht x y hxy
    rw [hVeq t ht x,hVeq t ht y]
    exact hMod t ht x y hxy
  have hForward:=TransportedCanonicalReferenceRestrictionC1.forward_eq_on_prefix
    hT hTH hU hA hC hRange.le hVC hVS hVM
  have hRangeT:1+2*U*T≤A:=by nlinarith only [hRange,mul_le_mul_of_nonneg_left hTH hU]
  have hVCT:=hVC.mono (Set.prod_mono (Icc_subset_Icc le_rfl hTH) le_rfl)
  have hVST:=fun t ht=>hVS t (htH ht)
  have hVMT:=fun t ht=>hVM t (htH ht)
  let a:=SourceMeanCenter.center μ tout
  have hInverse:IntervalContinuousFlow.inverse T V tout a=
      IntervalContinuousFlow.inverse H V tout a:=by
    have hLeft:= (IntervalContinuousFlow.inverse_identities hH hU hA hC hRange.le hVC hVS hVM
      (htH hout) (IntervalContinuousFlow.inverse T V tout a)).1
    have hRight:= (IntervalContinuousFlow.inverse_identities hT hU hA hC hRangeT hVCT hVST hVMT hout a).2
    calc
      _=IntervalContinuousFlow.inverse H V tout
        (IntervalContinuousFlow.forward H V tout (IntervalContinuousFlow.inverse T V tout a)):=hLeft.symm
      _=IntervalContinuousFlow.inverse H V tout a:=by rw [←hForward tout hout _,hRight]
  intro t ht
  change IntervalContinuousFlow.forward T V t (IntervalContinuousFlow.inverse T V tout a)=
    IntervalContinuousFlow.forward H V t (IntervalContinuousFlow.inverse H V tout a)
  rw [hForward t ht,hInverse]

end EulerLean.Patch.CanonicalClusterExteriorReferenceRestrictionC1

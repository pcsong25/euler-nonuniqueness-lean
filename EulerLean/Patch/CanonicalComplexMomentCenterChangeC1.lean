import EulerLean.Patch.CanonicalComplexSecondMomentSplitC1

/-!
# Neutral signed complex moments with a genuinely moving center

Source PDF43--44. Genuine first/square weighted integrability precedes the
neutral center-change identity M_c=M_b-2*(c-b)*I. The constant-mass term
vanishes by actual neutrality; the generated signed impulse I is RETAINED.

The SAME original canonical-total RLF transports the four physical tags
with literal strengths Gamma*(+,+,-,-). Ordinary initial probability,
L1/Top/compact and joint measurability data derive current neutrality and
one coarse carrier. Actual original centroid transport derives the raw
signed impulse AC/interior C1 and its TRUE total-velocity-average jet.
The previously proved original fixed-center square moment, genuine AC
multiplication and actual differentiation then give a moving-center
moment AC/interior C1 and the full rate
  rate_b - 2*c_prime*I - 2*(c-b)*I_prime.
The auxiliary center is genuinely closed AC/interior C1; no center ODE is
assigned or assumed, and no current impulse is assumed zero.

The clock remains the whole ORIGINAL physical interval. There is no
endpoint ordinary jet, frame reset, phase choice, quantitative growth,
tensor conversion or full5.14 multipole assertion.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalComplexMomentCenterChangeC1
open Set Filter MeasureTheory Euler TransportMoment CanonicalComplexSecondMomentC1
open scoped ENNReal Topology

theorem neutral_center_change {ω : Plane→ℝ} (h1 : Integrable ω volume)
    (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane),x∉Metric.closedBall 0 R→ω x=0)
    (hMass : (∫x:Plane,ω x)=0) (b c : Plane) :
    Integrable (fun x:Plane=>ω x • x) volume ∧
      Integrable (fun x:Plane=>ω x • (x-b)^2) volume ∧
      Integrable (fun x:Plane=>ω x • (x-c)^2) volume ∧
      (∫x:Plane,ω x • (x-c)^2)=(∫x:Plane,ω x • (x-b)^2)-
        (2:Plane)*(c-b)*(∫x:Plane,ω x • x) := by
  have hFirst : Integrable (fun x:Plane=>ω x • x) volume:=
    CenteredDensityEstimate.integrable_weighted hTop hs continuous_id.continuousOn
  have hB : Integrable (fun x:Plane=>ω x • (x-b)^2) volume:=
    CenteredDensityEstimate.integrable_weighted hTop hs ((continuous_id.sub continuous_const).pow 2).continuousOn
  have hC : Integrable (fun x:Plane=>ω x • (x-c)^2) volume:=
    CenteredDensityEstimate.integrable_weighted hTop hs ((continuous_id.sub continuous_const).pow 2).continuousOn
  have hConst : Integrable (fun x:Plane=>ω x • (c^2-b^2)) volume:=h1.smul_const _
  have hLinear : Integrable (fun x:Plane=>(2:Plane)*(c-b)*(ω x • x)) volume:=
    hFirst.const_mul _
  have hSub : Integrable (fun x:Plane=>ω x • (x-b)^2-(2:Plane)*(c-b)*(ω x • x)) volume:=
    hB.sub hLinear
  have hPoly (x:Plane) : (x-c)^2=(x-b)^2-(2:Plane)*(c-b)*x+(c^2-b^2):=by ring
  refine ⟨hFirst,hB,hC,?_⟩
  calc
    _=∫x:Plane,(ω x • (x-b)^2-(2:Plane)*(c-b)*(ω x • x))+ω x • (c^2-b^2):=by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hPoly,smul_add,smul_sub,mul_smul_comm]
    _=(∫x:Plane,ω x • (x-b)^2)-(2:Plane)*(c-b)*(∫x:Plane,ω x • x)+
        (∫x:Plane,ω x) • (c^2-b^2):=by
      rw [integral_add hSub hConst,integral_sub hB hLinear,
        integral_const_mul,integral_smul_const]
    _=_:=by rw [hMass,zero_smul,add_zero]

theorem four_tag_moving {T : ℝ} (hT : 0<T)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (Γ : ℝ) (μ : Fin 4→ℝ→Plane→ℝ) (μ₀ : Fin 4→Plane→ℝ)
    (htr : ∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀i,MemLp (μ₀ i) 1 volume) (hTop : ∀i,MemLp (μ₀ i) ⊤ volume)
    (hc : ∀i,HasCompactSupport (μ₀ i))
    (hpos : ∀i,∀ᵐ x ∂(volume : Measure Plane),0≤μ₀ i x) (hmass : ∀i,(∫x:Plane,μ₀ i x)=1)
    (hμ : ∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) (b : Plane) :
    let w:=fun i=>Γ*Vortex.ConfigurationField.strength i
    let ω:=ClusterVarianceDynamics.clusterVorticity w μ
    let u:=fun t=>canonicalVelocity (Ω t)
    let I:=centroid ω
    let IRate:=centroidRate ω u
    (∀t∈Icc (0:ℝ) T,(∫x:Plane,ω t x)=0) ∧
      AbsolutelyContinuousOnInterval I 0 T ∧ ContDiffOn ℝ 1 I (Ioo 0 T) ∧
      ContinuousOn IRate (Icc 0 T) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt I (IRate t) t) ∧
      ∀c:ℝ→Plane,AbsolutelyContinuousOnInterval c 0 T → ContDiffOn ℝ 1 c (Ioo 0 T) →
        (∀t∈Icc (0:ℝ) T,
          Integrable (fun x:Plane=>ω t x • x) volume ∧
          Integrable (fun x:Plane=>ω t x • (x-c t)^2) volume ∧
          moment ω (c t) t=moment ω b t-(2:Plane)*(c t-b)*I t) ∧
        AbsolutelyContinuousOnInterval (fun t=>moment ω (c t) t) 0 T ∧
        ContDiffOn ℝ 1 (fun t=>moment ω (c t) t) (Ioo 0 T) ∧
        ∀t∈Ioo (0:ℝ) T,HasDerivAt (fun s=>moment ω (c s) s)
          (rate ω u b t-(2:Plane)*deriv c t*I t-(2:Plane)*(c t-b)*IRate t) t := by
  dsimp only
  let w:=fun i=>Γ*Vortex.ConfigurationField.strength i
  let ω:=ClusterVarianceDynamics.clusterVorticity w μ
  let ω₀:=ClusterEnergy.vorticity w μ₀
  let u:=fun t=>canonicalVelocity (Ω t)
  have htω : Flow.ExactTransportOn T ω ω₀ X:=
    TransportedClusterCanonicalRegularity.exactTransportOn w htr
  have hω1 : MemLp ω₀ 1 volume:=ClusterEnergy.memLp_vorticity w μ₀ h1
  have hωCS : HasCompactSupport ω₀:=ClusterCorrectedTransport.hasCompactSupport_vorticity w hc
  have hωASM : AEStronglyMeasurable (Function.uncurry ω)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)):=
    Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _=>(hμ i).const_mul (w i))
  have hM:=moment_c1 hT hflow hΩtr hΩ1 hΩTop htω (memLp_one_iff_integrable.mp hω1) hωCS hωASM b
  have hI:=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop htω
    (memLp_one_iff_integrable.mp hω1) hωCS hωASM
  have hCurrent (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htr i) (h1 i) (hTop i)
      (hpos i) (hmass i) ht
  have hMass (t:ℝ) (ht:t∈Icc (0:ℝ) T) : (∫x:Plane,ω t x)=0:=
    ClusterEnergy.neutral_of_unit_masses w (fun i=>μ i t) (fun i=>(hCurrent t ht i).1)
      (fun i=>(hCurrent t ht i).2.2.2) (by
        simp [w,Fin.sum_univ_four,Vortex.ConfigurationField.strength])
  have hField:=TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hT.le
    (fun _=>(1:ℝ)) (μ:=fun _=>Ω) (μ₀:=fun _=>Ω₀) hflow
    (fun _=>hΩtr) (fun _=>hΩ1) (fun _=>hΩTop)
  have he : ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _:Unit=>Ω)=Ω:=by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hField
  obtain ⟨_,U,hU,_,_,_,_,_,hspeed,_⟩:=hField
  obtain ⟨R,hR,hCarrier⟩:=IntervalClusterEnergy.exists_common_support hT hflow htr hc hU hspeed
  refine ⟨hMass,hI.2.1,hI.2.2.2.2,hI.1,hI.2.2.2.1,?_⟩
  intro c hcAC hcC1
  have hChange (t:ℝ) (ht:t∈Icc (0:ℝ) T):=
    neutral_center_change
      (memLp_one_iff_integrable.mp (ClusterEnergy.memLp_vorticity w (fun i=>μ i t)
        (fun i=>(hCurrent t ht i).1)))
      (ClusterEnergy.memLp_vorticity w (fun i=>μ i t) (fun i=>(hCurrent t ht i).2.1))
      (ClusterEnergy.support_vorticity w (fun i=>μ i t) (hCarrier t ht)) (hMass t ht) b (c t)
  have hEq (t:ℝ) (ht:t∈Icc (0:ℝ) T) : moment ω (c t) t=moment ω b t-
      (2:Plane)*(c t-b)*centroid ω t:=(hChange t ht).2.2.2
  have hConstAC : AbsolutelyContinuousOnInterval (fun _:ℝ=>b) 0 T:=
    (contDiff_const : ContDiff ℝ 1 (fun _:ℝ=>b)).contDiffOn.absolutelyContinuousOnInterval
  have hProductAC : AbsolutelyContinuousOnInterval (fun t=>(c t-b)*centroid ω t) 0 T:=by
    simpa only [smul_eq_mul,Pi.sub_apply,Pi.mul_apply] using! (hcAC.sub hConstAC).smul hI.2.1
  have hAuxAC : AbsolutelyContinuousOnInterval
      (fun t=>moment ω b t-(2:Plane)*(c t-b)*centroid ω t) 0 T:=by
    simpa only [smul_eq_mul,mul_assoc,Pi.sub_apply] using! hM.2.1.sub (hProductAC.const_smul (2:Plane))
  have hAuxC1 : ContDiffOn ℝ 1
      (fun t=>moment ω b t-(2:Plane)*(c t-b)*centroid ω t) (Ioo 0 T):=by
    simpa only [smul_eq_mul,mul_assoc] using hM.2.2.2.2.2.1.sub
      (((hcC1.sub contDiffOn_const).mul hI.2.2.2.2).const_smul (2:Plane))
  refine ⟨fun t ht=>⟨(hChange t ht).1,(hChange t ht).2.2.1,hEq t ht⟩,
    absolutelyContinuousOnInterval_congr hAuxAC
      (fun t ht=>(hEq t (by simpa only [uIcc_of_le hT.le] using ht)).symm),
    hAuxC1.congr (fun t ht=>hEq t (Ioo_subset_Icc_self ht)),?_⟩
  intro t ht
  have hcD : HasDerivAt c (deriv c t) t:=
    ((hcC1.differentiableOn (by norm_num) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  have hD:= (hM.2.2.2.2.1 t ht).sub (((hcD.sub_const b).mul (hI.2.2.2.1 t ht)).const_mul (2:Plane))
  have hD' : HasDerivAt (fun s=>moment ω b s-(2:Plane)*(c s-b)*centroid ω s)
      (rate ω u b t-(2:Plane)*deriv c t*centroid ω t-
        (2:Plane)*(c t-b)*centroidRate ω u t) t:=by
    simpa only [mul_add,←mul_assoc,sub_add_eq_sub_sub,Pi.sub_apply,Pi.mul_apply,centroidRate,u] using! hD
  apply hD'.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact hEq s hs

end EulerLean.Patch.CanonicalComplexMomentCenterChangeC1

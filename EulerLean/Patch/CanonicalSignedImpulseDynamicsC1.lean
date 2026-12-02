import EulerLean.Patch.CanonicalCentroidC1
import EulerLean.Patch.IntervalClusterEnergy
import EulerLean.Vortex.ConfigurationField

/-!
# Actual original-clock generated signed impulse and its remote rate

Source PDF43--44, the genuine impulse law used before (5.5). The SAME
original canonical-total RLF transports all FOUR actual tags. Initial
L1/Top, pointwise compact support and joint AE measurability produce the
signed whole-cluster transport, genuine raw centroid AC/interior C1 and
its true total-velocity-average jet through CanonicalCentroidC1.

Actual current norms and one coarse carrier derive component first and
total rows. The genuine singular pair-average theorem gives internal
rows. All signed rows are integrable BEFORE finite integral expansion.
ClusterImpulse.linear_impulse and actual point-field cancellation give
zero WHOLE internal average, WITHOUT dividing by Gamma. Thus the actual
raw impulse derivative is the literal integral of omega times
u_total-canonicalVelocity(omega), with the WHOLE observed cluster removed.
No current impulse cancellation is imposed.

The true remote rate equals the actual total rate on the closed original
interval, so its closed C0 and L1 precede genuine AC FTC. The theorem
returns EVERY-interior ordinary derivative and ALL-closed-time integral
equation. It assumes no derivative, rate/continuity, current norm/carrier,
initial-zero, growth, phase, field-identification or desired PDE oracle.
Gamma is any real; even positivity/unit masses are unnecessary here.
There is no physical-clock restart, endpoint ordinary jet, quantitative
pair growth, Gronwall/scales or full (5.5)/(5.14) conclusion.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalSignedImpulseDynamicsC1
open Set Filter MeasureTheory Euler TransportMoment Vortex.ConfigurationField
open scoped ENNReal Topology

/-- Genuine whole signed transport and internal cancellation give the
actual generated-impulse remote jet and its closed physical-time FTC. -/
theorem four_tag {T:ℝ} (hT:0<T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (Γ:ℝ) (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))) :
    let w:=fun i=>Γ*strength i
    let ω:=ClusterVarianceDynamics.clusterVorticity w μ
    let u:=fun t=>canonicalVelocity (Ω t)
    let V:=ClusterVarianceDynamics.exteriorField w μ u
    let I:=centroid ω
    let R:=centroidRate ω V
    AbsolutelyContinuousOnInterval I 0 T ∧ ContDiffOn ℝ 1 I (Ioo 0 T) ∧
      ContinuousOn R (Icc 0 T) ∧ Integrable R ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
      (∀t∈Icc (0:ℝ) T,
        (∀i,Integrable (fun x:Plane=>μ i t x • x) volume ∧
          Integrable (fun x:Plane=>μ i t x • u t x) volume ∧
          Integrable (fun x:Plane=>μ i t x • canonicalVelocity (ω t) x) volume ∧
          Integrable (fun x:Plane=>μ i t x • V t x) volume) ∧
        Integrable (fun x:Plane=>ω t x • x) volume ∧
        Integrable (fun x:Plane=>ω t x • u t x) volume ∧
        Integrable (fun x:Plane=>ω t x • canonicalVelocity (ω t) x) volume ∧
        Integrable (fun x:Plane=>ω t x • V t x) volume ∧
        I t=(∑i:Fin 4,w i • CorrectedEnergyStatic.center (μ i t)) ∧
        (∫x:Plane,ω t x • canonicalVelocity (ω t) x)=0 ∧
        centroidRate ω u t=R t) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt I (R t) t) ∧
      ∀t∈Icc (0:ℝ) T,I t=I 0+∫s in 0..t,R s := by
  dsimp only
  let w:=fun i=>Γ*strength i
  let ω:=ClusterVarianceDynamics.clusterVorticity w μ
  let ω₀:=ClusterEnergy.vorticity w μ₀
  let u:=fun t=>canonicalVelocity (Ω t)
  let V:=ClusterVarianceDynamics.exteriorField w μ u
  have htω:Flow.ExactTransportOn T ω ω₀ X:=
    TransportedClusterCanonicalRegularity.exactTransportOn w htr
  have hω1:MemLp ω₀ 1 volume:=ClusterEnergy.memLp_vorticity w μ₀ h1
  have hωCS:HasCompactSupport ω₀:=ClusterCorrectedTransport.hasCompactSupport_vorticity w hc
  have hωASM:AEStronglyMeasurable (Function.uncurry ω)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
    Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _=>(hμ i).const_mul (w i))
  have hCent:=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop htω
    (memLp_one_iff_integrable.mp hω1) hωCS hωASM
  have hCurrent1 (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i) (h1 i) t ht).1
  have hCurrentT (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i) (hTop i) t ht).1
  have hField:=TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hT.le
    (fun _=>(1:ℝ)) (μ:=fun _=>Ω) (μ₀:=fun _=>Ω₀) hflow
    (fun _=>hΩtr) (fun _=>hΩ1) (fun _=>hΩTop)
  have he:ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _:Unit=>Ω)=Ω:=by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hField
  obtain ⟨_,U,hU,_,_,_,_,_,hspeed,_⟩:=hField
  obtain ⟨R,hR,hCarrier⟩:=IntervalClusterEnergy.exists_common_support hT hflow htr hc hU hspeed
  have hTotalC (t:ℝ) (ht:t∈Icc (0:ℝ) T):Continuous (u t):=
    continuous_canonicalVelocity_of_memLp_one_top
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hΩ1 t ht).1
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hΩTop t ht).1
  have hRows (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):
      Integrable (fun x:Plane=>μ i t x • x) volume ∧
      Integrable (fun x:Plane=>μ i t x • u t x) volume ∧
      Integrable (fun x:Plane=>μ i t x • canonicalVelocity (ω t) x) volume ∧
      Integrable (fun x:Plane=>μ i t x • V t x) volume:=by
    have hFirst:=CenteredDensityEstimate.integrable_weighted (hCurrentT t ht i) (hCarrier t ht i) continuousOn_id
    have hTotal:=CenteredDensityEstimate.integrable_weighted (hCurrentT t ht i) (hCarrier t ht i)
      (hTotalC t ht).continuousOn
    have hSelf:Integrable (fun x:Plane=>μ i t x • canonicalVelocity (ω t) x) volume:=
      (ClusterImpulse.averagedField_eq_pair_sum w (fun j=>μ j t)
        (hCurrent1 t ht) (hCurrentT t ht) i).1
    have hRemote:Integrable (fun x:Plane=>μ i t x • V t x) volume:=by
      simpa only [V,ω,ClusterVarianceDynamics.exteriorField,smul_sub,Pi.sub_def] using hTotal.sub hSelf
    exact ⟨hFirst,hTotal,hSelf,hRemote⟩
  have hWhole (t:ℝ) (F:Plane→Plane) (hF:∀i,Integrable (fun x:Plane=>μ i t x • F x) volume):
      Integrable (fun x:Plane=>ω t x • F x) volume ∧
        (∫x:Plane,ω t x • F x)=∑i:Fin 4,w i • (∫x:Plane,μ i t x • F x):=by
    have hRow (i:Fin 4):Integrable (fun x:Plane=>w i • (μ i t x • F x)) volume:=(hF i).smul (w i)
    have hp (x:Plane):ω t x • F x=∑i:Fin 4,w i • (μ i t x • F x):=by
      simp only [ω,ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity,Finset.sum_smul,smul_smul]
    refine ⟨(integrable_finsetSum Finset.univ (fun i _=>hRow i)).congr
      (Eventually.of_forall fun x=>(hp x).symm),?_⟩
    simp_rw [hp]
    rw [integral_finsetSum Finset.univ (fun i _=>hRow i)]
    simp only [integral_smul]
  have hSelfZero (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      (∫x:Plane,ω t x • canonicalVelocity (ω t) x)=0:=by
    have hh:=ClusterImpulse.linear_impulse w (fun j=>μ j t) (hCurrent1 t ht) (hCurrentT t ht)
    simp_rw [ClusterImpulse.internalError_eq_average_sub_point w (fun j=>μ j t)
      (hCurrent1 t ht) (hCurrentT t ht),smul_sub] at hh
    rw [Finset.sum_sub_distrib,ClusterImpulse.point_linear_impulse,sub_zero] at hh
    rw [(hWhole t (canonicalVelocity (ω t)) (fun i=>(hRows t ht i).2.2.1)).2]
    exact hh
  have hRate (t:ℝ) (ht:t∈Icc (0:ℝ) T):centroidRate ω u t=centroidRate ω V t:=by
    change (∫x:Plane,ω t x • u t x)=(∫x:Plane,ω t x • (u t x-canonicalVelocity (ω t) x))
    simp_rw [smul_sub]
    rw [integral_sub (hWhole t (u t) (fun i=>(hRows t ht i).2.1)).1
      (hWhole t (canonicalVelocity (ω t)) (fun i=>(hRows t ht i).2.2.1)).1,hSelfZero t ht,sub_zero]
  have hRC:ContinuousOn (centroidRate ω V) (Icc 0 T):=
    hCent.1.congr (fun t ht=>(hRate t ht).symm)
  have hRI:Integrable (centroidRate ω V) ((volume:Measure ℝ).restrict (Icc 0 T)):=
    hRC.integrableOn_compact isCompact_Icc
  have hD (t:ℝ) (ht:t∈Ioo (0:ℝ) T):HasDerivAt (centroid ω) (centroidRate ω V t) t:=
    (hCent.2.2.2.1 t ht).congr_deriv (hRate t (Ioo_subset_Icc_self ht))
  have hAE:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (centroid ω) (centroidRate ω V t) t:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun t ht=>hD t ht)
  refine ⟨hCent.2.1,hCent.2.2.2.2,hRC,hRI,?_,hD,
    PlanarACIntegralEquation.eq_integral hT.le hCent.2.1 hRI hAE⟩
  intro t ht
  have hFirst:=hWhole t (fun x=>x) (fun i=>(hRows t ht i).1)
  have hTotal:=hWhole t (u t) (fun i=>(hRows t ht i).2.1)
  have hSelf:=hWhole t (canonicalVelocity (ω t)) (fun i=>(hRows t ht i).2.2.1)
  have hRemote:=hWhole t (V t) (fun i=>(hRows t ht i).2.2.2)
  exact ⟨hRows t ht,hFirst.1,hTotal.1,hSelf.1,hRemote.1,hFirst.2,hSelfZero t ht,hRate t ht⟩

end EulerLean.Patch.CanonicalSignedImpulseDynamicsC1

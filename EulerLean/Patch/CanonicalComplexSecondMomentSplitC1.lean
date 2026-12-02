import EulerLean.Patch.CanonicalComplexSecondMomentC1
import EulerLean.Patch.IntervalClusterEnergy

/-!
# Actual signed complex-moment self/exterior split

Source PDF33/48, the physical signed-moment evolution before(5.14).
The SAME original canonical-total RLF transports four probability tags,
with literal strengths Gamma*(+,+,-,-). Initial L1/Top/compact/positive
unit-mass data derive actual current properties and ONE coarse carrier.
The signed cluster's own canonical field is genuinely joint C0 from its
actual transported strong classes, independently of the original total.

The actual251 total weighted row and true compact-weighted self row are
integrable BEFORE subtraction derives the hardcoded exterior weighted
row's integrability and the exact integral split. Static164 gives the
actual self term<=16Gamma^2 from those genuine current probabilities.
Both actual self and exterior rates are closed C0/L1. The transported
moment's closed AC/interior C1, EVERY-interior split jet and exact closed
FTC retain the SAME original physical clock and arbitrary FIXED center b.

The exterior is literally original canonical total minus the WHOLE signed
four-tag cluster's canonical field. No desired field identification,
current carrier/norm/moment/jet or growth estimate is an input. No moving
center, restart, endpoint time jet, remote quantitative bound, changing
phase or full smaller-index multipole estimate is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalComplexSecondMomentSplitC1
open Set Filter MeasureTheory Euler CanonicalComplexSecondMomentC1
open scoped ENNReal Topology

theorem four_tag_split {T : ℝ} (hT : 0<T)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {Γ : ℝ} (hΓ : 0≤Γ) (μ : Fin 4→ℝ→Plane→ℝ) (μ₀ : Fin 4→Plane→ℝ)
    (htr : ∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀i,MemLp (μ₀ i) 1 volume) (hTop : ∀i,MemLp (μ₀ i) ⊤ volume)
    (hc : ∀i,HasCompactSupport (μ₀ i))
    (hpos : ∀i,∀ᵐ x ∂(volume : Measure Plane),0≤μ₀ i x) (hmass : ∀i,(∫x:Plane,μ₀ i x)=1)
    (hμ : ∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) (b : Plane) :
    let w:=fun i=>Γ*Vortex.ConfigurationField.strength i
    let ω:=ClusterVarianceDynamics.clusterVorticity w μ
    let u:=fun t=>canonicalVelocity (Ω t)
    let us:=fun t=>canonicalVelocity (ω t)
    let V:=ClusterVarianceDynamics.exteriorField w μ u
    ContinuousOn (rate ω us b) (Icc 0 T) ∧ ContinuousOn (rate ω V b) (Icc 0 T) ∧
      Integrable (rate ω us b) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable (rate ω V b) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀t∈Icc (0:ℝ) T,
        Integrable (fun x:Plane=>ω t x • ((2:Plane)*(x-b)*us t x)) volume ∧
        Integrable (fun x:Plane=>ω t x • ((2:Plane)*(x-b)*V t x)) volume ∧
        rate ω u b t=rate ω us b t+rate ω V b t ∧ ‖rate ω us b t‖≤16*Γ^2) ∧
      AbsolutelyContinuousOnInterval (moment ω b) 0 T ∧ ContDiffOn ℝ 1 (moment ω b) (Ioo 0 T) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt (moment ω b) (rate ω us b t+rate ω V b t) t) ∧
      ∀t∈Icc (0:ℝ) T,moment ω b t=moment ω b 0+
        ∫s in 0..t,rate ω us b s+rate ω V b s := by
  dsimp only
  let w:=fun i=>Γ*Vortex.ConfigurationField.strength i
  let ω:=ClusterVarianceDynamics.clusterVorticity w μ
  let ω₀:=ClusterEnergy.vorticity w μ₀
  let u:=fun t=>canonicalVelocity (Ω t)
  let us:=fun t=>canonicalVelocity (ω t)
  let V:=ClusterVarianceDynamics.exteriorField w μ u
  have hData:=four_tag_moment_c1 hT hflow hΩtr hΩ1 hΩTop Γ htr
    (fun i=>memLp_one_iff_integrable.mp (h1 i)) hc hμ b
  have htω : Flow.ExactTransportOn T ω ω₀ X:=
    TransportedClusterCanonicalRegularity.exactTransportOn w htr
  have hω1 : MemLp ω₀ 1 volume:=ClusterEnergy.memLp_vorticity w μ₀ h1
  have hωField:=TransportedClusterCanonicalRegularity.source_field_inputs hT.le w hflow htr h1 hTop
  have hTotalField:=TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hT.le
    (fun _=>(1:ℝ)) (μ:=fun _=>Ω) (μ₀:=fun _=>Ω₀) hflow
    (fun _=>hΩtr) (fun _=>hΩ1) (fun _=>hΩTop)
  have he : ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _:Unit=>Ω)=Ω:=by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hTotalField
  obtain ⟨_,U,hU,_,_,_,_,_,hspeed,_⟩:=hTotalField
  obtain ⟨R,hR,hCarrier⟩:=IntervalClusterEnergy.exists_common_support hT hflow htr hc hU hspeed
  have hCurrent (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htr i) (h1 i) (hTop i)
      (hpos i) (hmass i) ht
  have hm (t:Icc (0:ℝ) T) : MemLp (ω t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htω hω1 t t.property).1
  have hmc : Continuous (fun t:Icc (0:ℝ) T=>(hm t).toLp (ω t)):=
    Flow.RegularFlowStrongTransport.continuous_toLp_one hflow htω hω1
  have hs (t:Icc (0:ℝ) T) : ∀ᵐ x ∂(volume : Measure Plane),x∉Metric.closedBall 0 R→ω t x=0:=
    ClusterEnergy.support_vorticity w (fun i=>μ i t) (hCarrier t t.property)
  have huc : Continuous (fun p:Icc (0:ℝ) T×Plane=>us p.1 p.2):=
    hωField.1.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p=>⟨p.1.property,mem_univ _⟩)
  have hSelfData:=MovingL1CarrierIntegral.continuous_weighted (isCompact_closedBall (0:Plane) R)
    (fun t:Icc (0:ℝ) T=>ω t) hm hmc hs (fun t x=>(2:Plane)*(x-b)*us t x)
    ((continuous_const.mul (continuous_snd.sub continuous_const)).mul huc)
  have hSelfC : ContinuousOn (rate ω us b) (Icc 0 T):=
    continuousOn_iff_continuous_domRestrict.mpr hSelfData.2
  have hSelfBound (t:ℝ) (ht:t∈Icc (0:ℝ) T) : ‖rate ω us b t‖≤16*Γ^2:=by
    have hh:=CanonicalComplexSecondMomentRate.four_tag_bound hΓ (fun i=>μ i t)
      (fun i=>(hCurrent t ht i).1) (fun i=>(hCurrent t ht i).2.1)
      (fun i=>(hCurrent t ht i).2.2.1) (fun i=>(hCurrent t ht i).2.2.2)
      (hCarrier t ht) b
    rw [rate_self_eq]
    exact hh.2.2
  have hRemotePoint (t:ℝ) (x:Plane) : ω t x • ((2:Plane)*(x-b)*V t x)=
      ω t x • ((2:Plane)*(x-b)*u t x)-ω t x • ((2:Plane)*(x-b)*us t x):=by
    simp only [V,ClusterVarianceDynamics.exteriorField,us,mul_sub,smul_sub]
    rfl
  have hRemoteI (t:ℝ) (ht:t∈Icc (0:ℝ) T) :
      Integrable (fun x:Plane=>ω t x • ((2:Plane)*(x-b)*V t x)) volume:=
    (((hData.2.2.1 t ht).2).sub (hSelfData.1 ⟨t,ht⟩)).congr
      (Eventually.of_forall (fun x=>(hRemotePoint t x).symm))
  have hRemoteEq (t:ℝ) (ht:t∈Icc (0:ℝ) T) : rate ω V b t=rate ω u b t-rate ω us b t:=by
    unfold rate
    rw [←integral_sub (hData.2.2.1 t ht).2 (hSelfData.1 ⟨t,ht⟩)]
    exact integral_congr_ae (Eventually.of_forall (hRemotePoint t))
  have hRemoteC : ContinuousOn (rate ω V b) (Icc 0 T):=
    (hData.1.sub hSelfC).congr (fun t ht=>hRemoteEq t ht)
  have hSplit (t:ℝ) (ht:t∈Icc (0:ℝ) T) : rate ω u b t=rate ω us b t+rate ω V b t:=by
    simpa only [add_comm] using (eq_sub_iff_add_eq.mp (hRemoteEq t ht)).symm
  refine ⟨hSelfC,hRemoteC,hSelfC.integrableOn_Icc,hRemoteC.integrableOn_Icc,
    fun t ht=>⟨hSelfData.1 ⟨t,ht⟩,hRemoteI t ht,hSplit t ht,hSelfBound t ht⟩,
    hData.2.1,hData.2.2.2.2.2.1,?_,?_⟩
  · intro t ht
    rw [←hSplit t (Ioo_subset_Icc_self ht)]
    exact hData.2.2.2.2.1 t ht
  · intro t ht
    rw [hData.2.2.2.2.2.2 t ht]
    congr 1
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le ht.1] at hs
    exact hSplit s ⟨hs.1.le,hs.2.trans ht.2⟩

end EulerLean.Patch.CanonicalComplexSecondMomentSplitC1

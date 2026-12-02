import EulerLean.Patch.SourceNormalizationExteriorC1
import EulerLean.Patch.TransportedClusterCanonicalRegularity
import EulerLean.Euler.SpatialLpScaling

/-!
# Actual source-normalized transport from any original physical time

Source PDF pp.23--24 and35--36: t=tin+tau*s, x=d*y, tau=d^2/Gamma.
The SAME original canonical total RLF and exact total/tag transports
supply BOTH actual restarted/dilated maps on exactly [0,S], even S=0.
Probability tags have divisor ONE, and total vorticity has divisor Gamma.
The new initial tag is the ACTUAL normalized current density at tin.

Original initial one/top data derive current total one/three classes
BEFORE genuine physical and normalized kernel integrability and the
canonical identity. Original current initial one/top classes then give
actual normalized initial one/top data. Restricted product-measure
nonsingularity derives joint tag ASM. Actual normalized total transport
supplies closed velocity C0, finite speed and an Osgood modulus.

No disk, compactness, probability, finite partition, current norm,
normalized flow/transport, velocity path/cap, Pe, concentration, stage
geometry, phase or age reset is an input or assertion. Inherited initial
concentration and rearrangement are supplied by their separate actual
adapters. The original time tin+tau*s is retained, without translation
of physical space or subtraction of any reference velocity.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceRestartedNormalizedTransportC1
open Set Filter MeasureTheory Euler
open CanonicalSpatialRescaling SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem source_data {ι : Type*} {T tin S d Γ τ : ℝ}
    (hd : 0 < d) (hΓ : 0 < Γ) (hτ : τ=d^2/Γ)
    (htin : 0 ≤ tin) (hS : 0 ≤ S) (hEnd : tin+τ*S≤T)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X)
    (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ι→ℝ→Plane→ℝ) (μ₀ : ι→Plane→ℝ)
    (htr : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
    let ν:=SourceNormalizationExteriorC1.components tin τ d μ
    let ν₀:=fun i=>density d 1 (μ i tin)
    let ωn:=fun s=>density d Γ (Ω (time tin τ s))
    let ωn₀:=density d Γ (Ω tin)
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Xn:=RestartedCanonicalScaling.forward d Γ tin X Y
    let Yn:=RestartedCanonicalScaling.inverse d Γ tin X Y
    Flow.IsInvertibleRegularLagrangianFlowOn S un Xn Yn ∧
      Flow.IsInvertibleRegularLagrangianFlowOn S (fun s=>canonicalVelocity (ωn s)) Xn Yn ∧
      Flow.ExactTransportOn S ωn ωn₀ Xn ∧
      (∀ i, Flow.ExactTransportOn S (ν i) (ν₀ i) Xn) ∧
      (∀ i, AEStronglyMeasurable (Function.uncurry (ν i))
        (((volume : Measure ℝ).restrict (Icc 0 S)).prod (volume : Measure Plane))) ∧
      (MemLp ωn₀ 1 volume ∧ MemLp ωn₀ ⊤ volume) ∧
      (∀ i, MemLp (ν₀ i) 1 volume ∧ MemLp (ν₀ i) ⊤ volume) ∧
      (∀ s ∈ Icc (0 : ℝ) S, ∀ x : Plane,
        Integrable (fun y : Plane=>Ω (time tin τ s) y • kernel (d • x-y)) volume ∧
        Integrable (fun y : Plane=>ωn s y • kernel (x-y)) volume ∧
        canonicalVelocity (ωn s) x=un s x) ∧
      ContinuousOn (Function.uncurry un) (Icc (0 : ℝ) S ×ˢ univ) ∧
      ∃ U ≥ 0, ∃ Ao > 0, ∃ Co ≥ 0, 1+2*U*S=Ao ∧
        (∀ s ∈ Icc (0 : ℝ) S, ∀ x, ‖un s x‖≤U) ∧
        ∀ s ∈ Icc (0 : ℝ) S, ∀ x y, ‖x-y‖≤Ao →
          ‖un s x-un s y‖≤Co*Osgood.osgoodModulus Ao ‖x-y‖ := by
  dsimp only
  let ν:=SourceNormalizationExteriorC1.components tin τ d μ
  let ν₀:=fun i=>density d 1 (μ i tin)
  let ωn:=fun s=>density d Γ (Ω (time tin τ s))
  let ωn₀:=density d Γ (Ω tin)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Xn:=RestartedCanonicalScaling.forward d Γ tin X Y
  let Yn:=RestartedCanonicalScaling.inverse d Γ tin X Y
  have hslope : CanonicalSpatialFlowScaling.slope d Γ=τ:=hτ.symm
  have hτpos : 0<τ:=hslope ▸ CanonicalSpatialFlowScaling.slope_pos hd hΓ
  have hEnd' : tin+CanonicalSpatialFlowScaling.slope d Γ*S≤T:=by simpa only [hslope] using hEnd
  have htinT : tin∈Icc (0 : ℝ) T:=⟨htin,by nlinarith only [hEnd,hτpos,hS]⟩
  have hcoef : d/Γ=τ/d:=by rw [hτ];field_simp
  have hVelocity : RestartedCanonicalScaling.velocity d Γ tin (fun t=>canonicalVelocity (Ω t))=un:=by
    funext s x
    simp only [RestartedCanonicalScaling.velocity,un,velocity,time,hslope,hcoef]
  have hνeq (i:ι) : RestartedCanonicalScaling.component d Γ tin (μ i)=ν i:=by
    exact (congrFun (SourceNormalizationExteriorC1.components_eq_restarted hτ tin μ) i).symm
  have hωeq : RestartedCanonicalScaling.vorticity d Γ tin Ω=ωn:=by
    funext s x
    simp only [RestartedCanonicalScaling.vorticity,RestartedCanonicalScaling.density,ωn,time,hslope]
  have hCurrent1 (t:ℝ) (ht:t∈Icc (0:ℝ) T) : MemLp (Ω t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hΩ1 t ht).1
  have hCurrentTop (t:ℝ) (ht:t∈Icc (0:ℝ) T) : MemLp (Ω t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hΩTop t ht).1
  have hΩ3 : MemLp Ω₀ 3 volume:=by
    simpa only [ENNReal.ofReal_ofNat] using
      Flow.RegularFlowStrongTransport.memLp_of_one_top hΩ1 hΩTop (by norm_num : (1:ℝ)≤3)
  have hCurrent3 (t:ℝ) (ht:t∈Icc (0:ℝ) T) : MemLp (Ω t) 3 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hΩ3 t ht).1
  have hFlow : Flow.IsInvertibleRegularLagrangianFlowOn S un Xn Yn:=by
    simpa only [hVelocity] using RestartedCanonicalScaling.regularLagrangianFlow hd hΓ htin hS hEnd' hflow
  have hCanonical : Flow.IsInvertibleRegularLagrangianFlowOn S
      (fun s=>canonicalVelocity (ωn s)) Xn Yn:=by
    simpa only [hωeq] using RestartedCanonicalScaling.regularLagrangianFlow_canonical
      hd hΓ htin hS hEnd' hflow hCurrent1 hCurrent3
  have hTotal : Flow.ExactTransportOn S ωn ωn₀ Xn:=by
    simpa only [hωeq] using
      RestartedCanonicalScaling.exactTransport_vorticity hd hΓ htin hS hEnd' hflow hΩtr
  have hTags (i:ι) : Flow.ExactTransportOn S (ν i) (ν₀ i) Xn:=by
    simpa only [hνeq i] using
      RestartedCanonicalScaling.exactTransport_component hd hΓ htin hS hEnd' hflow (htr i)
  have hJoint (i:ι) : AEStronglyMeasurable (Function.uncurry (ν i))
      (((volume : Measure ℝ).restrict (Icc 0 S)).prod (volume : Measure Plane)):=by
    have hh:=RestartedCanonicalScaling.aestronglyMeasurable_density hd hΓ htin hEnd' (hμ i) 1
    change AEStronglyMeasurable (Function.uncurry (RestartedCanonicalScaling.component d Γ tin (μ i)))
      (((volume : Measure ℝ).restrict (Icc 0 S)).prod (volume : Measure Plane)) at hh
    simpa only [hνeq i] using hh
  have hN1 : MemLp ωn₀ 1 volume:=SpatialLpScaling.memLp_density hd Γ (hCurrent1 tin htinT)
  have hNTop : MemLp ωn₀ ⊤ volume:=SpatialLpScaling.memLp_density hd Γ (hCurrentTop tin htinT)
  have hTagInitial (i:ι) : MemLp (ν₀ i) 1 volume ∧ MemLp (ν₀ i) ⊤ volume:=by
    exact ⟨SpatialLpScaling.memLp_density hd 1
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i) (h1 i) tin htinT).1,
      SpatialLpScaling.memLp_density hd 1
        (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i) (hTop i) tin htinT).1⟩
  have hRows (s:ℝ) (hs:s∈Icc (0:ℝ) S) (x:Plane) :
      Integrable (fun y:Plane=>Ω (time tin τ s) y • kernel (d • x-y)) volume ∧
      Integrable (fun y:Plane=>ωn s y • kernel (x-y)) volume ∧ canonicalVelocity (ωn s) x=un s x:=by
    have htime:=RestartedCanonicalScaling.time_mem hd hΓ htin hEnd' hs
    have hp:=integrable_vorticity_smul_kernel (hCurrent1 _ htime) (hCurrent3 _ htime) (d • x)
    have hn:=RestartedCanonicalScaling.canonicalVelocity_vorticity hd hΓ htin hEnd' hCurrent1 hCurrent3 hs x
    simpa only [hslope,time,hωeq,hVelocity] using And.intro hp hn
  have hField:=TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hS
    (fun _=>1) (μ:=fun _=>ωn) (μ₀:=fun _=>ωn₀) hCanonical
    (fun _=>hTotal) (fun _=>hN1) (fun _=>hNTop)
  have he : ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _=>ωn)=ωn:=by
    funext s x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hField
  refine ⟨hFlow,hCanonical,hTotal,hTags,hJoint,⟨hN1,hNTop⟩,hTagInitial,hRows,?_,?_⟩
  · exact hField.1.congr (fun p hp=>(hRows p.1 hp.1 p.2).2.2.symm)
  · obtain ⟨U,hU,Ao,hAo,Co,hCo,hRange,hspeed,hmod⟩:=hField.2
    refine ⟨U,hU,Ao,hAo,Co,hCo,hRange,?_,?_⟩
    · intro s hs x
      simpa only [(hRows s hs x).2.2] using hspeed s hs x
    · intro s hs x y hxy
      simpa only [(hRows s hs x).2.2,(hRows s hs y).2.2] using hmod s hs x y hxy

end EulerLean.Patch.SourceRestartedNormalizedTransportC1

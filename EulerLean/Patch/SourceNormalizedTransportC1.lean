import EulerLean.Patch.SourceNormalizationExteriorC1
import EulerLean.Patch.SourceNormalizedDiskRearrangement
import EulerLean.Patch.TransportedClusterCanonicalRegularity
import EulerLean.Patch.InitialClusterEnergy
import EulerLean.Euler.SpatialLpScaling

/-!
# Actual source-normalized transport and literal initial disks

Source PDF pp.23--24, (3.11). The SAME original bounded canonical
total and exact tag transports give the actual unshifted normalization
on precisely [0,T/tau], including T=0. The probability components have
divisor ONE; the total vorticity has circulation divisor Gamma. Existing
space/time flow conjugacy and genuine product-measure nonsingularity
are reused, without constructing a different flow or resetting age.

An original initial tag need only equal its translated disk AE. The
normalized initial representative is the LITERAL translated disk, so
its compact support, all Lp memberships, sign, exact height and unit
mass are genuine conclusions. Exact transport is transferred through
the proved initial AE identity; no representative compactness is
inferred from AE equality alone.

Original initial L1/Top data derive current total L1/L3 before the
genuine canonical convolution scaling is used. Actual normalized total
transport then gives closed velocity continuity, finite global speed
and an Osgood modulus. No incoming normalized flow, current norm,
strong path, velocity certificate, Pe, phase or budget is supplied.
This is an actual-data prerequisite, not a concentration improvement,
Euler existence or simultaneous stopped-history construction.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNormalizedTransportC1
open Set Filter MeasureTheory Euler
open CanonicalSpatialRescaling SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem source_data {ι : Type*} {T d Γ τ a : ℝ}
    (hT : 0 ≤ T) (hd : 0 < d) (hΓ : 0 < Γ) (ha : 0 < a) (hτ : τ=d^2/Γ)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X)
    (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (htr : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (b : ι → Plane)
    (hDisk : ∀ i, μ₀ i =ᵐ[volume] InitialClusterEnergy.translatedDensity a (b i)) :
    let S:=T/τ
    let ν:=SourceNormalizationExteriorC1.components 0 τ d μ
    let ν₀:=fun i=>InitialClusterEnergy.translatedDensity (a/d) (d⁻¹ • b i)
    let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
    let Xn:=CanonicalSpatialFlowScaling.flowMap d Γ X
    let Yn:=CanonicalSpatialFlowScaling.flowMap d Γ Y
    Flow.IsInvertibleRegularLagrangianFlowOn S un Xn Yn ∧
      (∀ i, Flow.ExactTransportOn S (ν i) (ν₀ i) Xn) ∧
      (∀ i, AEStronglyMeasurable (Function.uncurry (ν i))
        (((volume : Measure ℝ).restrict (Icc 0 S)).prod (volume : Measure Plane))) ∧
      (∀ i, density d 1 (μ₀ i) =ᵐ[volume] ν₀ i) ∧
      (∀ i, (∀ p : ℝ≥0∞, MemLp (ν₀ i) p volume) ∧ HasCompactSupport (ν₀ i) ∧
        (∀ x, 0≤ν₀ i x ∧ ν₀ i x≤(Real.pi*(a/d)^2)⁻¹) ∧ (∫ x,ν₀ i x)=1) ∧
      ContinuousOn (Function.uncurry un) (Icc (0 : ℝ) S ×ˢ univ) ∧
      ∃ U ≥ 0, ∃ Ao > 0, ∃ Co ≥ 0, 1+2*U*S=Ao ∧
        (∀ s ∈ Icc (0 : ℝ) S, ∀ x, ‖un s x‖≤U) ∧
        ∀ s ∈ Icc (0 : ℝ) S, ∀ x y, ‖x-y‖≤Ao →
          ‖un s x-un s y‖≤Co*Osgood.osgoodModulus Ao ‖x-y‖ := by
  dsimp only
  let S:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d μ
  let ν₀:=fun i=>InitialClusterEnergy.translatedDensity (a/d) (d⁻¹ • b i)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let Xn:=CanonicalSpatialFlowScaling.flowMap d Γ X
  let Yn:=CanonicalSpatialFlowScaling.flowMap d Γ Y
  let ωn:=CanonicalSpatialFlowScaling.vorticity d Γ Ω
  let ωn₀:=density d Γ Ω₀
  have hslope : CanonicalSpatialFlowScaling.slope d Γ=τ:=hτ.symm
  have hτpos : 0<τ:=hslope ▸ CanonicalSpatialFlowScaling.slope_pos hd hΓ
  have hS : 0≤S:=div_nonneg hT hτpos.le
  have hcoef : d/Γ=τ/d:=by rw [hτ];field_simp
  have hVelocity : CanonicalSpatialFlowScaling.velocity d Γ (fun t=>canonicalVelocity (Ω t))=un:=by
    funext s x
    simp only [CanonicalSpatialFlowScaling.velocity,un,velocity,time,zero_add,hslope,hcoef]
  have hνeq (i:ι) : ν i=(fun s=>density d 1 (μ i (τ*s))):=by
    funext s x
    simp only [ν,SourceNormalizationExteriorC1.components,time,zero_add]
  have hFlow : Flow.IsInvertibleRegularLagrangianFlowOn S un Xn Yn:=by
    simpa only [hslope,hVelocity] using CanonicalSpatialFlowScaling.regularLagrangianFlow hd hΓ hT hflow
  have hInitial (i:ι) : density d 1 (μ₀ i)=ᵐ[volume] ν₀ i:=by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne').ae (hDisk i)] with y hy
    change d^2/1*μ₀ i (d • y)=ν₀ i y
    rw [hy]
    exact congrFun (SourceNormalizedDiskRearrangement.density_translated_disk hd ha (b i)) y
  have hTags (i:ι) : Flow.ExactTransportOn S (ν i) (ν₀ i) Xn:=by
    apply (SourceInitialRearrangement.exactTransportOn_congr_initial (hInitial i)).mp
    rw [hνeq i]
    change Flow.ExactTransportOn (T/τ) (fun s=>density d 1 (μ i (τ*s)))
      (density d 1 (μ₀ i)) (CanonicalSpatialFlowScaling.flowMap d Γ X)
    simpa only [hslope] using
      CanonicalSpatialFlowScaling.exactTransport_component hd hΓ (htr i)
  have hJoint (i:ι) : AEStronglyMeasurable (Function.uncurry (ν i))
      (((volume : Measure ℝ).restrict (Icc 0 S)).prod (volume : Measure Plane)):=by
    rw [hνeq i]
    change AEStronglyMeasurable (fun p:ℝ×Plane=>density d 1 (μ i (τ*p.1)) p.2)
      (((volume : Measure ℝ).restrict (Icc 0 (T/τ))).prod (volume : Measure Plane))
    simpa only [hslope] using
      CanonicalSpatialFlowScaling.aestronglyMeasurable_density hd hΓ (hμ i) 1
  have hΩ3 : MemLp Ω₀ 3 volume:=by
    simpa only [ENNReal.ofReal_ofNat] using
      Flow.RegularFlowStrongTransport.memLp_of_one_top hΩ1 hΩTop (by norm_num : (1:ℝ)≤3)
  have hCurrent1 (t:ℝ) (ht:t∈Icc (0:ℝ) T) : MemLp (Ω t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hΩ1 t ht).1
  have hCurrent3 (t:ℝ) (ht:t∈Icc (0:ℝ) T) : MemLp (Ω t) 3 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hΩ3 t ht).1
  have hCanonicalFlow : Flow.IsInvertibleRegularLagrangianFlowOn S
      (fun s=>canonicalVelocity (ωn s)) Xn Yn:=by
    simpa only [hslope] using CanonicalSpatialFlowScaling.regularLagrangianFlow_canonical
      hd hΓ hT hflow hCurrent1 hCurrent3
  have hTotalTr : Flow.ExactTransportOn S ωn ωn₀ Xn:=by
    simpa only [hslope] using CanonicalSpatialFlowScaling.exactTransport_vorticity hd hΓ hΩtr
  have hN1 : MemLp ωn₀ 1 volume:=SpatialLpScaling.memLp_density hd Γ hΩ1
  have hNTop : MemLp ωn₀ ⊤ volume:=SpatialLpScaling.memLp_density hd Γ hΩTop
  have hCan (s:ℝ) (hs:s∈Icc (0:ℝ) S) (x:Plane) : canonicalVelocity (ωn s) x=un s x:=by
    have hh:=CanonicalSpatialFlowScaling.canonicalVelocity_vorticity hd hΓ hCurrent1 hCurrent3
      (s:=s) (by simpa only [hslope] using hs) x
    simpa only [hVelocity] using hh.2
  have hField:=TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hS
    (fun _=>1) (μ:=fun _=>ωn) (μ₀:=fun _=>ωn₀) hCanonicalFlow
    (fun _=>hTotalTr) (fun _=>hN1) (fun _=>hNTop)
  have he : ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _=>ωn)=ωn:=by
    funext s x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hField
  refine ⟨hFlow,hTags,hJoint,hInitial,?_,?_,?_⟩
  · intro i
    exact ⟨fun p=>InitialClusterEnergy.memLp_translatedDensity (a/d) (d⁻¹ • b i) p,
      InitialClusterEnergy.hasCompactSupport_translatedDensity (div_pos ha hd) _,
      InitialClusterEnergy.translatedDensity_nonneg_le _ _,
      InitialClusterEnergy.integral_translatedDensity (div_pos ha hd) _⟩
  · exact hField.1.congr (fun p hp=>(hCan p.1 hp.1 p.2).symm)
  · obtain ⟨U,hU,Ao,hAo,Co,hCo,hRange,hspeed,hmod⟩:=hField.2
    refine ⟨U,hU,Ao,hAo,Co,hCo,hRange,?_,?_⟩
    · intro s hs x
      simpa only [hCan s hs x] using hspeed s hs x
    · intro s hs x y hxy
      simpa only [hCan s hs x,hCan s hs y] using hmod s hs x y hxy

end EulerLean.Patch.SourceNormalizedTransportC1

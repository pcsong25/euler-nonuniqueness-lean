import EulerLean.Patch.SourceNormalizedCentroidC1
import EulerLean.Vortex.SourceSectionRadiusScaling

/-!
# The original physical section and its genuine derivative

Source PDF pp.35--36,60--61: the normalized time is (t-tin)/tau,
with original spatial scale d and the SAME transported components.
Actual first-moment integrability and identities are derived from the
original canonical/tag transport BEFORE the centered radius is scaled.
The literal physical radius equals d^2 times the normalized radius.
An interior normalized section derivative transfers through a genuine
open inverse-time neighborhood to the ORIGINAL physical derivative,
with coefficient d^2/tau. No endpoint jet, moment identity, current
carrier, phase, reset age, crossing or Euler extension is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourcePhysicalSectionRadius
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open Vortex.ConfigurationField Vortex.SourceSectionRadius
open scoped ENNReal Topology

theorem properties {T d τ S : ℝ} (hT : 0<T) (hd : 0<d) (hτ : 0<τ)
    (hS : 0≤S) {tin : ℝ} (htin : 0≤tin) (hEnd : tin+τ*S≤T)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : Fin 4→ℝ→Plane→ℝ) (μ₀ : Fin 4→Plane→ℝ)
    (htr : ∀ i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i,MemLp (μ₀ i) 1 volume) (hTop : ∀ i,MemLp (μ₀ i) ⊤ volume)
    (hCS : ∀ i,HasCompactSupport (μ₀ i))
    (hμ : ∀ i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))) :
    let ν:=fun i s=>CanonicalSpatialRescaling.density d 1 (μ i (time tin τ s))
    let b:=fun t i=>centroid (μ i) t
    let bn:=fun s i=>centroid (ν i) s
    let Yc:=fun s i=>bn s i-Vortex.SourceRigidResidual.mean (bn s)
    (∀ s∈Icc (0:ℝ) S,radius (Yc s)=(d^2)⁻¹*radius (b (time tin τ s)) ∧
      ∀ R:ℝ,radius (Yc s)=R ↔ radius (b (time tin τ s))=d^2*R) ∧
    ∀ s∈Ioo (0:ℝ) S,∀ v:ℝ,HasDerivAt (fun z=>radius (Yc z)) v s →
      HasDerivAt (fun t=>radius (b t)) ((d^2/τ)*v) (time tin τ s) := by
  dsimp only
  let ν:=fun i s=>CanonicalSpatialRescaling.density d 1 (μ i (time tin τ s))
  let b:=fun t i=>centroid (μ i) t
  let bn:=fun s i=>centroid (ν i) s
  let Yc:=fun s i=>bn s i-Vortex.SourceRigidResidual.mean (bn s)
  have hMom (i:Fin 4):=
    (SourceNormalizedCentroidC1.source_data hT hd hτ hS htin hEnd hflow hΩtr hΩ1 hΩTop
      (htr i) (h1 i) (hTop i) (hCS i) (hμ i)).2.2.1
  have hScale (s:ℝ) (hs:s∈Icc (0:ℝ) S) :
      bn s=(fun i=>d⁻¹ • b (time tin τ s) i) := by
    funext i
    exact (hMom i s hs).2.2
  have hRadius (s:ℝ) (hs:s∈Icc (0:ℝ) S) :
      radius (Yc s)=(d^2)⁻¹*radius (b (time tin τ s)) := by
    change radius (fun i=>bn s i-Vortex.SourceRigidResidual.mean (bn s))=_
    rw [Vortex.SourceSectionRadiusScaling.radius_sub_const,hScale s hs,
      Vortex.SourceSectionRadiusScaling.radius_smul,inv_pow]
  have hCancel (s:ℝ) (hs:s∈Icc (0:ℝ) S) :
      d^2*radius (Yc s)=radius (b (time tin τ s)) := by
    rw [hRadius s hs,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hd.ne'),one_mul]
  refine ⟨?_,?_⟩
  · intro s hs
    refine ⟨hRadius s hs,?_⟩
    intro R
    constructor
    · intro hh
      rw [←hCancel s hs,hh]
    · intro hh
      rw [hRadius s hs,hh,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hd.ne'),one_mul]
  · intro s hs v hv
    let tout:=time tin τ s
    let invTime:=fun t:ℝ=>(t-tin)/τ
    have hInv:invTime tout=s := by
      dsimp only [invTime,tout,time]
      rw [add_sub_cancel_left,mul_div_cancel_left₀ s hτ.ne']
    have hTimeInv (t:ℝ) : time tin τ (invTime t)=t := by
      dsimp only [time,invTime]
      rw [mul_div_cancel₀ _ hτ.ne']
      ring
    have hInvD:HasDerivAt invTime (1/τ) tout:=
      ((hasDerivAt_id tout).sub_const tin).div_const τ
    have hInvC:ContinuousAt invTime tout:=hInvD.continuousAt
    have hEq : (fun t=>d^2*radius (Yc (invTime t))) =ᶠ[𝓝 tout] (fun t=>radius (b t)) := by
      have hNear : ∀ᶠ t in 𝓝 tout,invTime t∈Ioo (0:ℝ) S:=
        hInvC.preimage_mem_nhds (by rw [hInv];exact isOpen_Ioo.mem_nhds hs)
      filter_upwards [hNear] with t ht
      simpa only [hTimeInv t] using hCancel (invTime t) (Ioo_subset_Icc_self ht)
    have hvAt:HasDerivAt (fun z=>radius (Yc z)) v (invTime tout) := by rwa [hInv]
    have hComp:HasDerivAt (fun t=>d^2*radius (Yc (invTime t))) ((d^2/τ)*v) tout := by
      simpa only [Function.comp_def,smul_eq_mul,div_eq_mul_inv,mul_assoc,one_mul] using!
        (hvAt.scomp tout hInvD).const_mul (d^2)
    exact hComp.congr_of_eventuallyEq hEq.symm

end EulerLean.Patch.SourcePhysicalSectionRadius

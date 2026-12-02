import EulerLean.Patch.CanonicalSignedImpulseDynamicsC1
import EulerLean.Patch.TransportedHierarchyIdentification

/-!
# Actual signed-impulse evolution with the whole-index remote field

Source printed43--44, before(5.5). The original INITIAL finite partition
identifies the actual total and whole-index component fields after
genuine kernel integrability. The generated impulse has true AC/interior
jets and FTC from physical timeZERO. No current impulse cancellation,
assigned growth, spatial bound, graph, chart or phase is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySignedImpulseDynamicsC1
open Set Filter MeasureTheory Euler TransportMoment Vortex.ConfigurationField
open scoped ENNReal Topology

theorem at_index {T q L:ℝ} (hT:0<T) {m N:ℕ} (hmN:m≤N)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun s=>canonicalVelocity (Ω s)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀j≤N,∀i,Flow.ExactTransportOn T (μ j i) (μ₀ j i) X)
    (hInit:Ω₀=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1:∀j≤N,∀i,MemLp (μ₀ j i) 1 volume)
    (hTop:∀j≤N,∀i,MemLp (μ₀ j i) ⊤ volume)
    (hCS:∀i,HasCompactSupport (μ₀ m i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ m i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))):
    let Γ:=Scales.Gamma q L m
    let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ m)
    let u:=fun t=>canonicalVelocity (Ω t)
    let F:=fun t=>HierarchyExteriorFiniteGradient.field q L N m strength (fun j i=>μ j i t)
    let I:=centroid ω
    let R:=centroidRate ω F
    (∀t∈Icc (0:ℝ) T,(fun x=>u t x-canonicalVelocity (ω t) x)=F t) ∧
    AbsolutelyContinuousOnInterval I 0 T ∧ ContDiffOn ℝ 1 I (Ioo 0 T) ∧
      ContinuousOn R (Icc 0 T) ∧ Integrable R ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
      (∀t∈Icc (0:ℝ) T,
        (∀i,Integrable (fun x:Plane=>μ m i t x • x) volume ∧
          Integrable (fun x:Plane=>μ m i t x • u t x) volume ∧
          Integrable (fun x:Plane=>μ m i t x • canonicalVelocity (ω t) x) volume ∧
          Integrable (fun x:Plane=>μ m i t x • F t x) volume) ∧
        Integrable (fun x:Plane=>ω t x • x) volume ∧
        Integrable (fun x:Plane=>ω t x • u t x) volume ∧
        Integrable (fun x:Plane=>ω t x • canonicalVelocity (ω t) x) volume ∧
        Integrable (fun x:Plane=>ω t x • F t x) volume ∧
        I t=(∑i:Fin 4,(Γ*strength i) • CorrectedEnergyStatic.center (μ m i t)) ∧
        (∫x:Plane,ω t x • canonicalVelocity (ω t) x)=0 ∧ centroidRate ω u t=R t) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt I (R t) t) ∧
      ∀t∈Icc (0:ℝ) T,I t=I 0+∫s in 0..t,R s :=by
  dsimp only
  let Γ:=Scales.Gamma q L m
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ m)
  let u:=fun t=>canonicalVelocity (Ω t)
  let V:=ClusterVarianceDynamics.exteriorField (fun i=>Γ*strength i) (μ m) u
  let F:=fun t=>HierarchyExteriorFiniteGradient.field q L N m strength (fun j i=>μ j i t)
  let I:=centroid ω
  let R:=centroidRate ω F
  have hNow1 (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (h1 j hj i) t ht).1
  have hNowTop (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (hTop j hj i) t ht).1
  have hV (t:ℝ) (ht:t∈Icc (0:ℝ) T):V t=F t:=by
    funext x
    have hTotal:=TransportedHierarchyIdentification.canonical_at q L N strength hflow hΩtr hΩ1 hΩTop
      μ μ₀ htr hInit h1 hTop t ht x
    have hComponent:=ClusterImpulse.canonical_vorticity (fun i=>Γ*strength i)
      (fun i=>μ m i t) (hNow1 t ht m hmN) (hNowTop t ht m hmN) x
    change canonicalVelocity (Ω t) x-canonicalVelocity (ω t) x=F t x
    rw [hTotal.2.2.2.2]
    have hc:canonicalVelocity (ω t) x=HierarchyVelocitySplitting.configuration q L strength (fun j i=>μ j i t) m x:=
      hComponent
    rw [hc,HierarchyVelocitySplitting.total_split q L hmN,add_sub_cancel_right]
  obtain ⟨hAC,hC1,hVC,_,hCurrent,hJet,_⟩:=CanonicalSignedImpulseDynamicsC1.four_tag
    hT hflow hΩtr hΩ1 hΩTop Γ (μ m) (μ₀ m) (htr m hmN) (h1 m hmN) (hTop m hmN) hCS hμ
  have hRate (t:ℝ) (ht:t∈Icc (0:ℝ) T):centroidRate ω V t=R t:=by
    change (∫x:Plane,ω t x • V t x)=(∫x:Plane,ω t x • F t x)
    rw [hV t ht]
  have hRC:ContinuousOn R (Icc 0 T):=hVC.congr (fun t ht=>(hRate t ht).symm)
  have hRI:Integrable R ((volume:Measure ℝ).restrict (Icc 0 T)):=hRC.integrableOn_compact isCompact_Icc
  have hD (t:ℝ) (ht:t∈Ioo (0:ℝ) T):HasDerivAt I (R t) t:=
    (hJet t ht).congr_deriv (hRate t (Ioo_subset_Icc_self ht))
  have hAE:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),HasDerivAt I (R t) t:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun t ht=>hD t ht)
  refine ⟨hV,hAC,hC1,hRC,hRI,?_,hD,PlanarACIntegralEquation.eq_integral hT.le hAC hRI hAE⟩
  intro t ht
  have hc:=hCurrent t ht
  change (∀i,Integrable (fun x:Plane=>μ m i t x • x) volume ∧
      Integrable (fun x:Plane=>μ m i t x • u t x) volume ∧
      Integrable (fun x:Plane=>μ m i t x • canonicalVelocity (ω t) x) volume ∧
      Integrable (fun x:Plane=>μ m i t x • V t x) volume) ∧
    Integrable (fun x:Plane=>ω t x • x) volume ∧
    Integrable (fun x:Plane=>ω t x • u t x) volume ∧
    Integrable (fun x:Plane=>ω t x • canonicalVelocity (ω t) x) volume ∧
    Integrable (fun x:Plane=>ω t x • V t x) volume ∧
    I t=(∑i:Fin 4,(Γ*strength i) • CorrectedEnergyStatic.center (μ m i t)) ∧
    (∫x:Plane,ω t x • canonicalVelocity (ω t) x)=0 ∧ centroidRate ω u t=centroidRate ω V t at hc
  simpa only [hV t ht,hRate t ht] using hc

end EulerLean.Patch.HierarchySignedImpulseDynamicsC1

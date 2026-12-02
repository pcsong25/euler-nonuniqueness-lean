import EulerLean.Patch.CanonicalNormalizedPairDynamicsC1
import EulerLean.Patch.CanonicalFourTagVectorPerturbationC1

/-!
# Actual normalized pair-vector perturbations with grouped companion decay

Source PDF23,41--42. The actual original probability tags, physical
whole convex receiver geometry and actual exterior C2/gradient/Hessian
caps give the true physical pair perturbations. BOTH physical and raw
normalized moment rows are integrable BEFORE the actual variance and
centroid scaling identities. The original clock tau=d^2/Gamma cancels
Gamma exactly, retaining all normalized component variances separately.
No pair error, variance bound, point ODE, phase or isolated orbit is input.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalNormalizedPairVectorPerturbationC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField
open SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem scale_cost {d Γ τ ell:ℝ} (hd:d≠0) (hΓ:Γ≠0) (he:ell≠0)
    (hτ:τ=d^2/Γ) (r Lobs Lsrc vobs vsrc A H:ℝ):
    (τ/d)*(Γ*((6/(d*ell)^4)*(d*Lsrc)*(d^2*vobs)+
      ((88/(d*ell)^4)*(d^2*vsrc))*(d*Lobs+2*(d*r)))+
      (A*(d*Lobs)+H*(d^2*vobs)))=
    (6/ell^4)*Lsrc*vobs+((88/ell^4)*vsrc)*(Lobs+2*r)+
      (τ*A)*Lobs+(τ*d*H)*vobs:=by
  rw [hτ]
  field_simp
  ring

theorem bound_at {T d Γ τ S tin:ℝ} (hT:0<T) (hd:0<d) (hΓ:0<Γ)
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
    {s r ell:ℝ} (hs:s∈Ioo (0:ℝ) S) (hr:0<r) (hell:0<ell) (hfar:4*r≤ell)
    (hCarrier:∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (TransportMoment.centroid (μ i) (time tin τ s)) (d*r)→μ i (time tin τ s) x=0)
    {S₁ S₂:Set Plane} (hS₁:Convex ℝ S₁) (hS₂:Convex ℝ S₂)
    (hObs₁:∀i:Fin 4,i=0∨i=2→Metric.closedBall (TransportMoment.centroid (μ i) (time tin τ s)) (2*(d*r))⊆S₁)
    (hGap₁:∀x∈S₁,d*ell≤‖x-TransportMoment.centroid (μ 1) (time tin τ s)‖ ∧
      d*ell≤‖x-TransportMoment.centroid (μ 3) (time tin τ s)‖)
    (hObs₂:∀i:Fin 4,i=1∨i=3→Metric.closedBall (TransportMoment.centroid (μ i) (time tin τ s)) (2*(d*r))⊆S₂)
    (hGap₂:∀x∈S₂,d*ell≤‖x-TransportMoment.centroid (μ 0) (time tin τ s)‖ ∧
      d*ell≤‖x-TransportMoment.centroid (μ 2) (time tin τ s)‖)
    {W:Set Plane} (hW:Convex ℝ W)
    (hObs:∀i:Fin 4,Metric.closedBall (TransportMoment.centroid (μ i) (time tin τ s)) (2*(d*r))⊆W)
    {A H:ℝ}
    (hC:∀x∈W,ContDiffAt ℝ 2
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s)) x)
    (hA:∀x∈W,‖fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s)) x‖≤A)
    (hH:∀x∈W,‖fderiv ℝ (fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s))) x‖≤H) :
    let ν:=SourceNormalizationExteriorC1.components tin τ d μ
    let y:=fun u i=>TransportMoment.centroid (ν i) u
    let v:=fun i=>CorrectedEnergyStatic.variance (ν i s)
    (∀i,Integrable (fun x:Plane=>μ i (time tin τ s) x • x) volume ∧
      Integrable (fun z:Plane=>ν i s z • z) volume ∧
      Integrable (fun x:Plane=>μ i (time tin τ s) x*‖x-TransportMoment.centroid (μ i) (time tin τ s)‖^2) volume ∧
      Integrable (fun z:Plane=>ν i s z*‖z-y s i‖^2) volume ∧
      v i=(d⁻¹)^2*CorrectedEnergyStatic.variance (μ i (time tin τ s))) ∧
    HasDerivAt (fun u=>GeneralPairs.d₁ (y u)) (deriv (fun u=>GeneralPairs.d₁ (y u)) s) s ∧
    HasDerivAt (fun u=>GeneralPairs.d₂ (y u)) (deriv (fun u=>GeneralPairs.d₂ (y u)) s) s ∧
    ‖deriv (fun u=>GeneralPairs.d₁ (y u)) s-
      GeneralPairs.vectorRate (GeneralPairs.q (y s)) (GeneralPairs.d₁ (y s)) (GeneralPairs.d₂ (y s))‖≤
        (6/ell^4)*‖GeneralPairs.d₂ (y s)‖*(v 0+v 2)+
          ((88/ell^4)*(v 1+v 3))*(‖GeneralPairs.d₁ (y s)‖+2*r)+
          (τ*A)*‖GeneralPairs.d₁ (y s)‖+(τ*d*H)*(v 0+v 2) ∧
    ‖deriv (fun u=>GeneralPairs.d₂ (y u)) s-
      GeneralPairs.vectorRate (-GeneralPairs.q (y s)) (GeneralPairs.d₂ (y s)) (GeneralPairs.d₁ (y s))‖≤
        (6/ell^4)*‖GeneralPairs.d₁ (y s)‖*(v 1+v 3)+
          ((88/ell^4)*(v 0+v 2))*(‖GeneralPairs.d₂ (y s)‖+2*r)+
          (τ*A)*‖GeneralPairs.d₂ (y s)‖+(τ*d*H)*(v 1+v 3) :=by
  dsimp only
  let t:=time tin τ s
  let ν:=SourceNormalizationExteriorC1.components tin τ d μ
  let y:=fun u i=>TransportMoment.centroid (ν i) u
  let b:=fun u i=>TransportMoment.centroid (μ i) u
  let v:=fun i=>CorrectedEnergyStatic.variance (ν i s)
  let vp:=fun i=>CorrectedEnergyStatic.variance (μ i t)
  have htau:0<τ:=by rw [hτ];exact div_pos (sq_pos_of_pos hd) hΓ
  have ht:t∈Ioo (0:ℝ) T:=by
    have hl:=mul_pos htau hs.1
    have hu:=mul_lt_mul_of_pos_left hs.2 htau
    constructor <;> dsimp only [t,time] <;> linarith only [hl,hu,htin,hEnd]
  have hn:=CanonicalNormalizedPairDynamicsC1.source_data hT hd hΓ hτ hS htin hEnd
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hc hμ
  have hMom (i:Fin 4):=hn.1 s (Ioo_subset_Icc_self hs) i
  have hp (i:Fin 4):=IntervalClusterEnergy.transported_patch_properties hT hflow (htr i)
    (h1 i) (hTop i) (hpos i) (hmass i) (Ioo_subset_Icc_self ht)
  have hCM (i:Fin 4):=SourceProbabilityMoments.centered_moment hd (hp i).2.1
    ((hCarrier i).mono (fun x hx hn=>hx (fun hi=>hn (Metric.ball_subset_closedBall hi)))) (hp i).2.2.1 2
  have hv (i:Fin 4):v i=(d⁻¹)^2*vp i:=(hCM i).2.2.2.2.2.1
  have hvp (i:Fin 4):vp i=d^2*v i:=by rw [hv];field_simp
  have hCenter (i:Fin 4):y s i=d⁻¹ • b t i:=(hMom i).2.2
  have hD1:‖GeneralPairs.d₁ (b t)‖=d*‖GeneralPairs.d₁ (y s)‖:=by
    have he:GeneralPairs.d₁ (b t)=d • GeneralPairs.d₁ (y s):=by
      simp only [GeneralPairs.d₁,hCenter,smul_sub,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    rw [he,norm_smul,Real.norm_of_nonneg hd.le]
  have hD2:‖GeneralPairs.d₂ (b t)‖=d*‖GeneralPairs.d₂ (y s)‖:=by
    have he:GeneralPairs.d₂ (b t)=d • GeneralPairs.d₂ (y s):=by
      simp only [GeneralPairs.d₂,hCenter,smul_sub,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    rw [he,norm_smul,Real.norm_of_nonneg hd.le]
  have hPhysical:=CanonicalFourTagVectorPerturbationC1.bound_at hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀
    htr h1 hTop hc hμ hpos hmass ht (mul_pos hd hr) (mul_pos hd hell)
    (by nlinarith only [mul_le_mul_of_nonneg_left hfar hd.le]) hCarrier
    hS₁ hS₂ hObs₁ hGap₁ hObs₂ hGap₂ hW hObs hC hA hH
  have hP:=((CanonicalFourTagPairDynamicsC1.source_data hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀ htr h1 hTop hc hμ).2.2 t ht)
  have hN:=hn.2.2.2.2 s hs
  have hNorm1:‖deriv (fun u=>GeneralPairs.d₁ (y u)) s-
      GeneralPairs.vectorRate (GeneralPairs.q (y s)) (GeneralPairs.d₁ (y s)) (GeneralPairs.d₂ (y s))‖=
      (τ/d)*‖deriv (fun u=>GeneralPairs.d₁ (b u)) t-
      Γ • GeneralPairs.vectorRate (GeneralPairs.q (b t)) (GeneralPairs.d₁ (b t)) (GeneralPairs.d₂ (b t))‖:=by
    rw [hN.1.deriv,hP.2.1.deriv,add_sub_cancel_left,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (div_nonneg htau.le hd.le)]
  have hNorm2:‖deriv (fun u=>GeneralPairs.d₂ (y u)) s-
      GeneralPairs.vectorRate (-GeneralPairs.q (y s)) (GeneralPairs.d₂ (y s)) (GeneralPairs.d₁ (y s))‖=
      (τ/d)*‖deriv (fun u=>GeneralPairs.d₂ (b u)) t-
      Γ • GeneralPairs.vectorRate (-GeneralPairs.q (b t)) (GeneralPairs.d₂ (b t)) (GeneralPairs.d₁ (b t))‖:=by
    rw [hN.2.1.deriv,hP.2.2.1.deriv,add_sub_cancel_left,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (div_nonneg htau.le hd.le)]
  refine ⟨?_,hN.1.differentiableAt.hasDerivAt,hN.2.1.differentiableAt.hasDerivAt,?_,?_⟩
  · intro i
    exact ⟨(hMom i).1,(hMom i).2.1,(hCM i).2.2.2.1,(hCM i).2.2.2.2.1,hv i⟩
  · rw [hNorm1]
    apply (mul_le_mul_of_nonneg_left hPhysical.2.2.1 (div_nonneg htau.le hd.le)).trans_eq
    change (τ/d)*(|Γ| *((6/(d*ell)^4)*‖GeneralPairs.d₂ (b t)‖*(vp 0+vp 2)+
      ((88/(d*ell)^4)*(vp 1+vp 3))*(‖GeneralPairs.d₁ (b t)‖+2*(d*r)))+
      (A*‖GeneralPairs.d₁ (b t)‖+H*(vp 0+vp 2)))=_
    rw [abs_of_pos hΓ,hD1,hD2,hvp 0,hvp 1,hvp 2,hvp 3,←mul_add,←mul_add]
    exact scale_cost hd.ne' hΓ.ne' hell.ne' hτ r _ _ _ _ A H
  · rw [hNorm2]
    apply (mul_le_mul_of_nonneg_left hPhysical.2.2.2 (div_nonneg htau.le hd.le)).trans_eq
    change (τ/d)*(|Γ| *((6/(d*ell)^4)*‖GeneralPairs.d₁ (b t)‖*(vp 1+vp 3)+
      ((88/(d*ell)^4)*(vp 0+vp 2))*(‖GeneralPairs.d₂ (b t)‖+2*(d*r)))+
      (A*‖GeneralPairs.d₂ (b t)‖+H*(vp 1+vp 3)))=_
    rw [abs_of_pos hΓ,hD1,hD2,hvp 0,hvp 1,hvp 2,hvp 3,←mul_add,←mul_add]
    exact scale_cost hd.ne' hΓ.ne' hell.ne' hτ r _ _ _ _ A H

end EulerLean.Patch.CanonicalNormalizedPairVectorPerturbationC1

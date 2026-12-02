import EulerLean.Patch.CanonicalNormalizedPairDynamicsC1
import EulerLean.Patch.CanonicalFourTagMidpointPerturbationC1
import EulerLean.Patch.IntervalClusterEnergy

/-!
# Actual normalized translated-midpoint perturbations

Source PDF23,41--42. Raw probability normalization and the original
elapsed clock are unchanged. Only pair midpoints subtract the SAME
actual exterior reference anchored at the physical mean at tin. Genuine
current probability and BOTH moment rows precede actual variance/length
scaling. Original physical midpoint jets and caps then yield the source
midpoint-row factors1024/ell^3, tau*A and tau*d*H/2.
No variance cap, error law, reference ODE, orbit or growth is input.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalNormalizedPairMidpointPerturbationC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField
open SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem scale_cost {d Γ τ ell:ℝ} (hd:d≠0) (hΓ:Γ≠0) (hτ:τ=d^2/Γ)
    (vs vo Lm Lv A H:ℝ):
    (τ/d)*((1024*Γ/(d*ell)^3)*(d^2*vs)+(H/2)*(d^2*vo)+A*(d*Lm+(d*Lv)/2))=
    (1024/ell^3)*vs+(τ*d*H/2)*vo+(τ*A)*(Lm+Lv/2):=by
  have hc:τ*Γ=d^2:=by rw [hτ,div_mul_cancel₀ _ hΓ]
  have hpow:d^2*d^2=d*d^3:=by simp only [pow_succ,pow_zero];ac_rfl
  have hCancel:(τ*Γ*d^2)/(d*d^3)=1:=by
    rw [hc,hpow,div_self (mul_ne_zero hd (pow_ne_zero 3 hd))]
  have hLinear (z:ℝ):(τ/d)*(d*z)=τ*z:=by rw [←mul_assoc,div_mul_cancel₀ _ hd]
  have hQuadratic (z:ℝ):(τ/d)*(d^2*z)=(τ*d)*z:=by
    rw [pow_two,mul_assoc,hLinear,←mul_assoc]
  have hI:(τ/d)*((1024*Γ/(d*ell)^3)*(d^2*vs))=(1024/ell^3)*vs:=by
    calc
      _=((1024/ell^3)*vs)*((τ*Γ*d^2)/(d*d^3)):=by
        simp only [div_eq_mul_inv,mul_pow,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm]
      _=_:=by rw [hCancel,mul_one]
  have hH:(τ/d)*((H/2)*(d^2*vo))=(τ*d*H/2)*vo:=by
    calc
      _=(τ/d)*(d^2*((H/2)*vo)):=by ac_rfl
      _=(τ*d)*((H/2)*vo):=hQuadratic _
      _=_:=by simp only [div_eq_mul_inv];ac_rfl
  have hA:(τ/d)*(A*(d*Lm+(d*Lv)/2))=(τ*A)*(Lm+Lv/2):=by
    rw [show d*Lm+(d*Lv)/2=d*(Lm+Lv/2) by rw [mul_add,mul_div_assoc]]
    calc
      _=(τ/d)*(d*(A*(Lm+Lv/2))):=by ac_rfl
      _=τ*(A*(Lm+Lv/2)):=hLinear _
      _=_:=(mul_assoc _ _ _).symm
  rw [mul_add,mul_add,hI,hH,hA]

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
    {s r ell A H:ℝ} (hs:s∈Ioo (0:ℝ) S) (hr:0<r) (hell:0<ell) (hrl:r≤ell/8)
    (hCarrier:∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (TransportMoment.centroid (μ i) (time tin τ s)) (d*r)→μ i (time tin τ s) x=0)
    (hsep:∀i j:Fin 4,j≠i→d*ell≤‖TransportMoment.centroid (μ i) (time tin τ s)-
      TransportMoment.centroid (μ j) (time tin τ s)‖)
    {W:Set Plane} (hW:Convex ℝ W)
    (hObs:∀i:Fin 4,Metric.closedBall (TransportMoment.centroid (μ i) (time tin τ s)) (2*(d*r))⊆W)
    (hRefMem:CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin (time tin τ s)∈W)
    (hC:∀x∈W,ContDiffAt ℝ 2
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s)) x)
    (hA:∀x∈W,‖fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s)) x‖≤A)
    (hH:∀x∈W,‖fderiv ℝ (fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s))) x‖≤H) :
    let ν:=SourceNormalizationExteriorC1.components tin τ d μ
    let y:=fun u i=>TransportMoment.centroid (ν i) u
    let c:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin
    let m₁:=fun u=>GeneralPairs.m₁ (y u)-d⁻¹ • c (time tin τ u)
    let m₂:=fun u=>GeneralPairs.m₂ (y u)-d⁻¹ • c (time tin τ u)
    let v:=fun i=>CorrectedEnergyStatic.variance (ν i s)
    (∀i,Integrable (fun x:Plane=>μ i (time tin τ s) x • x) volume ∧
      Integrable (fun z:Plane=>ν i s z • z) volume ∧
      Integrable (fun x:Plane=>μ i (time tin τ s) x*‖x-TransportMoment.centroid (μ i) (time tin τ s)‖^2) volume ∧
      Integrable (fun z:Plane=>ν i s z*‖z-y s i‖^2) volume ∧
      v i=(d⁻¹)^2*CorrectedEnergyStatic.variance (μ i (time tin τ s))) ∧
    HasDerivAt m₁ (deriv m₁ s) s ∧ HasDerivAt m₂ (deriv m₂ s) s ∧
    ‖deriv m₁ s-(-kernel (GeneralPairs.d₁ (y s))+
      GeneralPairs.midpointCorrection (GeneralPairs.q (y s)) (GeneralPairs.d₁ (y s)) (GeneralPairs.d₂ (y s)))‖≤
      (1024/ell^3)*(∑j,v j)+(τ*d*H/2)*(v 0+v 2)+(τ*A)*(‖m₁ s‖+‖GeneralPairs.d₁ (y s)‖/2) ∧
    ‖deriv m₂ s-(-kernel (GeneralPairs.d₂ (y s))+
      GeneralPairs.midpointCorrection (-GeneralPairs.q (y s)) (GeneralPairs.d₂ (y s)) (GeneralPairs.d₁ (y s)))‖≤
      (1024/ell^3)*(∑j,v j)+(τ*d*H/2)*(v 1+v 3)+(τ*A)*(‖m₂ s‖+‖GeneralPairs.d₂ (y s)‖/2) :=by
  dsimp only
  let t:=time tin τ s
  let ν:=SourceNormalizationExteriorC1.components tin τ d μ
  let y:=fun u i=>TransportMoment.centroid (ν i) u
  let b:=fun u i=>TransportMoment.centroid (μ i) u
  let c:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin
  let m₁:=fun u=>GeneralPairs.m₁ (y u)-d⁻¹ • c (time tin τ u)
  let m₂:=fun u=>GeneralPairs.m₂ (y u)-d⁻¹ • c (time tin τ u)
  let p₁:=fun u=>GeneralPairs.m₁ (b u)-c u
  let p₂:=fun u=>GeneralPairs.m₂ (b u)-c u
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
  have hvp (i:Fin 4):vp i=d^2*v i:=by
    rw [hv,←mul_assoc,←mul_pow,mul_inv_cancel₀ hd.ne',one_pow,one_mul]
  have hCenter (i:Fin 4):y s i=d⁻¹ • b t i:=(hMom i).2.2
  have hPair (i j:Fin 4):((b t i+b t j)/2-c t)=d • ((y s i+y s j)/2-d⁻¹ • c t):=by
    rw [smul_sub,←smul_div_assoc,smul_add,hCenter i,hCenter j]
    simp only [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hM1:‖p₁ t‖=d*‖m₁ s‖:=by
    rw [show p₁ t=d • m₁ s from hPair 0 2,norm_smul,Real.norm_of_nonneg hd.le]
  have hM2:‖p₂ t‖=d*‖m₂ s‖:=by
    rw [show p₂ t=d • m₂ s from hPair 1 3,norm_smul,Real.norm_of_nonneg hd.le]
  have hD1:‖GeneralPairs.d₁ (b t)‖=d*‖GeneralPairs.d₁ (y s)‖:=by
    have he:GeneralPairs.d₁ (b t)=d • GeneralPairs.d₁ (y s):=by
      simp only [GeneralPairs.d₁,hCenter,smul_sub,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    rw [he,norm_smul,Real.norm_of_nonneg hd.le]
  have hD2:‖GeneralPairs.d₂ (b t)‖=d*‖GeneralPairs.d₂ (y s)‖:=by
    have he:GeneralPairs.d₂ (b t)=d • GeneralPairs.d₂ (y s):=by
      simp only [GeneralPairs.d₂,hCenter,smul_sub,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    rw [he,norm_smul,Real.norm_of_nonneg hd.le]
  have hout:tin∈Icc (0:ℝ) T:=⟨htin,by linarith only [hEnd,mul_nonneg htau.le hS]⟩
  have hPhysical:=CanonicalFourTagMidpointPerturbationC1.bound_at hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀
    htr h1 hTop hc hμ hpos hmass hout ht (mul_pos hd hr) (mul_pos hd hell)
    (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hrl hd.le) hCarrier hsep
    hW hObs hRefMem hC hA hH
  have hP:=((CanonicalFourTagPairDynamicsC1.source_data hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀ htr h1 hTop hc hμ).2.2 t ht)
  let V:=ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t))
  let E:=fun u i=>ClusterImpulse.internalError (fun j=>Γ*strength j) (fun j=>μ j u) i+
    (∫x:Plane,μ i u x • V u x)
  have hP1:HasDerivAt p₁ (Γ • (-kernel (GeneralPairs.d₁ (b t))+
      GeneralPairs.midpointCorrection (GeneralPairs.q (b t)) (GeneralPairs.d₁ (b t)) (GeneralPairs.d₂ (b t)))+
      (E t 0+E t 2)/2-V t (c t)) t:=hP.2.2.2.1.sub hPhysical.1
  have hP2:HasDerivAt p₂ (Γ • (-kernel (GeneralPairs.d₂ (b t))+
      GeneralPairs.midpointCorrection (-GeneralPairs.q (b t)) (GeneralPairs.d₂ (b t)) (GeneralPairs.d₁ (b t)))+
      (E t 1+E t 3)/2-V t (c t)) t:=hP.2.2.2.2.sub hPhysical.1
  have hN:=hn.2.2.2.2 s hs
  have hNorm1:‖deriv m₁ s-(-kernel (GeneralPairs.d₁ (y s))+
      GeneralPairs.midpointCorrection (GeneralPairs.q (y s)) (GeneralPairs.d₁ (y s)) (GeneralPairs.d₂ (y s)))‖=
      (τ/d)*‖deriv p₁ t-Γ • (-kernel (GeneralPairs.d₁ (b t))+
      GeneralPairs.midpointCorrection (GeneralPairs.q (b t)) (GeneralPairs.d₁ (b t)) (GeneralPairs.d₂ (b t)))‖:=by
    rw [hN.2.2.1.deriv,hP1.deriv,add_sub_cancel_left,sub_right_comm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (div_nonneg htau.le hd.le)]
  have hNorm2:‖deriv m₂ s-(-kernel (GeneralPairs.d₂ (y s))+
      GeneralPairs.midpointCorrection (-GeneralPairs.q (y s)) (GeneralPairs.d₂ (y s)) (GeneralPairs.d₁ (y s)))‖=
      (τ/d)*‖deriv p₂ t-Γ • (-kernel (GeneralPairs.d₂ (b t))+
      GeneralPairs.midpointCorrection (-GeneralPairs.q (b t)) (GeneralPairs.d₂ (b t)) (GeneralPairs.d₁ (b t)))‖:=by
    rw [hN.2.2.2.deriv,hP2.deriv,add_sub_cancel_left,sub_right_comm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (div_nonneg htau.le hd.le)]
  have hSum:(∑j,vp j)=d^2*(∑j,v j):=by simp only [hvp,Finset.mul_sum]
  refine ⟨?_,hN.2.2.1.differentiableAt.hasDerivAt,hN.2.2.2.differentiableAt.hasDerivAt,?_,?_⟩
  · intro i
    exact ⟨(hMom i).1,(hMom i).2.1,(hCM i).2.2.2.1,(hCM i).2.2.2.2.1,hv i⟩
  · rw [hNorm1]
    apply (mul_le_mul_of_nonneg_left hPhysical.2.2.2.1 (div_nonneg htau.le hd.le)).trans_eq
    change (τ/d)*((1024*|Γ|/(d*ell)^3)*(∑j,vp j)+(H/2)*(vp 0+vp 2)+
      A*(‖p₁ t‖+‖GeneralPairs.d₁ (b t)‖/2))=_
    rw [abs_of_pos hΓ,hSum,hvp 0,hvp 2,hM1,hD1,←mul_add]
    exact scale_cost hd.ne' hΓ.ne' hτ _ _ _ _ A H
  · rw [hNorm2]
    apply (mul_le_mul_of_nonneg_left hPhysical.2.2.2.2 (div_nonneg htau.le hd.le)).trans_eq
    change (τ/d)*((1024*|Γ|/(d*ell)^3)*(∑j,vp j)+(H/2)*(vp 1+vp 3)+
      A*(‖p₂ t‖+‖GeneralPairs.d₂ (b t)‖/2))=_
    rw [abs_of_pos hΓ,hSum,hvp 1,hvp 3,hM2,hD2,←mul_add]
    exact scale_cost hd.ne' hΓ.ne' hτ _ _ _ _ A H

end EulerLean.Patch.CanonicalNormalizedPairMidpointPerturbationC1

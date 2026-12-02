import EulerLean.Patch.CanonicalOutgoingPairMaximumDiniC1
import EulerLean.Foundation.OutgoingCoupledGrowth

/-!
# Source Lemma 5.3 for actual stopped canonical outgoing pairs

Printed41-42, (5.6)-(5.7): two fixed constants precede all physical data.
The literal initial four-way maximum and normalized variance budget are
separate. Actual transport derives the Dini rows and AC; no desired row,
hierarchy-stage oracle or growth bound is an input. All carriers, exterior
caps and stopped pair geometry are explicit. No nonexit is asserted.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceOutgoingPairComparison
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField
open SourceNormalizationJetsC1
open scoped ENNReal Topology

private def growthConstant (K C:ℝ):ℝ :=
  let C₁:=C*K*Real.exp (C*(1/(2*K^2)+1))
  let C₂:=1+C*(2+C₁)
  let Cx:=C₂*Real.exp (C₂*(1/(2*K^2)+1))
  let Cy:=C₁*(1+Cx)
  Cx+Cy

private theorem growthConstant_ge {K C:ℝ} (hK:1≤K) (hC:1≤C):1≤growthConstant K C:=by
  dsimp only [growthConstant]
  have hC₁:0≤C*K*Real.exp (C*(1/(2*K^2)+1)):=by positivity
  have hC₂:1≤1+C*(2+C*K*Real.exp (C*(1/(2*K^2)+1))):=
    le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hC) (by positivity))
  have hExp:1≤Real.exp ((1+C*(2+C*K*Real.exp (C*(1/(2*K^2)+1))))*(1/(2*K^2)+1)):=
    Real.one_le_exp_iff.mpr (by positivity)
  have hCx:=one_le_mul_of_one_le_of_one_le hC₂ hExp
  exact hCx.trans (le_add_of_nonneg_right (by positivity))

private theorem maximum_ac {f g:ℝ→ℝ} {a b:ℝ}
    (hf:AbsolutelyContinuousOnInterval f a b) (hg:AbsolutelyContinuousOnInterval g a b):
    AbsolutelyContinuousOnInterval (fun t=>max (f t) (g t)) a b:=by
  have hn:=Euler.absolutelyContinuousOnInterval_comp_lipschitz (hf.sub hg) lipschitzWith_one_norm
  have h:=((hf.add hg).add hn).const_mul (1/2:ℝ)
  convert h using 1
  ext t
  simp only [Pi.add_apply,Pi.sub_apply,Real.norm_eq_abs]
  rcases le_total (f t) (g t) with ht|ht
  · rw [max_eq_right ht,abs_of_nonpos (sub_nonpos.mpr ht)];ring
  · rw [max_eq_left ht,abs_of_nonneg (sub_nonneg.mpr ht)];ring

private theorem ae_deriv_le_of_dini {f F:ℝ→ℝ} {S:ℝ}
    (hf:AbsolutelyContinuousOnInterval f 0 S)
    (hD:∀s∈Ico (0:ℝ) S,∀ε>0,
      ∀ᶠh:ℝ in 𝓝[>] 0,(f (s+h)-f s)/h≤F s+ε):
    ∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),deriv f s≤F s:=by
  filter_upwards [hf.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_Ioo] with s hd hs
  apply le_of_forall_pos_le_add
  intro ε hε
  have ht: Tendsto (fun h:ℝ=>(f (s+h)-f s)/h) (𝓝[>] 0) (𝓝 (deriv f s)):=by
    simpa only [smul_eq_mul,div_eq_mul_inv,mul_comm] using
      (hd (Icc_subset_uIcc (Ioo_subset_Icc_self hs))).hasDerivAt.tendsto_slope_zero_right
  exact le_of_tendsto ht (hD s ⟨hs.1.le,hs.2⟩ ε hε)

private theorem integrate_maxima {f₁ f₂ g₁ g₂:ℝ→Plane} {K C E M S:ℝ}
    (hK:1≤K) (hC:1≤C) (hE:0≤E) (hM:0≤M) (hS:0≤S) (hMS:M*S≤1)
    (hf₁:AbsolutelyContinuousOnInterval f₁ 0 S) (hf₂:AbsolutelyContinuousOnInterval f₂ 0 S)
    (hg₁:AbsolutelyContinuousOnInterval g₁ 0 S) (hg₂:AbsolutelyContinuousOnInterval g₂ 0 S)
    (hD: let Ev:=fun s=>max ‖f₁ s‖ ‖f₂ s‖
      let Em:=fun s=>max ‖g₁ s‖ ‖g₂ s‖
      ∀s∈Ico (0:ℝ) S,∀ε>0,
      (∀ᶠh:ℝ in 𝓝[>] 0,(Ev (s+h)-Ev s)/h≤
        C*(((K+s)^3)⁻¹*Ev s+((K+s)^4)⁻¹*Em s+E*((K+s)^4)⁻¹+M*(1+Ev s))+ε) ∧
      (∀ᶠh:ℝ in 𝓝[>] 0,(Em (s+h)-Em s)/h≤
        C*(Ev s+E+M*(K+s))+C*(((K+s)^3)⁻¹+M)*Em s+ε)):
    let Ev:=fun s=>max ‖f₁ s‖ ‖f₂ s‖
    let Em:=fun s=>max ‖g₁ s‖ ‖g₂ s‖
    let ζ:=max (Ev 0) (Em 0)
    AbsolutelyContinuousOnInterval Ev 0 S ∧ AbsolutelyContinuousOnInterval Em 0 S ∧
    ∀s∈Icc (0:ℝ) S,
      Ev s≤growthConstant K C*(ζ+E+M*s) ∧
      Em s≤growthConstant K C*((ζ+E)*(1+s)+M*(s+s^2)):=by
  dsimp only at hD ⊢
  let Ev:=fun s=>max ‖f₁ s‖ ‖f₂ s‖
  let Em:=fun s=>max ‖g₁ s‖ ‖g₂ s‖
  let ζ:=max (Ev 0) (Em 0)
  have hEv:=maximum_ac (LogDistanceAC.absolutelyContinuous_norm hf₁) (LogDistanceAC.absolutelyContinuous_norm hf₂)
  have hEm:=maximum_ac (LogDistanceAC.absolutelyContinuous_norm hg₁) (LogDistanceAC.absolutelyContinuous_norm hg₂)
  have hζ:0≤ζ:=(norm_nonneg (f₁ 0)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hEvpos (s:ℝ):0≤Ev s:=(norm_nonneg _).trans (le_max_left _ _)
  have hEmpos (s:ℝ):0≤Em s:=(norm_nonneg _).trans (le_max_left _ _)
  have hDX:=ae_deriv_le_of_dini hEv (fun s hs ε hε=>(hD s hs ε hε).1)
  have hDY:=ae_deriv_le_of_dini hEm (fun s hs ε hε=>(hD s hs ε hε).2)
  have hDX':∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),deriv Ev s≤
      C*(((K+s)^3)⁻¹*Ev s+((K+s)^4)⁻¹*Em s+(ζ+E)*((K+s)^4)⁻¹+M*(1+Ev s)):=by
    filter_upwards [hDX] with s hs
    have hAdd:0≤C*(ζ*((K+s)^4)⁻¹):=mul_nonneg (zero_le_one.trans hC)
      (mul_nonneg hζ (by positivity))
    change deriv Ev s≤_ at hs
    nlinarith only [hs,hAdd]
  have hDY':∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),deriv Em s≤
      C*(Ev s+(ζ+E)+M*(K+s))+C*(((K+s)^3)⁻¹+M)*Em s:=by
    filter_upwards [hDY] with s hs
    have hAdd:0≤C*ζ:=mul_nonneg (zero_le_one.trans hC) hζ
    change deriv Em s≤_ at hs
    nlinarith only [hs,hAdd]
  have hBound:=OutgoingCoupledGrowth.bound hK hC (add_nonneg hζ hE) hM hS hMS hEv hEm
    (fun s _=>hEvpos s) ((le_max_left _ _).trans (le_add_of_nonneg_right hE))
    ⟨hEmpos 0,(le_max_right _ _).trans (le_add_of_nonneg_right hE)⟩ hDX' hDY'
  exact ⟨hEv,hEm,hBound.2⟩

theorem exists_constants (K ap c V:ℝ) (hK:16≤K) (hap:0<ap) (hapmax:ap≤1/2)
    (hcGap:0<c) (hV:0≤V):
    ∃C_D:ℝ,1≤C_D ∧ ∃C_G:ℝ,1≤C_G ∧
    ∀{T d Γ τ S tin:ℝ} (_hT:0<T) (_hd:0<d) (_hΓ:0<Γ)
    (_hτ:τ=d^2/Γ) (_hS:0≤S) (_htin:0≤tin) (_hEnd:tin+τ*S≤T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (_hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (_hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1:MemLp Ω₀ 1 volume) (_hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (_htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1:∀i,MemLp (μ₀ i) 1 volume) (_hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (_hc:∀i,HasCompactSupport (μ₀ i))
    (_hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (_hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ i x)
    (_hmass:∀i,(∫x:Plane,μ₀ i x)=1)
    {a:ℝ} (_ha:a<0) (u:ℝ→VortexState)
    (_hu:∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)
    (_hA₀:Intrinsic.A (u 0).1 (u 0).2=1) (_hV₀:ActualSaddle.V (u 0).1 (u 0).2=0)
    (_hU₀:0<ActualSaddle.U (u 0).1 (u 0).2) (_hC₀:0<Intrinsic.C (u 0).1 (u 0).2)
    (_hR₀:Intrinsic.R (u 0).1 (u 0).2=8*K^2)
    (_hDir:OutgoingAsymptotics.outDirection u=1) (qrot:Circle)
    (r D A H:ℝ→ℝ)
    (_hSizes:∀s∈Ioo (0:ℝ) S,0<r s ∧ r s≤ap/8 ∧ 4≤D s ∧ D s≤(K+s)/2)
    (_hPair:∀s∈Ioo (0:ℝ) S,
      let ν:=SourceNormalizationExteriorC1.components tin τ d μ
      let y:=fun v i=>TransportMoment.centroid (ν i) v
      (ap≤‖GeneralPairs.d₁ (y s)‖ ∧ ‖GeneralPairs.d₁ (y s)‖≤2) ∧
      (ap≤‖GeneralPairs.d₂ (y s)‖ ∧ ‖GeneralPairs.d₂ (y s)‖≤2) ∧ D s≤‖GeneralPairs.q (y s)‖)
    (_hCarrier:∀s∈Ioo (0:ℝ) S,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (TransportMoment.centroid (μ i) (time tin τ s)) (d*r s)→μ i (time tin τ s) x=0)
    (W:ℝ→Set Plane) (_hW:∀s∈Ioo (0:ℝ) S,Convex ℝ (W s))
    (_hObs:∀s∈Ioo (0:ℝ) S,∀i:Fin 4,
      Metric.closedBall (TransportMoment.centroid (μ i) (time tin τ s)) (2*(d*r s))⊆W s)
    (_hRefMem:∀s∈Ioo (0:ℝ) S,
      CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin (time tin τ s)∈W s)
    (_hSmooth:∀s∈Ioo (0:ℝ) S,∀x∈W s,ContDiffAt ℝ 2
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s)) x)
    (_hA:∀s∈Ioo (0:ℝ) S,∀x∈W s,‖fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s)) x‖≤A s)
    (_hH:∀s∈Ioo (0:ℝ) S,∀x∈W s,‖fderiv ℝ (fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s))) x‖≤H s),
    ∀(E M:ℝ),0≤E→E≤1→0≤M→
    let ν:=SourceNormalizationExteriorC1.components tin τ d μ
    let y:=fun s i=>TransportMoment.centroid (ν i) s
    let c_:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin
    let z:=SourceArcCenteredReference.reference qrot u
    let δd₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
    let δd₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
    let δm₁:=fun s=>GeneralPairs.m₁ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₁ (z s)
    let δm₂:=fun s=>GeneralPairs.m₂ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₂ (z s)
    let Ev:=fun s=>max ‖δd₁ s‖ ‖δd₂ s‖
    let Em:=fun s=>max ‖δm₁ s‖ ‖δm₂ s‖
    (∀s∈Ioo (0:ℝ) S,c*(K+s)≤D s ∧
      (∑i,CorrectedEnergyStatic.variance (ν i s))≤V*E ∧ τ*A s≤M ∧ τ*d*H s≤M)→

    let Fv:=fun s=>C_D*(((K+s)^3)⁻¹*Ev s+((K+s)^4)⁻¹*Em s+
      E*((K+s)^4)⁻¹+M*(1+Ev s))
    let Fm:=fun s=>C_D*(Ev s+E+M*(K+s))+C_D*(((K+s)^3)⁻¹+M)*Em s
    ((∀s∈Icc (0:ℝ) S,∀i,
      Integrable (fun x:Plane=>μ i (time tin τ s) x • x) volume ∧
      Integrable (fun x:Plane=>ν i s x • x) volume ∧
      y s i=d⁻¹ • TransportMoment.centroid (μ i) (time tin τ s)) ∧
    (∀f∈({δd₁,δd₂,δm₁,δm₂}:Set (ℝ→Plane)),
      AbsolutelyContinuousOnInterval f 0 S ∧
      ∀s∈Ioo (0:ℝ) S,HasDerivAt f (deriv f s) s) ∧
    ContinuousOn Ev (Icc 0 S) ∧ ContinuousOn Em (Icc 0 S) ∧
    (∀a∈Icc (0:ℝ) S,∀b∈Icc a S,
      Ev b≤Ev a+∫s in a..b,Fv s) ∧
    (∀a∈Icc (0:ℝ) S,∀b∈Icc a S,
      Em b≤Em a+∫s in a..b,Fm s) ∧
    ∀s∈Ico (0:ℝ) S,∀ε>0,
      (∀ᶠh:ℝ in 𝓝[>] 0,(Ev (s+h)-Ev s)/h≤Fv s+ε) ∧
      (∀ᶠh:ℝ in 𝓝[>] 0,(Em (s+h)-Em s)/h≤Fm s+ε)) ∧
    (M*S≤1→
    AbsolutelyContinuousOnInterval Ev 0 S ∧ AbsolutelyContinuousOnInterval Em 0 S ∧
    ∀s∈Icc (0:ℝ) S,
      Ev s≤C_G*(max (Ev 0) (Em 0)+E+M*s) ∧
      Em s≤C_G*((max (Ev 0) (Em 0)+E)*(1+s)+M*(s+s^2))) :=by
  obtain ⟨C_D,hC,hDini⟩:=CanonicalOutgoingPairMaximumDiniC1.exists_constant K ap c V hK hap hapmax hcGap hV
  have hK1:1≤K:=(by norm_num:(1:ℝ)≤16).trans hK
  refine ⟨C_D,hC,growthConstant K C_D,growthConstant_ge hK1 hC,?_⟩
  intro T d Γ τ S tin hT hd hΓ hτ hS htin hEnd Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀
    htr h1 hTop hc hμ hpos hmass a ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot
    r D A H hSizes hPair hCarrier W hW hObs hRefMem hSmooth hA hH E M hE hEmax hM
  dsimp only
  let ν:=SourceNormalizationExteriorC1.components tin τ d μ
  let y:=fun s i=>TransportMoment.centroid (ν i) s
  let c_:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin
  let z:=SourceArcCenteredReference.reference qrot u
  let δd₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
  let δd₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
  let δm₁:=fun s=>GeneralPairs.m₁ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₁ (z s)
  let δm₂:=fun s=>GeneralPairs.m₂ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₂ (z s)
  intro hBudgets
  have hResult:=hDini hT hd hΓ hτ hS htin hEnd hflow hΩtr hΩ1 hΩTop μ μ₀
    htr h1 hTop hc hμ hpos hmass ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot
    r D A H hSizes hPair hCarrier W hW hObs hRefMem hSmooth hA hH E M hE hEmax hM hBudgets
  have hV₁:=hResult.2.1 δd₁ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inl rfl)
  have hV₂:=hResult.2.1 δd₂ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inl rfl))
  have hM₁:=hResult.2.1 δm₁ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inr (Or.inl rfl)))
  have hM₂:=hResult.2.1 δm₂ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨hResult,?_⟩
  intro hMS
  exact integrate_maxima hK1 hC hE hM hS hMS hV₁.1 hV₂.1 hM₁.1 hM₂.1
    hResult.2.2.2.2.2.2

end EulerLean.Patch.SourceOutgoingPairComparison

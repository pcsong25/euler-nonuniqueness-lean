import EulerLean.Patch.CanonicalOutgoingPairNormInequalitiesC1
import EulerLean.Vortex.SourceOutgoingPairScalarBounds
import EulerLean.Foundation.UpperRightSlopeFromIntegral

/-!
# Literal outgoing pair maximum upper-right Dini bounds

Source printed41–42, Lemma5.3 (5.6). Original canonical transport and
fixed rotated isolated orbit give actual complex jets and closed AC.
All-subinterval norm increments yield the LITERAL two maxima at ties
and at time0. The eventual positive-increment ε statement is the upper
right Dini bound; no derivative of a maximum or norm at zero is assumed.
The right endpoint has no asserted right jet. Quantitative stopped
variance/remote/separation and inherited pair-neighborhood guards are
explicit; their production and the growth/nonexit application are separate.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalOutgoingPairMaximumDiniC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField
open SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem norm_increment {f:ℝ→Plane} {B:ℝ→ℝ} {S:ℝ}
    (hS:0≤S) (hf:AbsolutelyContinuousOnInterval f 0 S)
    (hB:ContinuousOn B (Icc 0 S))
    (hD:∀s∈Ioo (0:ℝ) S,HasDerivAt f (deriv f s) s ∧ ‖deriv f s‖≤B s):
    ∀a∈Icc (0:ℝ) S,∀b∈Icc a S,‖f b‖≤‖f a‖+∫s in a..b,B s:=by
  have hn:=LogDistanceAC.absolutelyContinuous_norm hf
  have hAE:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      deriv (fun v=>‖f v‖) s≤B s:=by
    filter_upwards [hn.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with s hdn hs
    exact (LogDistanceAC.norm_derivative_le (hD s hs).1
      (hdn (Icc_subset_uIcc (Ioo_subset_Icc_self hs))).hasDerivAt).trans (hD s hs).2
  have hAE':∀ᵐs∂((volume:Measure ℝ).restrict (Icc 0 S)),
      deriv (fun v=>‖f v‖) s≤B s:=by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hAE
  intro a ha b hb
  have hsub:uIcc a b⊆uIcc (0:ℝ) S:=by
    simpa only [uIcc_of_le hb.1,uIcc_of_le hS] using Icc_subset_Icc ha.1 hb.2
  have hBI:IntervalIntegrable B volume a b:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb.1]
    exact hB.mono (Icc_subset_Icc ha.1 hb.2)
  have hcmp:=intervalIntegral.integral_mono_ae_restrict hb.1
    (hn.mono hsub).intervalIntegrable_deriv hBI
    (hAE'.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc ha.1 hb.2) le_rfl)))
  rw [(hn.mono hsub).integral_deriv_eq_sub] at hcmp
  linarith only [hcmp]

private theorem max_norm_increment {f g:ℝ→Plane} {B:ℝ→ℝ} {S:ℝ}
    (hS:0≤S) (hf:AbsolutelyContinuousOnInterval f 0 S)
    (hg:AbsolutelyContinuousOnInterval g 0 S) (hB:ContinuousOn B (Icc 0 S))
    (hD:∀s∈Ioo (0:ℝ) S,
      (HasDerivAt f (deriv f s) s ∧ ‖deriv f s‖≤B s) ∧
      (HasDerivAt g (deriv g s) s ∧ ‖deriv g s‖≤B s)):
    ∀a∈Icc (0:ℝ) S,∀b∈Icc a S,
      max ‖f b‖ ‖g b‖≤max ‖f a‖ ‖g a‖+∫s in a..b,B s:=by
  intro a ha b hb
  exact max_le
    ((norm_increment hS hf hB (fun s hs=>(hD s hs).1) a ha b hb).trans
      (add_le_add (le_max_left ‖f a‖ ‖g a‖) (le_refl _)))
    ((norm_increment hS hg hB (fun s hs=>(hD s hs).2) a ha b hb).trans
      (add_le_add (le_max_right ‖f a‖ ‖g a‖) (le_refl _)))

theorem exists_constant (K ap c V:ℝ) (hK:16≤K) (hap:0<ap) (hapmax:ap≤1/2)
    (hcGap:0<c) (hV:0≤V):
    ∃Cstar:ℝ,1≤Cstar ∧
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

    let Fv:=fun s=>Cstar*(((K+s)^3)⁻¹*Ev s+((K+s)^4)⁻¹*Em s+
      E*((K+s)^4)⁻¹+M*(1+Ev s))
    let Fm:=fun s=>Cstar*(Ev s+E+M*(K+s))+Cstar*(((K+s)^3)⁻¹+M)*Em s
    (∀s∈Icc (0:ℝ) S,∀i,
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
      (∀ᶠh:ℝ in 𝓝[>] 0,(Em (s+h)-Em s)/h≤Fm s+ε):=by
  obtain ⟨C,hC,_,hCoarse⟩:=SourceOutgoingPairScalarBounds.exists_constant ap c V hap hcGap hV
  have hCN:0≤C:=zero_le_one.trans hC
  refine ⟨2*C,by linarith only [hC],?_⟩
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
  let Ev:=fun s=>max ‖δd₁ s‖ ‖δd₂ s‖
  let Em:=fun s=>max ‖δm₁ s‖ ‖δm₂ s‖
  let Xv:=fun s=>‖δd₁ s‖+‖δd₂ s‖
  let Xm:=fun s=>‖δm₁ s‖+‖δm₂ s‖
  let Vsum:=fun s=>∑i,CorrectedEnergyStatic.variance (ν i s)
  let BV:=fun s=>(192/(D s)^3)*Xv s+(768/(D s)^4)*Xm s+
    (67584/(D s)^4)*Vsum s+2*(τ*A s)+(τ*d*H s)*Vsum s
  let BM:=fun s=>(1/ap^2+20/(D s)^2)*Xv s+(64/(D s)^3)*Xm s+
    (1024/ap^3+τ*d*H s/2)*Vsum s+(τ*A s)*(4*(K+s)+Xm s)
  let Fv:=fun s=>(2*C)*(((K+s)^3)⁻¹*Ev s+((K+s)^4)⁻¹*Em s+
    E*((K+s)^4)⁻¹+M*(1+Ev s))
  let Fm:=fun s=>(2*C)*(Ev s+E+M*(K+s))+(2*C)*(((K+s)^3)⁻¹+M)*Em s
  intro hBudgets
  have hReg:=CanonicalOutgoingPairErrorRegularityC1.source_data hT hd hΓ hτ hS htin hEnd
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hc hμ ha u (fun s hs=>(hu s hs).2)
    (fun s hs=>(hu s hs).1) qrot
  have hV₁:=hReg.2.1 δd₁ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inl rfl)
  have hV₂:=hReg.2.1 δd₂ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inl rfl))
  have hM₁:=hReg.2.1 δm₁ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inr (Or.inl rfl)))
  have hM₂:=hReg.2.1 δm₂ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inr (Or.inr rfl)))
  have hEv:ContinuousOn Ev (Icc 0 S):=fun s hs=>((hV₁.1.continuousOn.norm.mono Icc_subset_uIcc) s hs).max ((hV₂.1.continuousOn.norm.mono Icc_subset_uIcc) s hs)
  have hEm:ContinuousOn Em (Icc 0 S):=fun s hs=>((hM₁.1.continuousOn.norm.mono Icc_subset_uIcc) s hs).max ((hM₂.1.continuousOn.norm.mono Icc_subset_uIcc) s hs)
  have hK1:1≤K:=(by norm_num:(1:ℝ)≤16).trans hK
  have hKs (s:ℝ) (hs:s∈Icc (0:ℝ) S):K+s≠0:=ne_of_gt (by linarith only [hK1,hs.1])
  have hI3:ContinuousOn (fun s:ℝ=>((K+s)^3)⁻¹) (Icc 0 S):=
    ((continuousOn_const.add continuousOn_id).pow 3).inv₀ (fun s hs=>pow_ne_zero _ (hKs s hs))
  have hI4:ContinuousOn (fun s:ℝ=>((K+s)^4)⁻¹) (Icc 0 S):=
    ((continuousOn_const.add continuousOn_id).pow 4).inv₀ (fun s hs=>pow_ne_zero _ (hKs s hs))
  have hFv:ContinuousOn Fv (Icc 0 S):=by dsimp only [Fv]; fun_prop
  have hFm:ContinuousOn Fm (Icc 0 S):=by dsimp only [Fm]; fun_prop
  have htau:0<τ:=by rw [hτ];exact div_pos (sq_pos_of_pos hd) hΓ
  have hRates (s:ℝ) (hs:s∈Ioo (0:ℝ) S):
      ‖deriv δd₁ s‖≤Fv s ∧ ‖deriv δd₂ s‖≤Fv s ∧
      ‖deriv δm₁ s‖≤Fm s ∧ ‖deriv δm₂ s‖≤Fm s:=by
    have hp:=CanonicalOutgoingPairComparisonC1.at_time hT hd hΓ hτ hS htin hEnd
      hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hc hμ hpos hmass hK ha u hu
      hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot hs (hSizes s hs).1 hap hapmax
      (hSizes s hs).2.1 (hSizes s hs).2.2.1 (hSizes s hs).2.2.2 (hPair s hs)
      (hCarrier s hs) (hW s hs) (hObs s hs) (hRefMem s hs) (hSmooth s hs) (hA s hs) (hH s hs)
    have hv:0≤Vsum s:=Finset.sum_nonneg (fun i _=>(hp.1 i).2.2.2.2.2)
    let F:=ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ
      (fun t=>canonicalVelocity (Ω t)) (time tin τ s)
    have hAN:0≤A s:=(norm_nonneg (fderiv ℝ F (c_ (time tin τ s)))).trans (hA s hs _ (hRefMem s hs))
    have hHN:0≤H s:=(norm_nonneg (fderiv ℝ (fderiv ℝ F) (c_ (time tin τ s)))).trans (hH s hs _ (hRefMem s hs))
    have hh:=hCoarse hK1 hs.1.le (hBudgets s hs).1 hE hEmax hM
      (show 0≤Xv s from add_nonneg (norm_nonneg _) (norm_nonneg _))
      (show 0≤Xm s from add_nonneg (norm_nonneg _) (norm_nonneg _))
      hv (mul_nonneg htau.le hAN) (mul_nonneg (mul_nonneg htau.le hd.le) hHN)
      (hBudgets s hs).2.1 (hBudgets s hs).2.2.1 (hBudgets s hs).2.2.2
    have hx:Xv s≤2*Ev s:=by dsimp only [Xv,Ev]; linarith only [le_max_left ‖δd₁ s‖ ‖δd₂ s‖,le_max_right ‖δd₁ s‖ ‖δd₂ s‖]
    have hy:Xm s≤2*Em s:=by dsimp only [Xm,Em]; linarith only [le_max_left ‖δm₁ s‖ ‖δm₂ s‖,le_max_right ‖δm₁ s‖ ‖δm₂ s‖]
    have hi3:0≤((K+s)^3)⁻¹:=inv_nonneg.mpr (pow_nonneg (by linarith only [hK1,hs.1]:0≤K+s) _)
    have hi4:0≤((K+s)^4)⁻¹:=inv_nonneg.mpr (pow_nonneg (by linarith only [hK1,hs.1]:0≤K+s) _)
    have hVX:2*BV s≤Fv s:=by
      refine hh.1.trans ?_
      dsimp only [Fv]
      have hx3:=mul_le_mul_of_nonneg_left hx hi3
      have hy4:=mul_le_mul_of_nonneg_left hy hi4
      have hmx:=mul_le_mul_of_nonneg_left hx hM
      have he:=mul_nonneg hE hi4
      nlinarith only [mul_le_mul_of_nonneg_left hx3 hCN,mul_le_mul_of_nonneg_left hy4 hCN,
        mul_le_mul_of_nonneg_left hmx hCN,mul_nonneg hCN he,mul_nonneg hCN hM]
    have hMY:2*BM s≤Fm s:=by
      refine hh.2.trans ?_
      dsimp only [Fm]
      have hcoef:0≤((K+s)^3)⁻¹+M:=add_nonneg hi3 hM
      have hxm:=mul_le_mul_of_nonneg_left hx hCN
      have hym:=mul_le_mul_of_nonneg_left hy (mul_nonneg hCN hcoef)
      have he:=mul_nonneg hCN hE
      have hm:=mul_nonneg hCN (mul_nonneg hM (by linarith only [hK1,hs.1]:0≤K+s))
      nlinarith only [hxm,hym,he,hm]
    have hb:=hp.2.2.2.2.2
    have hBV:0≤BV s:=(norm_nonneg _).trans hb.1
    have hBM:0≤BM s:=(norm_nonneg _).trans hb.2.2.1
    exact ⟨hb.1.trans ((by linarith only [hBV]:BV s≤2*BV s).trans hVX),
      hb.2.1.trans ((by linarith only [hBV]:BV s≤2*BV s).trans hVX),
      hb.2.2.1.trans ((by linarith only [hBM]:BM s≤2*BM s).trans hMY),
      hb.2.2.2.trans ((by linarith only [hBM]:BM s≤2*BM s).trans hMY)⟩
  have hIV:=max_norm_increment hS hV₁.1 hV₂.1 hFv
    (fun s hs=>⟨⟨hV₁.2 s hs,(hRates s hs).1⟩,⟨hV₂.2 s hs,(hRates s hs).2.1⟩⟩)
  have hIM:=max_norm_increment hS hM₁.1 hM₂.1 hFm
    (fun s hs=>⟨⟨hM₁.2 s hs,(hRates s hs).2.2.1⟩,⟨hM₂.2 s hs,(hRates s hs).2.2.2⟩⟩)
  exact ⟨hReg.1,hReg.2.1,hEv,hEm,hIV,hIM,fun s hs ε hε=>
    ⟨UpperRightSlopeFromIntegral.eventually_le hFv hIV hs hε,
      UpperRightSlopeFromIntegral.eventually_le hFm hIM hs hε⟩⟩

end EulerLean.Patch.CanonicalOutgoingPairMaximumDiniC1

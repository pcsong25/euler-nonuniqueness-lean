import EulerLean.Patch.CanonicalOutgoingPairMaximumDiniC1
import EulerLean.Patch.HierarchyOutgoingRemoteRegionC1
import EulerLean.Patch.MatchedTriggeredOutgoingImpulse
import EulerLean.Foundation.OutgoingCoupledGrowth

/-!
Private integrated literal-maximum outgoing growth, source printed41--42 (5.7).
The actual initial maximum and normalized variance budget are distinct.
Only the latter is small; no upper bound on the initial maximum is assumed.
The final theorem consumes an existing actual stopped OutgoingStageData and
original full-slab macrocarriers. It uses only stage concentration and pair
geometry, discarding the older growth fields. Original tin, canonical exterior
anchor and fixed qrot/u remain unchanged. It constructs no stopping time and
makes no nonexit, later-stage coverage or Main assertion.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OutgoingPairLiteralMaximumGrowth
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

/-- Source(5.7) for the actual stopped canonical stage. The literal maximum
at time zero is retained separately from the true eta-squared variance.
Remote convex neighborhoods, all caps, and r,D are derived internally. -/
theorem exists_constant (K ap Cpair:ℝ) (hK:16≤K) (hap:0<ap)
    (hapmax:ap≤1/2) (hCpair:0≤Cpair):
    ∃Cstar:ℝ,1≤Cstar ∧
    ∀{T q L δ tin S rn Rpair Cg Eold:ℝ} (_hT:0<T) (_hT1:T≤1)
    (_hq:3≤q) (_hL:Real.log 8≤L) (_hScale:Real.log 2≤3*Scales.alpha q*L)
    (_hδ:0<δ) (_hδmax:δ≤1/64) (_hSmall:136*Scales.h L^Scales.beta q<δ)
    {n N:ℕ} (_hnN:n≤N) (_hS:0≤S) (_htin:0≤tin)
    (_hEnd:tin+Scales.tau q L n*S≤T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (_hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (_hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1:MemLp Ω₀ 1 volume) (_hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (_htr:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N strength μ₀)
    (_h1:∀k≤N,∀j,MemLp (μ₀ k j) 1 volume)
    (_hTop:∀k≤N,∀j,MemLp (μ₀ k j) ⊤ volume)
    (_hpos:∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),0≤μ₀ k j x)
    (_hmass:∀k≤N,∀j,(∫x:Plane,μ₀ k j x)=1)
    (_hc:∀j,HasCompactSupport (μ₀ n j))
    (_hμ:∀j,AEStronglyMeasurable (Function.uncurry (μ n j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (_hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ k j t x=0)
    {a:ℝ} (_ha:a<0) (u:ℝ→VortexState)
    (_hu:∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)
    (_hA₀:Intrinsic.A (u 0).1 (u 0).2=1) (_hV₀:ActualSaddle.V (u 0).1 (u 0).2=0)
    (_hU₀:0<ActualSaddle.U (u 0).1 (u 0).2) (_hC₀:0<Intrinsic.C (u 0).1 (u 0).2)
    (_hR₀:Intrinsic.R (u 0).1 (u 0).2=8*K^2)
    (_hDir:OutgoingAsymptotics.outDirection u=1) (qrot:Circle)
    (_hrn:0<rn) (_hRpair:0<Rpair) (_hRr:Rpair<3*rn/4) (_hRap:Rpair≤ap/64)
    (_hMargin:3*(Scales.d q L n*rn)≤δ*Scales.R L n)
    (_hStage:MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T tin S rn ap Rpair
      Cpair Cg K Eold N n Ω μ u qrot),
    let τ:=Scales.tau q L n
    let d:=Scales.d q L n
    let Md:=HierarchyRemoteClockCapsC1.clockCap q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let y:=fun s i=>TransportMoment.centroid (ν i) s
    let c_:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin
    let z:=SourceArcCenteredReference.reference qrot u
    let δd₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
    let δd₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
    let δm₁:=fun s=>GeneralPairs.m₁ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₁ (z s)
    let δm₂:=fun s=>GeneralPairs.m₂ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₂ (z s)
    let Ev:=fun s=>max ‖δd₁ s‖ ‖δd₂ s‖
    let Em:=fun s=>max ‖δm₁ s‖ ‖δm₂ s‖
    let ζ:=max (max ‖δd₁ 0‖ ‖δd₂ 0‖) (max ‖δm₁ 0‖ ‖δm₂ 0‖)
    0<Md ∧ Md*S≤1 ∧
    (∀s∈Icc (0:ℝ) S,∀i,
      Integrable (fun x:Plane=>μ n i (time tin τ s) x • x) volume ∧
      Integrable (fun x:Plane=>ν i s x • x) volume ∧
      y s i=d⁻¹ • TransportMoment.centroid (μ n i) (time tin τ s)) ∧
    (∀f∈({δd₁,δd₂,δm₁,δm₂}:Set (ℝ→Plane)),
      AbsolutelyContinuousOnInterval f 0 S ∧
      ∀s∈Ioo (0:ℝ) S,HasDerivAt f (deriv f s) s) ∧
    AbsolutelyContinuousOnInterval Ev 0 S ∧ AbsolutelyContinuousOnInterval Em 0 S ∧
    ∀s∈Icc (0:ℝ) S,
      Ev s≤Cstar*(ζ+(Scales.eta q L n)^2+Md*s) ∧
      Em s≤Cstar*((ζ+(Scales.eta q L n)^2)*(1+s)+Md*(s+s^2)):=by
  obtain ⟨C,hC,hDini⟩:=CanonicalOutgoingPairMaximumDiniC1.exists_constant
    K ap (1/4) (2*Cpair) hK hap hapmax (by norm_num) (by positivity)
  have hK1:1≤K:=(by norm_num:(1:ℝ)≤16).trans hK
  refine ⟨growthConstant K C,growthConstant_ge hK1 hC,?_⟩
  intro T q L δ tin S rn Rpair Cg Eold hT hT1 hq hL hScale hδ hδmax hSmall n N hnN hS htin hEnd
    Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ hcarrier
    a ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot hrn hRpair hRr hRap hMargin hStage
  dsimp only at hStage ⊢
  let τ:=Scales.tau q L n
  let d:=Scales.d q L n
  let η:=Scales.eta q L n
  let Md:=HierarchyRemoteClockCapsC1.clockCap q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let y:=fun s i=>TransportMoment.centroid (ν i) s
  let c_:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin
  let z:=SourceArcCenteredReference.reference qrot u
  let δd₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
  let δd₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
  let δm₁:=fun s=>GeneralPairs.m₁ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₁ (z s)
  let δm₂:=fun s=>GeneralPairs.m₂ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₂ (z s)
  have hd:0<d:=Scales.d_pos q L n
  rcases hStage with ⟨_,_,_,_,_,_,hBounds,_,_,_,_,_,_,_,_,hGeometry,_⟩
  have hCore:∀s∈Icc (0:ℝ) S,2*(d*Rpair)≤δ*Scales.R L n:=by
    intro s _
    have hRadius:2*Rpair≤3*rn:=by linarith only [hRr,hrn]
    exact (show 2*(d*Rpair)≤3*(d*rn) by nlinarith only [mul_le_mul_of_nonneg_left hRadius hd.le]).trans hMargin
  let W:=fun s=>Metric.closedBall
    (TransportedCanonicalReference.reference T Ω (tin+τ*s)+(Scales.R L n:Plane)) (2*δ*Scales.R L n)
  have hRemote:=HierarchyOutgoingRemoteRegionC1.source_data hT hT1 hq hL hScale hδ hδmax hSmall hnN
    hS htin hEnd hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ hcarrier
    (fun _=>Rpair) hCore
  have hGeom (s:ℝ) (hs:s∈Ioo (0:ℝ) S):=hRemote.2.2.2.2 s (Ioo_subset_Icc_self hs)
  have hSizes (s:ℝ) (hs:s∈Ioo (0:ℝ) S):
      0<Rpair ∧ Rpair≤ap/8 ∧ 4≤(K+s)/4 ∧ (K+s)/4≤(K+s)/2:=by
    refine ⟨hRpair,by linarith only [hRap,hap],?_,?_⟩ <;>linarith only [hK,hs.1]
  have hPair (s:ℝ) (hs:s∈Ioo (0:ℝ) S):
      (ap≤‖GeneralPairs.d₁ (y s)‖ ∧ ‖GeneralPairs.d₁ (y s)‖≤2) ∧
      (ap≤‖GeneralPairs.d₂ (y s)‖ ∧ ‖GeneralPairs.d₂ (y s)‖≤2) ∧ (K+s)/4≤‖GeneralPairs.q (y s)‖:=by
    have hh:=hGeometry s (Ioo_subset_Icc_self hs)
    exact ⟨⟨hh.2.1.1.le,hh.2.1.2.le⟩,⟨hh.2.2.1.1.le,hh.2.2.1.2.le⟩,hh.2.2.2.2.2.le⟩
  have hOpen (s:ℝ) (hs:s∈Ioo (0:ℝ) S) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centroid (μ n i) (time tin τ s)) (d*Rpair)→
        μ n i (time tin τ s) x=0:=by
    filter_upwards [((hBounds s (Ioo_subset_Icc_self hs)).2 i).2.2.2.2.2.2] with x hx
    exact fun hn=>hx (fun hin=>hn (Metric.closedBall_subset_ball
      (mul_lt_mul_of_pos_left (half_lt_self hRpair) hd) hin))
  have hη:0≤η:=(Scales.eta_pos q L n).le
  have hη1:η≤1:=(Scales.SourceEtaSmall.eta_le_etaStar hq (Scales.L_pos_of_log_eight_le hL).le n).trans
    (Scales.etaStar_le_one hq (Scales.L_pos_of_log_eight_le hL).le)
  have hηSq:η^2≤1:=by nlinarith only [hη,hη1]
  have hResult:=hDini hT hd (Scales.Gamma_pos q L n) rfl hS htin hEnd
    hflow hΩtr hΩ1 hΩTop (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hTop n hnN) hc hμ
    (hpos n hnN) (hmass n hnN) ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot
    (fun _=>Rpair) (fun s=>(K+s)/4)
    (fun _=>HierarchyRemoteClockCapsC1.gradientCap q L)
    (fun _=>HierarchyRemoteClockCapsC1.hessianCap q L n) hSizes hPair hOpen W
    (fun s hs=>(hGeom s hs).2.1) (fun s hs=>(hGeom s hs).2.2.1)
    (fun s hs=>(hGeom s hs).2.2.2.1)
    (fun s hs x hx=>((hGeom s hs).2.2.2.2 x hx).1)
    (fun s hs x hx=>((hGeom s hs).2.2.2.2 x hx).2.2.2.1)
    (fun s hs x hx=>((hGeom s hs).2.2.2.2 x hx).2.2.2.2.1)
    (η^2) Md (sq_nonneg η) hηSq hRemote.1.le
    (fun s hs=>⟨by ring_nf;exact le_rfl,(hBounds s (Ioo_subset_Icc_self hs)).1,hRemote.2.2.1,hRemote.2.2.2.1⟩)
  have hV₁:=hResult.2.1 δd₁ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inl rfl)
  have hV₂:=hResult.2.1 δd₂ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inl rfl))
  have hM₁:=hResult.2.1 δm₁ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inr (Or.inl rfl)))
  have hM₂:=hResult.2.1 δm₂ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inr (Or.inr rfl)))
  have hGrowth:=integrate_maxima hK1 hC (sq_nonneg η) hRemote.1.le hS hRemote.2.1
    hV₁.1 hV₂.1 hM₁.1 hM₂.1 hResult.2.2.2.2.2.2
  exact ⟨hRemote.1,hRemote.2.1,hResult.1,hResult.2.1,hGrowth⟩

end EulerLean.Patch.OutgoingPairLiteralMaximumGrowth

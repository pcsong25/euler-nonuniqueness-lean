import EulerLean.Patch.UniformOutgoingPairGeometryFromConcentrationC1
import EulerLean.Patch.CanonicalQuietStopMonitorsC1
import EulerLean.Patch.TransportedCanonicalReferenceRestrictionC1
import EulerLean.Euler.IntervalFlowRestriction
import EulerLean.Foundation.ContinuousSupportStop
import EulerLean.Vortex.SourceOutgoingStopGeometry

/-!
# Actual removal of the six selected outgoing stops

Source PDF41--42,80--81. Genuine original-flow radius and centroid
monitors construct an actual first contact. On that prefix the SAME
constant factory gives strict support and pair/q improvements, which
contradict contact. All original-slab macro/point/active-patch/other-index
and inherited-entry guards remain honest. No improvement callback,
assigned monitor, renewed initial disk, phase or physical age is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.UniformOutgoingPairUnstoppedGeometryHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem uniform_budget {rn ap : ℝ} (hrn : 0<rn) (hap : 0<ap)
    (hapmax : ap≤1/2) (hrnmax : rn≤ap/64) :
    ∃ δPair>0, δPair≤1 ∧ ∀ (Cinit:ℝ),0≤Cinit →
    ∃ Rpair>0, Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃ ηPair>0, ηPair<1 ∧ ηPair<Rpair ∧ ∃ Cpair≥1,
      ∀ (K c:ℝ),16≤K→0<c→c≤1/4→∃Cstar≥1,
      ∀ {T q L δ s ellCenter ell02 ell13 S:ℝ} {n N:ℕ}
    (_hT:0<T) (_hT1:T≤1) (_hq:3≤q) (_hL:Real.log 8≤L)
    (_hScale:Real.log 2≤3*Scales.alpha q*L) (_hδ:0<δ) (_hδmax:δ≤1/64) (_hSmall:136*Scales.h L^Scales.beta q<δ)
    (_hmargin:3*(Scales.d q L n*rn)+s<ellCenter)
    (_hnN:n≤N) (_hrmax:3*(Scales.d q L n*rn)≤δ*Scales.R L n)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (_hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (_hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1:MemLp Ω₀ 1 volume) (_hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (_htr:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N Vortex.ConfigurationField.strength μ₀)
    (_h1:∀k≤N,∀j,MemLp (μ₀ k j) 1 volume)
    (_hTop:∀k≤N,∀j,MemLp (μ₀ k j) ⊤ volume)
    (_hpos:∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),0≤μ₀ k j y)
    (_hmass:∀k≤N,∀j,(∫y:Plane,μ₀ k j y)=1)
    (_hCS:∀k≤N,∀j,HasCompactSupport (μ₀ k j))
    (_hμ:∀k≤N,∀j,AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (_hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j t y=0)
    (_hPoint:∀t∈Ioo (0:ℝ) T,
      c*Scales.d q L n≤‖centroid (μ n 0) t-centroid (μ n 2) t‖ ∧
      c*Scales.d q L n≤‖centroid (μ n 1) t-centroid (μ n 3) t‖)
    (_hPatch02:∀t∈Ioo (0:ℝ) T,∀i∈({0,2}:Finset (Fin 4)),∀j∈({1,3}:Finset (Fin 4)),
      ∀ᵐy∂(volume:Measure Plane),μ n j t y≠0→c*Scales.d q L n≤‖centroid (μ n i) t-y‖)
    (_hPatch13:∀t∈Ioo (0:ℝ) T,∀i∈({1,3}:Finset (Fin 4)),∀j∈({0,2}:Finset (Fin 4)),
      ∀ᵐy∂(volume:Measure Plane),μ n j t y≠0→c*Scales.d q L n≤‖centroid (μ n i) t-y‖)
    (_hSameRemote:∀t∈Ioo (0:ℝ) T,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy∂(volume:Measure Plane),μ k l t y≠0→∀j∈Finset.univ.erase l,
        ∀ᵐz∂(volume:Measure Plane),μ k j t z≠0→c*Scales.d q L k≤‖y-z‖)
    (_hlocal:∀t∈Icc (0:ℝ) T,∀j:Fin 4,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n j) t) s→μ n j t y=0)
    (_hsep:∀t∈Icc (0:ℝ) T,∀i∈({0,2}:Finset (Fin 4)),∀j∈({1,3}:Finset (Fin 4)),
      ellCenter≤‖centroid (μ n i) t-centroid (μ n j) t‖)
    (tin:ℝ) (_htin:0≤tin) (_hS:0<S) (_hEnd:tin+Scales.tau q L n*S≤T)
    (_hell02:0<ell02) (_hell13:0<ell13)
    (_hPair02:∀t∈Icc (0:ℝ) T,ell02≤‖centroid (μ n 0) t-centroid (μ n 2) t‖)
    (_hPair13:∀t∈Icc (0:ℝ) T,ell13≤‖centroid (μ n 1) t-centroid (μ n 3) t‖)
    (_hMargin:2*Scales.d q L n≤δ*Scales.R L n)
    (b₀:Fin 4→Plane)
    (_hDisk:∀i,μ₀ n i=ᵐ[volume]fun x=>DiskDensity.density (Scales.a q L n) (x-b₀ i))
    (_hEntry:∀i:Fin 4,variance (μ n i tin)+(Scales.d q L n)^2*
      deficit (Scales.a q L n) (μ n i tin)≤Cinit*(Scales.a q L n)^2)
    (_hEntry24:∀i:Fin 4,(∫x:Plane,μ n i tin x*‖x-centroid (μ n i) tin‖^24)≤
      Cinit*(Scales.d q L n)^24*(Scales.eta q L n*(1+tin/Scales.tau q L n))^8)
    (_hEntrySupport:∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centroid (μ n i) tin)
        (Scales.d q L n*(Cinit*SupportScale.polynomialRadius (Scales.eta q L n) (tin/Scales.tau q L n)))→
      μ n i tin x=0)
    (_hEta:Scales.eta q L n<ηPair)
    (_hCost:Scales.OutgoingPairConcentrationCostSmall.cost q L ap c K≤δPair)
    {a:ℝ} (_ha:a<0) (u:ℝ→VortexState)
    (_hu:∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)
    (_hA₀:Intrinsic.A (u 0).1 (u 0).2=1) (_hV₀:ActualSaddle.V (u 0).1 (u 0).2=0)
    (_hU₀:0<ActualSaddle.U (u 0).1 (u 0).2) (_hC₀:0<Intrinsic.C (u 0).1 (u 0).2)
    (_hR₀:Intrinsic.R (u 0).1 (u 0).2=8*K^2)
    (_hDir:OutgoingAsymptotics.outDirection u=1) (qrot:Circle)
    (E:ℝ) (_hEtaE:(Scales.eta q L n)^2≤E) (_hEmax:E≤1)
    (_hGrowthSmall:Cstar*(E+HierarchyRemoteClockCapsC1.clockCap q L n*S)≤1/8),
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let η:=Scales.eta q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Md:=HierarchyRemoteClockCapsC1.clockCap q L n
    let y:=fun s i=>TransportMoment.centroid (ν i) s
    let c_:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin
    let z:=SourceArcCenteredReference.reference qrot u
    let δd₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
    let δd₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
    let δm₁:=fun s=>GeneralPairs.m₁ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₁ (z s)
    let δm₂:=fun s=>GeneralPairs.m₂ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₂ (z s)
    let Ev:=fun s=>‖δd₁ s‖+‖δd₂ s‖
    let Em:=fun s=>‖δm₁ s‖+‖δm₂ s‖
    Ev 0≤E→Em 0≤E→
    ∃(P02potential:ℝ×Plane→ℝ) (B02:Set Plane) (P13potential:ℝ×Plane→ℝ) (B13:Set Plane),
      GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair η S (tin/τ)
        (fun i=>ν (SourceNormReindex.firstPairEquiv i)) un P02potential B02 ∧
      GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair η S (tin/τ)
        (fun i=>ν (SourceNormReindex.secondPairEquiv i)) un P13potential B13 ∧
      HierarchyAllFourNeutralPairsMomentSupportC1.AllFourBounds d τ tin Rpair Cpair η S (tin/τ) (μ n) ν ∧
    0<Md ∧ Md*S≤1 ∧
    (∀s∈Icc (0:ℝ) S,∀i,
      Integrable (fun x:Plane=>μ n i (time tin τ s) x • x) volume ∧
      Integrable (fun x:Plane=>ν i s x • x) volume ∧
      y s i=d⁻¹ • TransportMoment.centroid (μ n i) (time tin τ s)) ∧
    (∀f∈({δd₁,δd₂,δm₁,δm₂}:Set (ℝ→Plane)),
      AbsolutelyContinuousOnInterval f 0 S ∧
      ∀s∈Ioo (0:ℝ) S,HasDerivAt f (deriv f s) s) ∧
    AbsolutelyContinuousOnInterval Ev 0 S ∧ AbsolutelyContinuousOnInterval Em 0 S ∧
    (∀s:ℝ,0≤Ev s ∧ 0≤Em s) ∧
    (∀s∈Icc (0:ℝ) S,
      Ev s≤Cstar*(E+Md*s) ∧ Em s≤Cstar*(E*(1+s)+Md*(s+s^2))) ∧
    ∀σ∈Icc (0:ℝ) S,
      ‖GeneralPairs.q (y σ)-GeneralPairs.q (z σ)‖≤Cstar*(E+Md*S)*(K+σ) ∧
      (ap<‖GeneralPairs.d₁ (y σ)‖ ∧ ‖GeneralPairs.d₁ (y σ)‖<2) ∧
      (ap<‖GeneralPairs.d₂ (y σ)‖ ∧ ‖GeneralPairs.d₂ (y σ)‖<2) ∧
      3*(K+σ)/8≤‖GeneralPairs.q (y σ)‖ ∧ ‖GeneralPairs.q (y σ)‖<7*(K+σ) ∧
      (K+σ)/4<‖GeneralPairs.q (y σ)‖ := by
  obtain ⟨δPair,hδP,hδP1,hAll⟩ :=
    UniformOutgoingPairGeometryFromConcentrationHelper.uniform_budget hrn hap hapmax hrnmax
  refine ⟨δPair,hδP,hδP1,?_⟩
  intro Cinit hCinit
  obtain ⟨Rpair,hR,hRr,hRl,ηold,hηold,hηold1,hηoldR,Cpair,hCpair,hFactory⟩ := hAll Cinit hCinit
  obtain ⟨ηinit,hηinit,hηinit1,hPrepare⟩ := SupportScale.exists_threshold hCinit hR
  refine ⟨Rpair,hR,hRr,hRl,min ηold ηinit,lt_min hηold hηinit,
    (min_le_left _ _).trans_lt hηold1,(min_le_left _ _).trans_lt hηoldR,Cpair,hCpair,?_⟩
  intro K c hK hcGap hcQuarter
  obtain ⟨Cstar,hCstar,hGiven⟩ := hFactory K c hK hcGap hcQuarter
  refine ⟨Cstar,hCstar,?_⟩
  intro T q L δ s ellCenter ell02 ell13 S n N hT hT1 hq hL hScale hδ hδmax hSmall
    hmargin hnN hrmax Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    hcarrier hPoint hPatch02 hPatch13 hSameRemote hlocal hsep tin htin hS hEnd hell02 hell13 hPair02 hPair13
    hMargin b₀ hDisk hEntry hEntry24 hEntrySupport hEta hCost
    a ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot E hEtaE hEmax hGrowthSmall
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let η:=Scales.eta q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let y:=fun σ i=>centroid (ν i) σ
  let z:=SourceArcCenteredReference.reference qrot u
  let c_:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin
  let Md:=HierarchyRemoteClockCapsC1.clockCap q L n
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hη:0<η:=Scales.eta_pos q L n
  have hKpos:0<K:=lt_of_lt_of_le (by norm_num) hK
  have hC0:0≤Cstar:=zero_le_one.trans hCstar
  have hEtaOld:η<ηold:=hEta.trans_le (min_le_left _ _)
  have hEtaInit:η<ηinit:=hEta.trans_le (min_le_right _ _)
  have hTime (v:ℝ) (hv:v∈Icc (0:ℝ) S):time tin τ v∈Icc (0:ℝ) T:=
    ⟨add_nonneg htin (mul_nonneg hτ.le hv.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hτ.le)).trans hEnd⟩
  have hTin:tin∈Icc (0:ℝ) T:=by simpa only [time,mul_zero,add_zero] using hTime 0 ⟨le_rfl,hS.le⟩
  let F:=IntervalContinuousFlow.forward T (fun t=>canonicalVelocity (Ω t))
  let radius:=SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (centers (μ n))
  let σ:=fun v=>radius (time tin τ v)
  obtain ⟨_,_,hRadC,_,hRadIff,_,_,_,hMom,hYC,_,_,_,_⟩ :=
    CanonicalQuietStopMonitorsC1.properties hT hd hflow hΩtr hΩ1 hΩTop (μ n) (μ₀ n)
      (htr n hnN) (h1 n hnN) (hTop n hnN) (hpos n hnN) (hmass n hnN) (hCS n hnN) (hμ n hnN) (0:Plane)
  have hTimeC:ContinuousOn (time tin τ) (Icc (0:ℝ) S):=by unfold time;fun_prop
  have hSigmaC:ContinuousOn σ (Icc (0:ℝ) S):=hRadC.comp hTimeC hTime
  have hYCStage:ContinuousOn y (Icc (0:ℝ) S):=by
    exact (hYC.comp hTimeC hTime).congr (fun _ _=>rfl)
  have hCenters (v:ℝ) (hv:v∈Icc (0:ℝ) S) (i:Fin 4):
      y v i=d⁻¹ • centroid (μ n i) (time tin τ v):=(hMom _ (hTime v hv) i).2.2
  have hCore (v:ℝ) (hv:v∈Icc (0:ℝ) S) (r:ℝ) (hr:0≤r):
      σ v≤r ↔ ∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (centroid (μ n i) (time tin τ v)) r→μ n i (time tin τ v) x=0:=
    hRadIff _ (hTime v hv) r hr
  have hAge0:0≤tin/τ:=div_nonneg htin hτ.le
  have hAge:tin/τ≤η^(-1/2:ℝ):=
    (div_le_div_of_nonneg_right (hTin.2.trans hT1) hτ.le).trans
      (Scales.inv_tau_le_eta_neg_half hq (Scales.L_pos_of_log_eight_le hL).le n)
  have hInitialSize:Cinit*SupportScale.polynomialRadius η (tin/τ)<Rpair:=
    hPrepare η hη hEtaInit (tin/τ) hAge0 hAge
  have hInitialNonneg:0≤Cinit*SupportScale.polynomialRadius η (tin/τ):=by
    unfold SupportScale.polynomialRadius
    positivity
  have hRadiusInitial:σ 0<d*Rpair:=by
    have hh:σ 0≤d*(Cinit*SupportScale.polynomialRadius η (tin/τ)):=
      (hCore 0 ⟨le_rfl,hS.le⟩ _ (mul_nonneg hd.le hInitialNonneg)).mpr
        (by simpa only [time,mul_zero,add_zero] using hEntrySupport)
    exact hh.trans_lt (mul_lt_mul_of_pos_left hInitialSize hd)
  have hAnchor:c_ tin=SourceMeanCenter.center (μ n) tin:=
    (CanonicalClusterExteriorReferenceC1.source_data hT hflow hΩtr hΩ1 hΩTop
      (Scales.Gamma q L n) (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hTop n hnN) (hCS n hnN) (hμ n hnN) hTin).2.2.2.2.1
  intro hX₀ hY₀
  change ‖GeneralPairs.d₁ (y 0)-GeneralPairs.d₁ (z 0)‖+
    ‖GeneralPairs.d₂ (y 0)-GeneralPairs.d₂ (z 0)‖≤E at hX₀
  change ‖GeneralPairs.m₁ (y 0)-d⁻¹ • c_ (time tin τ 0)-GeneralPairs.m₁ (z 0)‖+
    ‖GeneralPairs.m₂ (y 0)-d⁻¹ • c_ (time tin τ 0)-GeneralPairs.m₂ (z 0)‖≤E at hY₀
  have hMd:0<Md:=(HierarchyRemoteClockCapsC1.stage_duration htin hS.le hEnd hT1).1
  have hE0:0≤E:=(sq_nonneg η).trans hEtaE
  have hEcap:E≤1/8:=by
    apply le_trans _ hGrowthSmall
    calc
      E=1*E:=(one_mul E).symm
      _≤Cstar*E:=mul_le_mul_of_nonneg_right hCstar hE0
      _≤Cstar*(E+Md*S):=mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg hMd.le hS.le)) hC0
  have hRef:=SourceOutgoingReferenceNorms.bounds ha hK (fun t ht=>(hu t ht).2)
    (fun t ht=>(hu t ht).1) hA₀ hV₀ hU₀ hC₀ hR₀ qrot 0 (by simp)
  simp only [add_zero] at hRef
  have hMidInitial:‖GeneralPairs.m₁ (y 0)-d⁻¹ • c_ (time tin τ 0)-GeneralPairs.m₁ (z 0)‖+
      ‖GeneralPairs.m₂ (y 0)-d⁻¹ • c_ (time tin τ 0)-GeneralPairs.m₂ (z 0)‖≤E*K:=
    hY₀.trans (le_mul_of_one_le_right hE0 ((by norm_num : (1:ℝ)≤16).trans hK))
  obtain ⟨_,_,hInitPair1,hInitPair2,_,_,hInitQ⟩ :=
    SourceOutgoingPairGeometryImprovementC1.bounds (y 0) (z 0) (d⁻¹ • c_ (time tin τ 0))
      hKpos hap hapmax ⟨hE0,hEcap⟩ hRef.1 hRef.2.1 ⟨hRef.2.2.1,hRef.2.2.2⟩ hX₀ hMidInitial
  let M:=SourceOutgoingStopGeometry.monitor d Rpair ap K σ y
  have hMC:ContinuousOn M (Icc (0:ℝ) S):=
    SourceOutgoingStopGeometry.continuousOn hSigmaC hYCStage d Rpair ap K
  have hM0:M 0<1:=(SourceOutgoingStopGeometry.lt_one_iff hd hR hap hKpos σ y 0).mpr
    ⟨hRadiusInitial,hInitPair1,hInitPair2,by simpa only [add_zero] using hInitQ⟩
  have hImprove (S0:ℝ) (hS0:S0∈Ioc (0:ℝ) S) (hStops:∀v∈Icc (0:ℝ) S0,M v≤1):
      σ S0<d*Rpair ∧
      (ap<‖GeneralPairs.d₁ (y S0)‖ ∧ ‖GeneralPairs.d₁ (y S0)‖<2) ∧
      (ap<‖GeneralPairs.d₂ (y S0)‖ ∧ ‖GeneralPairs.d₂ (y S0)‖<2) ∧
      (K+S0)/4<‖GeneralPairs.q (y S0)‖:=by
    let T0:=tin+τ*S0
    have hT0:0<T0:=add_pos_of_nonneg_of_pos htin (mul_pos hτ hS0.1)
    have hT0T:T0≤T:=(add_le_add le_rfl (mul_le_mul_of_nonneg_left hS0.2 hτ.le)).trans hEnd
    have hClosed {t:ℝ} (ht:t∈Icc (0:ℝ) T0):t∈Icc (0:ℝ) T:=⟨ht.1,ht.2.trans hT0T⟩
    have hOpen {t:ℝ} (ht:t∈Ioo (0:ℝ) T0):t∈Ioo (0:ℝ) T:=⟨ht.1,ht.2.trans_le hT0T⟩
    have hFlow0:=hflow.restrict hT0.le hT0T
    have hTr0 (k:ℕ) (hk:k≤N) (i:Fin 4):Flow.ExactTransportOn T0 (μ k i) (μ₀ k i) X:=
      (htr k hk i).restrict hT0T
    have hMu0 (k:ℕ) (hk:k≤N) (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ k i))
        (((volume:Measure ℝ).restrict (Icc 0 T0)).prod (volume:Measure Plane)):=
      IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ k hk i) hT0T
    have hRef0:=TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT0 hT0T hflow hΩtr hΩ1 hΩTop
    have hCarrier0:∀t∈Icc (0:ℝ) T0,∀k≤N,∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (TransportedCanonicalReference.reference T0 Ω t+(Scales.R L k:Plane))
          (δ*Scales.R L k)→μ k i t x=0:=by
      intro t ht k hk i
      rw [hRef0 t ht]
      exact hcarrier t (hClosed ht) k hk i
    have hWeak (v:ℝ) (hv:v∈Icc (0:ℝ) S0):
        σ v≤d*Rpair ∧ (ap≤‖GeneralPairs.d₁ (y v)‖ ∧ ‖GeneralPairs.d₁ (y v)‖≤2) ∧
        (ap≤‖GeneralPairs.d₂ (y v)‖ ∧ ‖GeneralPairs.d₂ (y v)‖≤2) ∧
        (K+v)/4≤‖GeneralPairs.q (y v)‖:=
      (SourceOutgoingStopGeometry.le_one_iff hd hR hap hKpos σ y v).mp (hStops v hv)
    have hStopped0:∀v∈Icc (0:ℝ) S0,∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (centroid (μ n i) (time tin τ v)) (d*Rpair)→μ n i (time tin τ v) x=0:=by
      intro v hv
      exact (hCore v ⟨hv.1,hv.2.trans hS0.2⟩ _ (mul_nonneg hd.le hR.le)).mp (hWeak v hv).1
    have hOutgoing0:∀v∈Ioo (0:ℝ) S0,
        let BN:=fun j:Fin 4=>d⁻¹ • centroid (μ n j) (time tin τ v)
        (K+v)/4≤‖GeneralPairs.q BN‖ ∧ ap≤‖GeneralPairs.d₁ BN‖ ∧ ‖GeneralPairs.d₁ BN‖≤2 ∧
        ap≤‖GeneralPairs.d₂ BN‖ ∧ ‖GeneralPairs.d₂ BN‖≤2:=by
      intro v hv
      have hY:(fun j:Fin 4=>d⁻¹ • centroid (μ n j) (time tin τ v))=y v:=
        funext (fun j=>(hCenters v ⟨hv.1.le,hv.2.le.trans hS0.2⟩ j).symm)
      dsimp only
      rw [hY]
      have hh:=hWeak v (Ioo_subset_Icc_self hv)
      exact ⟨hh.2.2.2,hh.2.1.1,hh.2.1.2,hh.2.2.1.1,hh.2.2.1.2⟩
    let c0:=CanonicalClusterExteriorReferenceC1.reference T0 Ω (Scales.Gamma q L n) (μ n) tin
    have hTin0:tin∈Icc (0:ℝ) T0:=⟨htin,le_add_of_nonneg_right (mul_nonneg hτ.le hS0.1.le)⟩
    have hAnchor0:c0 tin=SourceMeanCenter.center (μ n) tin:=
      (CanonicalClusterExteriorReferenceC1.source_data hT0 hFlow0 (hΩtr.restrict hT0T) hΩ1 hΩTop
        (Scales.Gamma q L n) (μ n) (μ₀ n) (hTr0 n hnN) (h1 n hnN) (hTop n hnN) (hCS n hnN) (hMu0 n hnN) hTin0).2.2.2.2.1
    have hAnchorEq:c0 tin=c_ tin:=hAnchor0.trans hAnchor.symm
    have hYInitial:‖GeneralPairs.m₁ (y 0)-d⁻¹ • c0 (time tin τ 0)-GeneralPairs.m₁ (z 0)‖+
        ‖GeneralPairs.m₂ (y 0)-d⁻¹ • c0 (time tin τ 0)-GeneralPairs.m₂ (z 0)‖≤E:=by
      simpa only [time,mul_zero,add_zero,hAnchorEq] using hY₀
    have hSmall0:Cstar*(E+Md*S0)≤1/8:=
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hS0.2 hMd.le)) hC0).trans hGrowthSmall
    obtain ⟨_,_,_,_,_,_,hBounds,_,_,_,_,_,_,_,_,hGeometry⟩ :=
      hGiven hT0 (hT0T.trans hT1) hq hL hScale hδ hδmax hSmall hmargin hnN hrmax
        hFlow0 (hΩtr.restrict hT0T) hΩ1 hΩTop μ μ₀ hTr0 hInit h1 hTop hpos hmass hCS hMu0 hCarrier0
        (fun t ht=>hPoint t (hOpen ht)) (fun t ht=>hPatch02 t (hOpen ht))
        (fun t ht=>hPatch13 t (hOpen ht)) (fun t ht=>hSameRemote t (hOpen ht))
        (fun t ht=>hlocal t (hClosed ht)) (fun t ht=>hsep t (hClosed ht))
        tin htin hS0.1 le_rfl hell02 hell13 (fun t ht=>hPair02 t (hClosed ht))
        (fun t ht=>hPair13 t (hClosed ht)) hMargin hOutgoing0 b₀ hDisk hEntry hEntry24 hEntrySupport
        hStopped0 hEtaOld hCost ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot E hEtaE hEmax hSmall0 hX₀ hYInitial
    have hHalf:∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (centroid (μ n i) (time tin τ S0)) (d*(Rpair/2))→μ n i (time tin τ S0) x=0:=
      fun i=>((hBounds S0 ⟨hS0.1.le,le_rfl⟩).2 i).2.2.2.2.2.2
    have hRadiusHalf:σ S0≤d*(Rpair/2):=
      (hCore S0 ⟨hS0.1.le,hS0.2⟩ _ (mul_nonneg hd.le (half_pos hR).le)).mpr hHalf
    obtain ⟨_,hPair1,hPair2,_,_,hQ⟩:=hGeometry S0 ⟨hS0.1.le,le_rfl⟩
    exact ⟨hRadiusHalf.trans_lt (mul_lt_mul_of_pos_left (half_lt_self hR) hd),hPair1,hPair2,hQ⟩
  have hNoStop:∀v∈Icc (0:ℝ) S,M v<1:=by
    intro v hv
    by_contra hn
    obtain ⟨S0,hS0,hHit,hPrior⟩:=ContinuousSupportStop.exists_first_contact hS.le hMC hM0 ⟨v,hv,le_of_not_gt hn⟩
    have hClosed:∀w∈Icc (0:ℝ) S0,M w≤1:=by
      intro w hw
      rcases lt_or_eq_of_le hw.2 with hlt|heq
      · exact (hPrior w ⟨hw.1,hlt⟩).le
      · simpa only [heq] using hHit.le
    have hStrict:M S0<1:=(SourceOutgoingStopGeometry.lt_one_iff hd hR hap hKpos σ y S0).mpr
      (hImprove S0 hS0 hClosed)
    exact (ne_of_lt hStrict) hHit
  have hStopped:∀v∈Icc (0:ℝ) S,∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centroid (μ n i) (time tin τ v)) (d*Rpair)→μ n i (time tin τ v) x=0:=by
    intro v hv
    exact (hCore v hv _ (mul_nonneg hd.le hR.le)).mp
      ((SourceOutgoingStopGeometry.le_one_iff hd hR hap hKpos σ y v).mp (hNoStop v hv).le).1
  have hOutgoing:∀v∈Ioo (0:ℝ) S,
      let BN:=fun j:Fin 4=>d⁻¹ • centroid (μ n j) (time tin τ v)
      (K+v)/4≤‖GeneralPairs.q BN‖ ∧ ap≤‖GeneralPairs.d₁ BN‖ ∧ ‖GeneralPairs.d₁ BN‖≤2 ∧
      ap≤‖GeneralPairs.d₂ BN‖ ∧ ‖GeneralPairs.d₂ BN‖≤2:=by
    intro v hv
    have hY:(fun j:Fin 4=>d⁻¹ • centroid (μ n j) (time tin τ v))=y v:=
      funext (fun j=>(hCenters v (Ioo_subset_Icc_self hv) j).symm)
    dsimp only
    rw [hY]
    have hh:=(SourceOutgoingStopGeometry.le_one_iff hd hR hap hKpos σ y v).mp
      (hNoStop v (Ioo_subset_Icc_self hv)).le
    exact ⟨hh.2.2.2,hh.2.1.1,hh.2.1.2,hh.2.2.1.1,hh.2.2.1.2⟩
  exact hGiven hT hT1 hq hL hScale hδ hδmax hSmall hmargin hnN hrmax
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier hPoint hPatch02 hPatch13
    hSameRemote hlocal hsep tin htin hS hEnd hell02 hell13 hPair02 hPair13 hMargin hOutgoing
    b₀ hDisk hEntry hEntry24 hEntrySupport hStopped hEtaOld hCost ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot
    E hEtaE hEmax hGrowthSmall hX₀ hY₀

end EulerLean.Patch.UniformOutgoingPairUnstoppedGeometryHelper

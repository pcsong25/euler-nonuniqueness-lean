import EulerLean.Patch.UniformOutgoingPairMacroFromConcentrationC1
import EulerLean.Patch.CanonicalQuietStopMonitorsC1
import EulerLean.Patch.CanonicalClusterExteriorReferenceRestrictionC1
import EulerLean.Euler.IntervalFlowRestriction
import EulerLean.Foundation.ContinuousSupportStop
import EulerLean.Vortex.SourceOutgoingStopGeometry
import EulerLean.Vortex.SourceOutgoingActiveGeometry

/-!
# Actual selected outgoing seven-stop continuation

Source PDF41--42,80--81. Original core, macro and centroid monitors
remove the selected stage stops together. Only genuine pre-entry
selected geometry and whole-history OTHER-index regimes are supplied.
ONE stopped factory is used throughout; its final application is at
Tend, and actual anchored-prefix uniqueness retains the original-H
exterior path, closed AC and genuine interior jets.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.UniformOutgoingPairSevenStopGeometryHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem ac_congr {E : Type*} [PseudoMetricSpace E] {f g : ℝ → E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (he : EqOn f g (uIcc a b)) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ,hδ,hbound⟩ := hf ε hε
  refine ⟨δ,hδ,?_⟩
  intro B hB hlen
  convert hbound B hB hlen using 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [he (hB.1 i hi).1,he (hB.1 i hi).2]

private theorem ac_jet_congr {S : ℝ} (hS : 0≤S) {f g : ℝ→Plane}
    (he : EqOn f g (Icc (0:ℝ) S)) (hf : AbsolutelyContinuousOnInterval f 0 S)
    (hjet : ∀t∈Ioo (0:ℝ) S,HasDerivAt f (deriv f t) t) :
    AbsolutelyContinuousOnInterval g 0 S ∧ ∀t∈Ioo (0:ℝ) S,HasDerivAt g (deriv g t) t := by
  refine ⟨ac_congr hf (by simpa only [uIcc_of_le hS] using he),?_⟩
  intro t ht
  have hGerm:g =ᶠ[𝓝 t] f:=by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (he (Ioo_subset_Icc_self hs)).symm
  exact ((hjet t ht).congr_of_eventuallyEq hGerm).differentiableAt.hasDerivAt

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
    (tin:ℝ)
    (_hcarrierPre:∀t∈Icc (0:ℝ) tin,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L n:Plane)) (δ*Scales.R L n)→μ n j t y=0)
    (_hcarrierOther:∀t∈Icc (0:ℝ) T,∀k≤N,k≠n→∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j t y=0)
    (_hPointPre:∀t∈Ioo (0:ℝ) tin,
      c*Scales.d q L n≤‖centroid (μ n 0) t-centroid (μ n 2) t‖ ∧
      c*Scales.d q L n≤‖centroid (μ n 1) t-centroid (μ n 3) t‖)
    (_hPatch02Pre:∀t∈Ioo (0:ℝ) tin,∀i∈({0,2}:Finset (Fin 4)),∀j∈({1,3}:Finset (Fin 4)),
      ∀ᵐy∂(volume:Measure Plane),μ n j t y≠0→c*Scales.d q L n≤‖centroid (μ n i) t-y‖)
    (_hPatch13Pre:∀t∈Ioo (0:ℝ) tin,∀i∈({1,3}:Finset (Fin 4)),∀j∈({0,2}:Finset (Fin 4)),
      ∀ᵐy∂(volume:Measure Plane),μ n j t y≠0→c*Scales.d q L n≤‖centroid (μ n i) t-y‖)
    (_hSameRemote:∀t∈Ioo (0:ℝ) T,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy∂(volume:Measure Plane),μ k l t y≠0→∀j∈Finset.univ.erase l,
        ∀ᵐz∂(volume:Measure Plane),μ k j t z≠0→c*Scales.d q L k≤‖y-z‖)
    (_hlocalPre:∀t∈Icc (0:ℝ) tin,∀j:Fin 4,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n j) t) s→μ n j t y=0)
    (_hsepPre:∀t∈Icc (0:ℝ) tin,∀i∈({0,2}:Finset (Fin 4)),∀j∈({1,3}:Finset (Fin 4)),
      ellCenter≤‖centroid (μ n i) t-centroid (μ n j) t‖)
    (_htin:0≤tin) (_hS:0<S) (_hEnd:tin+Scales.tau q L n*S≤T)
    (_hell02:0<ell02) (_hell13:0<ell13)
    (_hPair02Pre:∀t∈Icc (0:ℝ) tin,ell02≤‖centroid (μ n 0) t-centroid (μ n 2) t‖)
    (_hPair13Pre:∀t∈Icc (0:ℝ) tin,ell13≤‖centroid (μ n 1) t-centroid (μ n 3) t‖)
    (_hMargin:2*Scales.d q L n≤δ*Scales.R L n)
    (_hcAp:c≤ap) (_hEll02:ell02≤ap*Scales.d q L n) (_hEll13:ell13≤ap*Scales.d q L n)
    (_hEllCenter:ellCenter≤Scales.d q L n) (_hCoreLocal:Scales.d q L n*Rpair≤s)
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
    (_hGrowthSmall:Cstar*(E+HierarchyRemoteClockCapsC1.clockCap q L n*S)≤1/8)
    (_hMacroSmall:136*Scales.h L^Scales.beta q+((25/8:ℝ)*K+2)*(Scales.d q L n/Scales.R L n)+
      (25/8:ℝ)*((Scales.d q L n/Scales.tau q L n)/Scales.R L n)≤δ/2)
    (ρ₀:ℝ) (_hρ₀:0≤ρ₀) (_hρδ:ρ₀≤δ*Scales.R L n/4)
    (_hMeanEntry:‖SourceMeanCenter.center (μ n) tin-
      (TransportedCanonicalReference.reference T Ω tin+(Scales.R L n:Plane))‖≤ρ₀),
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
    (∀σ∈Icc (0:ℝ) S,
      ‖GeneralPairs.q (y σ)-GeneralPairs.q (z σ)‖≤Cstar*(E+Md*S)*(K+σ) ∧
      (ap<‖GeneralPairs.d₁ (y σ)‖ ∧ ‖GeneralPairs.d₁ (y σ)‖<2) ∧
      (ap<‖GeneralPairs.d₂ (y σ)‖ ∧ ‖GeneralPairs.d₂ (y σ)‖<2) ∧
      3*(K+σ)/8≤‖GeneralPairs.q (y σ)‖ ∧ ‖GeneralPairs.q (y σ)‖<7*(K+σ) ∧
      (K+σ)/4<‖GeneralPairs.q (y σ)‖) ∧
    (∀σ∈Icc (0:ℝ) S,∀i:Fin 4,
      ‖centroid (μ n i) (time tin τ σ)-c_ (time tin τ σ)‖≤
        d*((3+Cstar*(E+Md*S))*(K+σ)+1)) ∧
    ∀σ∈Icc (0:ℝ) S,∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (TransportedCanonicalReference.reference T Ω (time tin τ σ)+
        (Scales.R L n:Plane)) (3*δ*Scales.R L n/4)→μ n i (time tin τ σ) x=0 := by
  obtain ⟨δPair,hδP,hδP1,hAll⟩ :=
    UniformOutgoingPairMacroFromConcentrationHelper.uniform_budget hrn hap hapmax hrnmax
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
    tin hcarrierPre hcarrierOther hPointPre hPatch02Pre hPatch13Pre hSameRemote hlocalPre hsepPre
    htin hS hEnd hell02 hell13 hPair02Pre hPair13Pre hMargin hcAp hEll02 hEll13 hEllCenter hCoreLocal
    b₀ hDisk hEntry hEntry24 hEntrySupport hEta hCost
    a ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot E hEtaE hEmax hGrowthSmall hMacroSmall ρ₀ hρ₀ hρδ hMeanEntry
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
  let Rn:=Scales.R L n
  have hRn:0<Rn:=Scales.R_pos L n
  have hRone:Rpair≤1:=by linarith only [hRl,hapmax]
  have hRq:Rpair≤1/4:=by linarith only [hRl,hapmax]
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
  let macroRadius:=SourceSupportRadiusContinuity.rawRadius (μ₀ n) F
    (fun _ t=>TransportedCanonicalReference.reference T Ω t+(Rn:Plane))
  let ρ:=fun v=>macroRadius (time tin τ v)
  obtain ⟨_,_,hRadC,hMacroC,hRadIff,hMacroIff,_,_,hMom,hYC,_,_,_,_⟩ :=
    CanonicalQuietStopMonitorsC1.properties hT hd hflow hΩtr hΩ1 hΩTop (μ n) (μ₀ n)
      (htr n hnN) (h1 n hnN) (hTop n hnN) (hpos n hnN) (hmass n hnN) (hCS n hnN) (hμ n hnN) (Rn:Plane)
  have hTimeC:ContinuousOn (time tin τ) (Icc (0:ℝ) S):=by unfold time;fun_prop
  have hSigmaC:ContinuousOn σ (Icc (0:ℝ) S):=hRadC.comp hTimeC hTime
  have hRhoC:ContinuousOn ρ (Icc (0:ℝ) S):=hMacroC.comp hTimeC hTime
  have hYCStage:ContinuousOn y (Icc (0:ℝ) S):=by
    exact (hYC.comp hTimeC hTime).congr (fun _ _=>rfl)
  have hCenters (v:ℝ) (hv:v∈Icc (0:ℝ) S) (i:Fin 4):
      y v i=d⁻¹ • centroid (μ n i) (time tin τ v):=(hMom _ (hTime v hv) i).2.2
  have hCore (v:ℝ) (hv:v∈Icc (0:ℝ) S) (r:ℝ) (hr:0≤r):
      σ v≤r ↔ ∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (centroid (μ n i) (time tin τ v)) r→μ n i (time tin τ v) x=0:=
    hRadIff _ (hTime v hv) r hr
  have hMacro (v:ℝ) (hv:v∈Icc (0:ℝ) S) (r:ℝ) (hr:0≤r):
      ρ v≤r ↔ ∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (TransportedCanonicalReference.reference T Ω (time tin τ v)+(Rn:Plane)) r→
          μ n i (time tin τ v) x=0:=hMacroIff _ (hTime v hv) r hr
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
  have hRefMean:SourceRigidResidual.mean (z 0)=0:=
    (SourceArcCenteredReference.properties qrot (hu 0 ha).2 (hu 0 ha).1).2.1
  have hExtent:∀i:Fin 4,‖y 0 i-d⁻¹ • c_ tin‖≤(25/8:ℝ)*K+1:=by
    have hh:=SourceOutgoingConfigurationExtent.bound hRefMean hRef.2.2.2
      hInitPair1.2.le hInitPair2.2.le hMidInitial
    intro i
    have hi:=hh i
    simp only [time,mul_zero,add_zero] at hi
    exact hi.trans (by nlinarith only [hEcap,hK])
  have hInitialCenter (i:Fin 4):‖centroid (μ n i) tin-SourceMeanCenter.center (μ n) tin‖≤
      d*((25/8:ℝ)*K+1):=by
    have hi:y 0 i=d⁻¹ • centroid (μ n i) tin:=by
      simpa only [time,mul_zero,add_zero] using hCenters 0 ⟨le_rfl,hS.le⟩ i
    have he:centroid (μ n i) tin-SourceMeanCenter.center (μ n) tin=
        d • (y 0 i-d⁻¹ • c_ tin):=by
      rw [hi,hAnchor,smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ hd.ne',one_smul,one_smul]
    rw [he,norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left (hExtent i) hd.le
  have hScaleBudget:136*Scales.h L^Scales.beta q*Rn+((25/8:ℝ)*K+2)*d+
      (25/8:ℝ)*(d/τ)≤δ*Rn/2:=by
    have hh:=mul_le_mul_of_nonneg_right hMacroSmall hRn.le
    change (136*Scales.h L^Scales.beta q+((25/8:ℝ)*K+2)*(d/Rn)+
      (25/8:ℝ)*((d/τ)/Rn))*Rn≤δ/2*Rn at hh
    have he:(136*Scales.h L^Scales.beta q+((25/8:ℝ)*K+2)*(d/Rn)+
        (25/8:ℝ)*((d/τ)/Rn))*Rn=
        136*Scales.h L^Scales.beta q*Rn+((25/8:ℝ)*K+2)*d+(25/8:ℝ)*(d/τ):=by
      field_simp [hRn.ne',hτ.ne']
    rw [he] at hh
    linarith only [hh]
  have hInitialBudget:((25/8:ℝ)*K+2)*d≤δ*Rn/2:=by
    have hp:0≤136*Scales.h L^Scales.beta q*Rn:=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) hRn.le
    have hs:0≤(25/8:ℝ)*(d/τ):=by positivity
    linarith only [hScaleBudget,hp,hs]
  let Binit:=d*(Cinit*SupportScale.polynomialRadius η (tin/τ)+(25/8:ℝ)*K+1)+ρ₀
  have hBinit0:0≤Binit:=by dsimp only [Binit];positivity
  have hBinit:Binit<δ*Rn:=by
    have hh:=mul_lt_mul_of_pos_left hInitialSize hd
    have hδRn:0<δ*Rn:=mul_pos hδ hRn
    dsimp only [Binit]
    nlinarith only [hh,hRone,hInitialBudget,hρδ,hd,hδRn]
  have hInitialMacro:ρ 0<δ*Rn:=by
    apply lt_of_le_of_lt ((hMacro 0 ⟨le_rfl,hS.le⟩ Binit hBinit0).mpr ?_) hBinit
    intro i
    filter_upwards [hEntrySupport i] with x hx
    simp only [time,mul_zero,add_zero]
    intro hout
    by_contra hn
    have hxCore:x∈Metric.closedBall (centroid (μ n i) tin)
        (d*(Cinit*SupportScale.polynomialRadius η (tin/τ))):=by
      by_contra hnot
      exact hn (hx hnot)
    apply hout
    rw [Metric.mem_closedBall,dist_eq_norm]
    have htri:=norm_sub_le_norm_sub_add_norm_sub x (centroid (μ n i) tin)
      (TransportedCanonicalReference.reference T Ω tin+(Rn:Plane))
    have htri2:=norm_sub_le_norm_sub_add_norm_sub (centroid (μ n i) tin)
      (SourceMeanCenter.center (μ n) tin) (TransportedCanonicalReference.reference T Ω tin+(Rn:Plane))
    have hxDist:‖x-centroid (μ n i) tin‖≤d*(Cinit*SupportScale.polynomialRadius η (tin/τ)):=
      by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hxCore
    dsimp only [Binit]
    linarith only [htri,htri2,hxDist,hInitialCenter i,hMeanEntry]
  let six:=SourceOutgoingStopGeometry.monitor d Rpair ap K σ y
  let M:=fun v=>max (six v) (ρ v/(δ*Rn))
  have hSixC:ContinuousOn six (Icc (0:ℝ) S):=
    SourceOutgoingStopGeometry.continuousOn hSigmaC hYCStage d Rpair ap K
  have hMC:ContinuousOn M (Icc (0:ℝ) S):=hSixC.sup (hRhoC.div_const (δ*Rn))
  have hM0:M 0<1:=max_lt_iff.mpr
    ⟨(SourceOutgoingStopGeometry.lt_one_iff hd hR hap hKpos σ y 0).mpr
      ⟨hRadiusInitial,hInitPair1,hInitPair2,by simpa only [add_zero] using hInitQ⟩,
      (div_lt_one (mul_pos hδ hRn)).mpr hInitialMacro⟩
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let δd₁:=fun v=>GeneralPairs.d₁ (y v)-GeneralPairs.d₁ (z v)
  let δd₂:=fun v=>GeneralPairs.d₂ (y v)-GeneralPairs.d₂ (z v)
  let Ev:=fun v=>‖δd₁ v‖+‖δd₂ v‖
  have hRun (S0:ℝ) (hS0:S0∈Ioc (0:ℝ) S) (hStops:∀v∈Icc (0:ℝ) S0,M v≤1):
    let c0:=CanonicalClusterExteriorReferenceC1.reference (tin+τ*S0) Ω (Scales.Gamma q L n) (μ n) tin
    let δm₁:=fun v=>GeneralPairs.m₁ (y v)-d⁻¹ • c0 (time tin τ v)-GeneralPairs.m₁ (z v)
    let δm₂:=fun v=>GeneralPairs.m₂ (y v)-d⁻¹ • c0 (time tin τ v)-GeneralPairs.m₂ (z v)
    let Em:=fun v=>‖δm₁ v‖+‖δm₂ v‖
    ∃(P02potential:ℝ×Plane→ℝ) (B02:Set Plane) (P13potential:ℝ×Plane→ℝ) (B13:Set Plane),
      GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair η S0 (tin/τ)
        (fun i=>ν (SourceNormReindex.firstPairEquiv i)) un P02potential B02 ∧
      GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair η S0 (tin/τ)
        (fun i=>ν (SourceNormReindex.secondPairEquiv i)) un P13potential B13 ∧
      HierarchyAllFourNeutralPairsMomentSupportC1.AllFourBounds d τ tin Rpair Cpair η S0 (tin/τ) (μ n) ν ∧
    0<Md ∧ Md*S0≤1 ∧
    (∀s∈Icc (0:ℝ) S0,∀i,
      Integrable (fun x:Plane=>μ n i (time tin τ s) x • x) volume ∧
      Integrable (fun x:Plane=>ν i s x • x) volume ∧
      y s i=d⁻¹ • TransportMoment.centroid (μ n i) (time tin τ s)) ∧
    (∀f∈({δd₁,δd₂,δm₁,δm₂}:Set (ℝ→Plane)),
      AbsolutelyContinuousOnInterval f 0 S0 ∧
      ∀s∈Ioo (0:ℝ) S0,HasDerivAt f (deriv f s) s) ∧
    AbsolutelyContinuousOnInterval Ev 0 S0 ∧ AbsolutelyContinuousOnInterval Em 0 S0 ∧
    (∀s:ℝ,0≤Ev s ∧ 0≤Em s) ∧
    (∀s∈Icc (0:ℝ) S0,
      Ev s≤Cstar*(E+Md*s) ∧ Em s≤Cstar*(E*(1+s)+Md*(s+s^2))) ∧
    (∀σ∈Icc (0:ℝ) S0,
      ‖GeneralPairs.q (y σ)-GeneralPairs.q (z σ)‖≤Cstar*(E+Md*S0)*(K+σ) ∧
      (ap<‖GeneralPairs.d₁ (y σ)‖ ∧ ‖GeneralPairs.d₁ (y σ)‖<2) ∧
      (ap<‖GeneralPairs.d₂ (y σ)‖ ∧ ‖GeneralPairs.d₂ (y σ)‖<2) ∧
      3*(K+σ)/8≤‖GeneralPairs.q (y σ)‖ ∧ ‖GeneralPairs.q (y σ)‖<7*(K+σ) ∧
      (K+σ)/4<‖GeneralPairs.q (y σ)‖) ∧
    (∀σ∈Icc (0:ℝ) S0,∀i:Fin 4,
      ‖centroid (μ n i) (time tin τ σ)-c0 (time tin τ σ)‖≤
        d*((3+Cstar*(E+Md*S0))*(K+σ)+1)) ∧
    ∀σ∈Icc (0:ℝ) S0,∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (TransportedCanonicalReference.reference T Ω (time tin τ σ)+
        (Scales.R L n:Plane)) (3*δ*Scales.R L n/4)→μ n i (time tin τ σ) x=0 := by
    dsimp only
    let T0:=tin+τ*S0
    have hT0:0<T0:=add_pos_of_nonneg_of_pos htin (mul_pos hτ hS0.1)
    have hT0T:T0≤T:=(add_le_add le_rfl (mul_le_mul_of_nonneg_left hS0.2 hτ.le)).trans hEnd
    have hClosed {t:ℝ} (ht:t∈Icc (0:ℝ) T0):t∈Icc (0:ℝ) T:=⟨ht.1,ht.2.trans hT0T⟩
    have hOpen {t:ℝ} (ht:t∈Ioo (0:ℝ) T0):t∈Ioo (0:ℝ) T:=⟨ht.1,ht.2.trans_le hT0T⟩
    have hFlow0:=hflow.restrict hT0.le hT0T
    have hTr0:∀k≤N,∀i,Flow.ExactTransportOn T0 (μ k i) (μ₀ k i) X:=
      fun k hk i=>(htr k hk i).restrict hT0T
    have hMu0:∀k≤N,∀i,AEStronglyMeasurable (Function.uncurry (μ k i))
        (((volume:Measure ℝ).restrict (Icc 0 T0)).prod (volume:Measure Plane)):=
      fun k hk i=>IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ k hk i) hT0T
    have hRef0:=TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix
      hT0 hT0T hflow hΩtr hΩ1 hΩTop
    have hStage {t:ℝ} (ht:tin≤t) (ht0:t≤T0):
        (t-tin)/τ∈Icc (0:ℝ) S0 ∧ time tin τ ((t-tin)/τ)=t:=by
      refine ⟨⟨div_nonneg (sub_nonneg.mpr ht) hτ.le,(div_le_iff₀ hτ).mpr ?_⟩,?_⟩
      · dsimp only [T0] at ht0
        linarith only [ht0]
      · unfold time
        rw [mul_div_cancel₀ _ hτ.ne']
        ring
    have hWeak (v:ℝ) (hv:v∈Icc (0:ℝ) S0):
        σ v≤d*Rpair ∧ (ap≤‖GeneralPairs.d₁ (y v)‖ ∧ ‖GeneralPairs.d₁ (y v)‖≤2) ∧
        (ap≤‖GeneralPairs.d₂ (y v)‖ ∧ ‖GeneralPairs.d₂ (y v)‖≤2) ∧
        (K+v)/4≤‖GeneralPairs.q (y v)‖:=
      (SourceOutgoingStopGeometry.le_one_iff hd hR hap hKpos σ y v).mp
        ((le_max_left _ _).trans (hStops v hv))
    have hMacroWeak (v:ℝ) (hv:v∈Icc (0:ℝ) S0):ρ v≤δ*Rn:=
      (div_le_one (mul_pos hδ hRn)).mp ((le_max_right _ _).trans (hStops v hv))
    have hStopped0:∀v∈Icc (0:ℝ) S0,∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (centroid (μ n i) (time tin τ v)) (d*Rpair)→μ n i (time tin τ v) x=0:=by
      intro v hv
      exact (hCore v ⟨hv.1,hv.2.trans hS0.2⟩ _ (mul_nonneg hd.le hR.le)).mp (hWeak v hv).1
    have hCarrier0:∀t∈Icc (0:ℝ) T0,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (TransportedCanonicalReference.reference T0 Ω t+(Scales.R L k:Plane))
          (δ*Scales.R L k)→μ k j t x=0:=by
      intro t ht k hk j
      rw [hRef0 t ht]
      by_cases hkn:k=n
      · subst k
        by_cases hpre:t≤tin
        · exact hcarrierPre t ⟨ht.1,hpre⟩ j
        · obtain ⟨hv,heq⟩:=hStage (le_of_not_ge hpre) ht.2
          have hh:=(hMacro _ ⟨hv.1,hv.2.trans hS0.2⟩ _ (mul_pos hδ hRn).le).mp (hMacroWeak _ hv) j
          simpa only [heq] using hh
      · exact hcarrierOther t (hClosed ht) k hk hkn j
    have hScaleCenter (v:ℝ) (hv:v∈Icc (0:ℝ) S0) (i:Fin 4):
        d • y v i=centroid (μ n i) (time tin τ v):=by
      rw [hCenters v ⟨hv.1,hv.2.trans hS0.2⟩ i,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    have hPairStage (v:ℝ) (hv:v∈Icc (0:ℝ) S0):
        ap*d≤‖centroid (μ n 0) (time tin τ v)-centroid (μ n 2) (time tin τ v)‖ ∧
        ap*d≤‖centroid (μ n 1) (time tin τ v)-centroid (μ n 3) (time tin τ v)‖:=by
      have hh:=hWeak v hv
      constructor
      · rw [←hScaleCenter v hv 0,←hScaleCenter v hv 2,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
        exact (mul_le_mul_of_nonneg_left hh.2.1.1 hd.le).trans_eq' (mul_comm d ap)
      · rw [←hScaleCenter v hv 1,←hScaleCenter v hv 3,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
        exact (mul_le_mul_of_nonneg_left hh.2.2.1.1 hd.le).trans_eq' (mul_comm d ap)
    have hCrossStage (v:ℝ) (hv:v∈Icc (0:ℝ) S0) (P:Finset (Fin 4))
        (hP:P={0,2}∨P={1,3}) (i j:Fin 4) (hi:i∈P) (hj:j∈Finset.univ\P)
        (x:Plane) (hx:x∈Metric.closedBall (centroid (μ n j) (time tin τ v)) (d*Rpair)):
        d≤‖centroid (μ n i) (time tin τ v)-x‖:=by
      have hh:=hWeak v hv
      have hD:4≤(K+v)/4:=by linarith only [hK,hv.1]
      have hiBall:centroid (μ n i) (time tin τ v)∈
          Metric.closedBall ((0:Plane)+d • y v i) (2*(d*Rpair)):=by
        rw [zero_add,hScaleCenter v hv i]
        exact Metric.mem_closedBall_self (by positivity)
      have hx':x∈Metric.closedBall ((0:Plane)+d • y v j) (d*Rpair):=by
        simpa only [zero_add,hScaleCenter v hv j] using hx
      have hBound:=(SourceOutgoingActiveGeometry.scaled_active_bounds (y v) hd hD hh.2.2.2
        hh.2.1.2 hh.2.2.1.2 hR hRq (0:Plane) P hP i i j hi hi hj
        (centroid (μ n i) (time tin τ v)) x hiBall hx').1
      have hQuarter:1≤((K+v)/4)/4:=by linarith only [hD]
      have hLower:d≤d*(((K+v)/4)/4):=by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hQuarter hd.le
      exact hLower.trans hBound
    have hLocal0:∀t∈Icc (0:ℝ) T0,∀j:Fin 4,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (centroid (μ n j) t) s→μ n j t x=0:=by
      intro t ht j
      by_cases hpre:t≤tin
      · exact hlocalPre t ⟨ht.1,hpre⟩ j
      · obtain ⟨hv,heq⟩:=hStage (le_of_not_ge hpre) ht.2
        filter_upwards [hStopped0 _ hv j] with x hx
        rw [heq] at hx
        exact fun hout=>hx (fun hmem=>hout ((Metric.closedBall_subset_closedBall hCoreLocal) hmem))
    have hPoint0:∀t∈Ioo (0:ℝ) T0,
        c*d≤‖centroid (μ n 0) t-centroid (μ n 2) t‖ ∧
        c*d≤‖centroid (μ n 1) t-centroid (μ n 3) t‖:=by
      intro t ht
      by_cases hpre:t<tin
      · exact hPointPre t ⟨ht.1,hpre⟩
      · obtain ⟨hv,heq⟩:=hStage (le_of_not_gt hpre) ht.2.le
        have hh:=hPairStage _ hv
        rw [heq] at hh
        exact ⟨(mul_le_mul_of_nonneg_right hcAp hd.le).trans hh.1,
          (mul_le_mul_of_nonneg_right hcAp hd.le).trans hh.2⟩
    have hPatchStage (v:ℝ) (hv:v∈Icc (0:ℝ) S0) (P:Finset (Fin 4))
        (hP:P={0,2}∨P={1,3}) (i j:Fin 4) (hi:i∈P) (hj:j∈Finset.univ\P):
        ∀ᵐx∂(volume:Measure Plane),μ n j (time tin τ v) x≠0→
          c*d≤‖centroid (μ n i) (time tin τ v)-x‖:=by
      filter_upwards [hStopped0 v hv j] with x hx
      intro hn
      have hxCore:x∈Metric.closedBall (centroid (μ n j) (time tin τ v)) (d*Rpair):=by
        by_contra hnot
        exact hn (hx hnot)
      have hcd:c*d≤d:=by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (hcQuarter.trans (by norm_num : (1/4:ℝ)≤1)) hd.le
      exact hcd.trans (hCrossStage v hv P hP i j hi hj x hxCore)
    have hPatch020:∀t∈Ioo (0:ℝ) T0,∀i∈({0,2}:Finset (Fin 4)),∀j∈({1,3}:Finset (Fin 4)),
        ∀ᵐx∂(volume:Measure Plane),μ n j t x≠0→c*d≤‖centroid (μ n i) t-x‖:=by
      intro t ht i hi j hj
      by_cases hpre:t<tin
      · exact hPatch02Pre t ⟨ht.1,hpre⟩ i hi j hj
      · obtain ⟨hv,heq⟩:=hStage (le_of_not_gt hpre) ht.2.le
        have hj':j∈Finset.univ\({0,2}:Finset (Fin 4)):=by
          rcases Finset.mem_insert.mp hj with rfl|hj
          · decide
          · have he:j=3:=Finset.mem_singleton.mp hj
            subst j
            decide
        simpa only [heq] using hPatchStage _ hv {0,2} (Or.inl rfl) i j hi hj'
    have hPatch130:∀t∈Ioo (0:ℝ) T0,∀i∈({1,3}:Finset (Fin 4)),∀j∈({0,2}:Finset (Fin 4)),
        ∀ᵐx∂(volume:Measure Plane),μ n j t x≠0→c*d≤‖centroid (μ n i) t-x‖:=by
      intro t ht i hi j hj
      by_cases hpre:t<tin
      · exact hPatch13Pre t ⟨ht.1,hpre⟩ i hi j hj
      · obtain ⟨hv,heq⟩:=hStage (le_of_not_gt hpre) ht.2.le
        have hj':j∈Finset.univ\({1,3}:Finset (Fin 4)):=by
          rcases Finset.mem_insert.mp hj with rfl|hj
          · decide
          · have he:j=2:=Finset.mem_singleton.mp hj
            subst j
            decide
        simpa only [heq] using hPatchStage _ hv {1,3} (Or.inr rfl) i j hi hj'
    have hSep0:∀t∈Icc (0:ℝ) T0,∀i∈({0,2}:Finset (Fin 4)),∀j∈({1,3}:Finset (Fin 4)),
        ellCenter≤‖centroid (μ n i) t-centroid (μ n j) t‖:=by
      intro t ht i hi j hj
      by_cases hpre:t≤tin
      · exact hsepPre t ⟨ht.1,hpre⟩ i hi j hj
      · obtain ⟨hv,heq⟩:=hStage (le_of_not_ge hpre) ht.2
        have hj':j∈Finset.univ\({0,2}:Finset (Fin 4)):=by
          rcases Finset.mem_insert.mp hj with rfl|hj
          · decide
          · have he:j=3:=Finset.mem_singleton.mp hj
            subst j
            decide
        have hh:=hCrossStage _ hv {0,2} (Or.inl rfl) i j hi hj'
          (centroid (μ n j) (time tin τ ((t-tin)/τ))) (Metric.mem_closedBall_self (by positivity))
        rw [heq] at hh
        exact hEllCenter.trans hh
    have hPair020:∀t∈Icc (0:ℝ) T0,ell02≤‖centroid (μ n 0) t-centroid (μ n 2) t‖:=by
      intro t ht
      by_cases hpre:t≤tin
      · exact hPair02Pre t ⟨ht.1,hpre⟩
      · obtain ⟨hv,heq⟩:=hStage (le_of_not_ge hpre) ht.2
        have hh:=(hPairStage _ hv).1
        rw [heq] at hh
        exact hEll02.trans hh
    have hPair130:∀t∈Icc (0:ℝ) T0,ell13≤‖centroid (μ n 1) t-centroid (μ n 3) t‖:=by
      intro t ht
      by_cases hpre:t≤tin
      · exact hPair13Pre t ⟨ht.1,hpre⟩
      · obtain ⟨hv,heq⟩:=hStage (le_of_not_ge hpre) ht.2
        have hh:=(hPairStage _ hv).2
        rw [heq] at hh
        exact hEll13.trans hh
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
    have hPath0:=CanonicalClusterExteriorReferenceRestrictionC1.reference_eq_on_prefix
      hT0 hT0T hflow hΩtr hΩ1 hΩTop (Scales.Gamma q L n) (μ n) (μ₀ n)
      (htr n hnN) (h1 n hnN) (hTop n hnN) (hCS n hnN) (hμ n hnN) hTin0
    have hAnchorEq:c0 tin=c_ tin:=hPath0 tin hTin0
    have hYInitial:‖GeneralPairs.m₁ (y 0)-d⁻¹ • c0 (time tin τ 0)-GeneralPairs.m₁ (z 0)‖+
        ‖GeneralPairs.m₂ (y 0)-d⁻¹ • c0 (time tin τ 0)-GeneralPairs.m₂ (z 0)‖≤E:=by
      simpa only [time,mul_zero,add_zero,hAnchorEq] using hY₀
    have hMean0:‖SourceMeanCenter.center (μ n) tin-
        (TransportedCanonicalReference.reference T0 Ω tin+(Rn:Plane))‖≤ρ₀:=by
      rw [hRef0 tin hTin0]
      exact hMeanEntry
    have hSmall0:Cstar*(E+Md*S0)≤1/8:=
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hS0.2 hMd.le)) hC0).trans hGrowthSmall
    obtain ⟨Pa,Ba,Pb,Bb,hPa,hPb,hBounds,hMd0,hMdS,hCenters0,hJets,hEvAC,hEmAC,hNonneg,hGrowth,hGeometry,hPhysical,hMacro0⟩ :=
      hGiven hT0 (hT0T.trans hT1) hq hL hScale hδ hδmax hSmall hmargin hnN hrmax
        hFlow0 (hΩtr.restrict hT0T) hΩ1 hΩTop μ μ₀ hTr0 hInit h1 hTop hpos hmass hCS hMu0 hCarrier0
        hPoint0 hPatch020 hPatch130 (fun t ht=>hSameRemote t (hOpen ht)) hLocal0 hSep0
        tin htin hS0.1 le_rfl hell02 hell13 hPair020 hPair130 hMargin hOutgoing0
        b₀ hDisk hEntry hEntry24 hEntrySupport hStopped0 hEtaOld hCost ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot
        E hEtaE hEmax hSmall0 hMacroSmall ρ₀ hρ₀ hρδ hMean0 hX₀ hYInitial
    refine ⟨Pa,Ba,Pb,Bb,hPa,hPb,hBounds,hMd0,hMdS,hCenters0,hJets,hEvAC,hEmAC,hNonneg,hGrowth,hGeometry,hPhysical,?_⟩
    intro v hv i
    have hv0:time tin τ v∈Icc (0:ℝ) T0:=
      ⟨add_nonneg htin (mul_nonneg hτ.le hv.1),add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hτ.le)⟩
    have hh:=hMacro0 v hv i
    rw [hRef0 _ hv0] at hh
    exact hh
  have hImprove (S0:ℝ) (hS0:S0∈Ioc (0:ℝ) S) (hStops:∀v∈Icc (0:ℝ) S0,M v≤1):M S0<1:=by
    obtain ⟨_,_,_,_,_,_,hBounds,_,_,_,_,_,_,_,_,hGeometry,_,hMacro0⟩:=hRun S0 hS0 hStops
    have hHalf:∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (centroid (μ n i) (time tin τ S0)) (d*(Rpair/2))→μ n i (time tin τ S0) x=0:=
      fun i=>((hBounds S0 ⟨hS0.1.le,le_rfl⟩).2 i).2.2.2.2.2.2
    have hRadiusHalf:σ S0≤d*(Rpair/2):=
      (hCore S0 ⟨hS0.1.le,hS0.2⟩ _ (mul_nonneg hd.le (half_pos hR).le)).mpr hHalf
    have hMacroQuarter:ρ S0≤3*δ*Rn/4:=
      (hMacro S0 ⟨hS0.1.le,hS0.2⟩ _ (by positivity)).mpr (hMacro0 S0 ⟨hS0.1.le,le_rfl⟩)
    obtain ⟨_,hPair1,hPair2,_,_,hQ⟩:=hGeometry S0 ⟨hS0.1.le,le_rfl⟩
    apply max_lt_iff.mpr
    refine ⟨(SourceOutgoingStopGeometry.lt_one_iff hd hR hap hKpos σ y S0).mpr
      ⟨hRadiusHalf.trans_lt (mul_lt_mul_of_pos_left (half_lt_self hR) hd),hPair1,hPair2,hQ⟩,?_⟩
    exact (div_lt_one (mul_pos hδ hRn)).mpr (hMacroQuarter.trans_lt (by nlinarith only [mul_pos hδ hRn]))
  have hNoStop:∀v∈Icc (0:ℝ) S,M v<1:=by
    intro v hv
    by_contra hn
    obtain ⟨S0,hS0,hHit,hPrior⟩:=ContinuousSupportStop.exists_first_contact hS.le hMC hM0 ⟨v,hv,le_of_not_gt hn⟩
    have hClosed:∀w∈Icc (0:ℝ) S0,M w≤1:=by
      intro w hw
      rcases lt_or_eq_of_le hw.2 with hlt|heq
      · exact (hPrior w ⟨hw.1,hlt⟩).le
      · simpa only [heq] using hHit.le
    exact (ne_of_lt (hImprove S0 hS0 hClosed)) hHit
  obtain ⟨Pa,Ba,Pb,Bb,hPa,hPb,hBounds,hMd0,hMdS,hCenters0,hJets,hEvAC,hEmAC,hNonneg,hGrowth,hGeometry,hPhysical,hMacro0⟩:=
    hRun S ⟨hS,le_rfl⟩ (fun v hv=>(hNoStop v hv).le)
  let Tend:=tin+τ*S
  let c0:=CanonicalClusterExteriorReferenceC1.reference Tend Ω (Scales.Gamma q L n) (μ n) tin
  let δm01:=fun v=>GeneralPairs.m₁ (y v)-d⁻¹ • c0 (time tin τ v)-GeneralPairs.m₁ (z v)
  let δm02:=fun v=>GeneralPairs.m₂ (y v)-d⁻¹ • c0 (time tin τ v)-GeneralPairs.m₂ (z v)
  let Em0:=fun v=>‖δm01 v‖+‖δm02 v‖
  let δm₁:=fun v=>GeneralPairs.m₁ (y v)-d⁻¹ • c_ (time tin τ v)-GeneralPairs.m₁ (z v)
  let δm₂:=fun v=>GeneralPairs.m₂ (y v)-d⁻¹ • c_ (time tin τ v)-GeneralPairs.m₂ (z v)
  let Em:=fun v=>‖δm₁ v‖+‖δm₂ v‖
  have hTend:0<Tend:=add_pos_of_nonneg_of_pos htin (mul_pos hτ hS)
  have hTinEnd:tin∈Icc (0:ℝ) Tend:=⟨htin,le_add_of_nonneg_right (mul_nonneg hτ.le hS.le)⟩
  have hPath:=CanonicalClusterExteriorReferenceRestrictionC1.reference_eq_on_prefix
    hTend hEnd hflow hΩtr hΩ1 hΩTop (Scales.Gamma q L n) (μ n) (μ₀ n)
    (htr n hnN) (h1 n hnN) (hTop n hnN) (hCS n hnN) (hμ n hnN) hTinEnd
  have hPathStage (v:ℝ) (hv:v∈Icc (0:ℝ) S):c0 (time tin τ v)=c_ (time tin τ v):=
    hPath _ ⟨add_nonneg htin (mul_nonneg hτ.le hv.1),
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hτ.le)⟩
  have hEq1:EqOn δm01 δm₁ (Icc (0:ℝ) S):=fun v hv=>by simp only [δm01,δm₁,hPathStage v hv]
  have hEq2:EqOn δm02 δm₂ (Icc (0:ℝ) S):=fun v hv=>by simp only [δm02,δm₂,hPathStage v hv]
  have hEqEm:EqOn Em0 Em (Icc (0:ℝ) S):=fun v hv=>by simp only [Em0,Em,hEq1 hv,hEq2 hv]
  have hJetsFinal:∀f∈({δd₁,δd₂,δm₁,δm₂}:Set (ℝ→Plane)),
      AbsolutelyContinuousOnInterval f 0 S ∧ ∀v∈Ioo (0:ℝ) S,HasDerivAt f (deriv f v) v:=by
    intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact hJets δd₁ (by simp)
    · exact hJets δd₂ (by simp)
    · exact ac_jet_congr hS.le hEq1 (hJets δm01 (Or.inr (Or.inr (Or.inl rfl)))).1 (hJets δm01 (Or.inr (Or.inr (Or.inl rfl)))).2
    · exact ac_jet_congr hS.le hEq2 (hJets δm02 (Or.inr (Or.inr (Or.inr rfl)))).1 (hJets δm02 (Or.inr (Or.inr (Or.inr rfl)))).2
  have hEmFinal:AbsolutelyContinuousOnInterval Em 0 S:=
    ac_congr hEmAC (by simpa only [uIcc_of_le hS.le] using hEqEm)
  refine ⟨Pa,Ba,Pb,Bb,hPa,hPb,hBounds,hMd0,hMdS,hCenters0,hJetsFinal,hEvAC,hEmFinal,
    fun v=>⟨add_nonneg (norm_nonneg _) (norm_nonneg _),add_nonneg (norm_nonneg _) (norm_nonneg _)⟩,?_,hGeometry,?_,hMacro0⟩
  · intro v hv
    change Ev v≤Cstar*(E+Md*v) ∧ Em v≤Cstar*(E*(1+v)+Md*(v+v^2))
    have hh:Em0 v≤Cstar*(E*(1+v)+Md*(v+v^2)):=(hGrowth v hv).2
    rw [hEqEm hv] at hh
    exact ⟨(hGrowth v hv).1,hh⟩
  · intro v hv i
    have hh:‖centroid (μ n i) (time tin τ v)-c0 (time tin τ v)‖≤
        d*((3+Cstar*(E+Md*S))*(K+v)+1):=hPhysical v hv i
    rw [hPathStage v hv] at hh
    exact hh

end EulerLean.Patch.UniformOutgoingPairSevenStopGeometryHelper

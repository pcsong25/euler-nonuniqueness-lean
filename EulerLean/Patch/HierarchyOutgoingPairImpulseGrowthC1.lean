import EulerLean.Patch.HierarchyOutgoingPairImpulseRateC1
import EulerLean.Foundation.ContinuousIntegratedGronwall

/-!
# Actual outgoing-stage impulse growth from its genuine entry value

Printed43--44. ONE actual outgoing producer retains all constants and
outputs. The original physical-zero impulse FTC is subtracted at the
actual entry time; genuine interval translation and integrable rates
then give stage growth with the literal entry impulse retained.
No density restart, zero-entry value or pre-entry estimate is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyOutgoingPairImpulseGrowthC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

/-- Actual conclusion only; the entry impulse is the original integral. -/
def StageGrowthData (q L:ℝ) (nPrev:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (tin K σ:ℝ):Prop:=
  let n:=nPrev+1
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let Γ:=Scales.Gamma q L n
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ n)
  let I:=TransportMoment.centroid ω
  let H:=256*Scales.h L^Scales.beta q*Scales.R L nPrev^(Scales.nu q-3)
  ‖I (time tin τ σ)‖≤(‖I tin‖+H*Γ*((14*K+12)*d^2*(τ*σ)+7*Γ*(τ*σ)^2))*
    Real.exp ((64*Scales.h L^Scales.beta q)*(τ*σ))

theorem exists_constants {rn ap Cinit : ℝ} (hrn : 0<rn) (hap : 0<ap)
    (hapmax : ap≤1/2) (hrnmax : rn≤ap/64) (hCinit : 0≤Cinit) :
    ∃ Rpair>0, Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃ δPair>0, δPair≤1 ∧ ∃ ηPair>0, ηPair<1 ∧ ηPair<Rpair ∧ ∃ Cpair≥1,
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
    (∀σ∈Icc (0:ℝ) S,
      ‖GeneralPairs.q (y σ)-GeneralPairs.q (z σ)‖≤Cstar*(E+Md*S)*(K+σ) ∧
      (ap<‖GeneralPairs.d₁ (y σ)‖ ∧ ‖GeneralPairs.d₁ (y σ)‖<2) ∧
      (ap<‖GeneralPairs.d₂ (y σ)‖ ∧ ‖GeneralPairs.d₂ (y σ)‖<2) ∧
      3*(K+σ)/8≤‖GeneralPairs.q (y σ)‖ ∧ ‖GeneralPairs.q (y σ)‖<7*(K+σ) ∧
      (K+σ)/4<‖GeneralPairs.q (y σ)‖) ∧
    (∀nPrev:ℕ,n=nPrev+1→∀σ∈Icc (0:ℝ) S,
      time tin τ σ∈Ioo (0:ℝ) T→HierarchyOutgoingPairImpulseRateC1.ImpulseRateData q L N nPrev μ tin K σ) ∧
    ∀nPrev:ℕ,n=nPrev+1→∀σ∈Icc (0:ℝ) S,StageGrowthData q L nPrev μ tin K σ :=by
  obtain ⟨Rpair,hR,hRr,hRl,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hFactory⟩:=
    HierarchyOutgoingPairImpulseRateC1.exists_constants hrn hap hapmax hrnmax hCinit
  refine ⟨Rpair,hR,hRr,hRl,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,?_⟩
  intro K c hK hc hcQuarter
  obtain ⟨Cstar,hCstar,hGiven⟩:=hFactory K c hK hc hcQuarter
  refine ⟨Cstar,hCstar,?_⟩
  intro T q L δ s ellCenter ell02 ell13 S n N hT hT1 hq hL hScale hδ hδmax hSmall
    hmargin hnN hrmax Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    hcarrier hPoint hPatch02 hPatch13 hSameRemote hlocal hsep tin htin hS hEnd hell02 hell13 hPair02 hPair13
    hMargin b₀ hDisk hEntry hEntry24 hEntrySupport hEta hCost
    a ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot E hEtaE hEmax hGrowthSmall
  dsimp only
  intro hEv0 hEm0
  obtain ⟨P02,B02,P13,B13,h02,h13,hBounds,hMd,hMdS,hMom,hReg,hEvAC,hEmAC,hPos,hGrowth,hGeom,hRateData⟩:=
    hGiven hT hT1 hq hL hScale hδ hδmax hSmall hmargin hnN hrmax hflow hΩtr hΩ1 hΩTop μ μ₀
      htr hInit h1 hTop hpos hmass hCS hμ hcarrier hPoint hPatch02 hPatch13 hSameRemote hlocal hsep
      tin htin hS hEnd hell02 hell13 hPair02 hPair13 hMargin b₀ hDisk hEntry hEntry24 hEntrySupport
      hEta hCost ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot E hEtaE hEmax hGrowthSmall hEv0 hEm0
  refine ⟨P02,B02,P13,B13,h02,h13,hBounds,hMd,hMdS,hMom,hReg,hEvAC,hEmAC,hPos,hGrowth,hGeom,hRateData,?_⟩
  intro nPrev hn
  subst n
  let d:=Scales.d q L (nPrev+1)
  let τ:=Scales.tau q L (nPrev+1)
  let Γ:=Scales.Gamma q L (nPrev+1)
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ (nPrev+1))
  let F:=fun t=>HierarchyExteriorFiniteGradient.field q L N (nPrev+1) strength (fun j i=>μ j i t)
  let I:=TransportMoment.centroid ω
  let R:=centroidRate ω F
  let H:=256*Scales.h L^Scales.beta q*Scales.R L nPrev^(Scales.nu q-3)
  let M:=64*Scales.h L^Scales.beta q
  let A:=14*K+12
  let U:=τ*S
  let D:=fun v:ℝ=>‖I (tin+v)‖
  let Rshift:=fun v:ℝ=>R (tin+v)
  let f:=fun v:ℝ=>H*Γ*(A*d^2+14*Γ*v)
  have hτ:0<τ:=Scales.tau_pos q L (nPrev+1)
  have hΓ:0<Γ:=Scales.Gamma_pos q L (nPrev+1)
  have hU:0<U:=mul_pos hτ hS
  have hM:0≤M:=mul_nonneg (by norm_num : (0:ℝ)≤64)
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hH:0≤H:=mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤256)
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
    (Real.rpow_pos_of_pos (Scales.R_pos L nPrev) _).le
  have hA:0≤A:=by dsimp only [A]; linarith only [hK]
  have hTime (v:ℝ) (hv:v∈Icc (0:ℝ) U):tin+v∈Icc (0:ℝ) T:=
    ⟨add_nonneg htin hv.1,(add_le_add le_rfl hv.2).trans hEnd⟩
  have hTimeOpen (v:ℝ) (hv:v∈Ioo (0:ℝ) U):tin+v∈Ioo (0:ℝ) T:=
    ⟨add_pos_of_nonneg_of_pos htin hv.1,(add_lt_add_of_le_of_lt (le_refl tin) hv.2).trans_le hEnd⟩
  have hTin:tin∈Icc (0:ℝ) T:=by simpa only [add_zero] using hTime 0 ⟨le_rfl,hU.le⟩
  obtain ⟨hField,hAC,hC1,hRC,hRI,hCurrent,hJet,hFTC⟩:=
    HierarchySignedImpulseDynamicsC1.at_index hT hnN hflow hΩtr hΩ1 hΩTop
      μ μ₀ htr hInit h1 hTop (hCS (nPrev+1) hnN) (hμ (nPrev+1) hnN)
  change (∀t∈Ioo (0:ℝ) T,HasDerivAt I (R t) t) at hJet
  change (∀t∈Icc (0:ℝ) T,I t=I 0+∫v in 0..t,R v) at hFTC
  have hIC:ContinuousOn I (Icc (0:ℝ) T):=hAC.continuousOn.mono Icc_subset_uIcc
  have hShift:ContinuousOn (fun v:ℝ=>tin+v) (Icc (0:ℝ) U):=by fun_prop
  have hDC:ContinuousOn D (Icc (0:ℝ) U):=(hIC.comp hShift hTime).norm
  have hRSC:ContinuousOn Rshift (Icc (0:ℝ) U):=hRC.comp hShift hTime
  have hDI:IntervalIntegrable D volume 0 U:=hDC.intervalIntegrable_of_Icc hU.le
  have hRSI:IntervalIntegrable Rshift volume 0 U:=hRSC.intervalIntegrable_of_Icc hU.le
  have hfC:Continuous f:=by dsimp only [f]; fun_prop
  have hfI:IntervalIntegrable f volume 0 U:=hfC.intervalIntegrable 0 U
  have hMajorI:IntervalIntegrable (fun v=>M*D v+f v) volume 0 U:=
    (hDI.const_mul M).add hfI
  have hf0:∀ᵐv∂((volume:Measure ℝ).restrict (Icc 0 U)),0≤f v:=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact mul_nonneg (mul_nonneg hH hΓ.le)
      (add_nonneg (mul_nonneg hA (sq_nonneg d)) (mul_nonneg (by positivity : 0≤14*Γ) hv.1))
  have hRate (v:ℝ) (hv:v∈Ioo (0:ℝ) U):‖Rshift v‖≤M*D v+f v:=by
    have hNative:v/τ∈Icc (0:ℝ) S:=⟨div_nonneg hv.1.le hτ.le,
      (div_le_iff₀ hτ).mpr (by simpa only [U,mul_comm] using hv.2.le)⟩
    have hTimeEq:time tin τ (v/τ)=tin+v:=by dsimp only [time]; field_simp
    have hPhys:time tin τ (v/τ)∈Ioo (0:ℝ) T:=hTimeEq.symm ▸ hTimeOpen v hv
    have hData:=hRateData nPrev rfl (v/τ) hNative hPhys
    dsimp only [HierarchyOutgoingPairImpulseRateC1.ImpulseRateData] at hData
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hh⟩:=hData
    change ‖deriv I (time tin τ (v/τ))‖≤M*‖I (time tin τ (v/τ))‖+
      H*Γ*(A*d^2+14*Γ*(time tin τ (v/τ)-tin)) at hh
    rw [hTimeEq,add_sub_cancel_left] at hh
    change ‖deriv I (tin+v)‖≤M*D v+f v at hh
    rw [(hJet (tin+v) (hTimeOpen v hv)).deriv] at hh
    exact hh
  have hRateAE:∀ᵐv∂((volume:Measure ℝ).restrict (Ioo 0 U)),‖Rshift v‖≤M*D v+f v:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun v hv=>hRate v hv)
  have hRateClosed:∀ᵐv∂((volume:Measure ℝ).restrict (Icc 0 U)),‖Rshift v‖≤M*D v+f v:=by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hRateAE
  have hRIT:IntervalIntegrable R volume 0 T:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hRI
  have hR0tin:IntervalIntegrable R volume 0 tin:=hRIT.mono_set (by
    simpa only [uIcc_of_le hTin.1,uIcc_of_le hT.le] using Icc_subset_Icc le_rfl hTin.2)
  have hStageFTC (v:ℝ) (hv:v∈Icc (0:ℝ) U):I (tin+v)=I tin+∫w in 0..v,Rshift w:=by
    have hR0time:IntervalIntegrable R volume 0 (tin+v):=hRIT.mono_set (by
      simpa only [uIcc_of_le (hTime v hv).1,uIcc_of_le hT.le] using
        Icc_subset_Icc le_rfl (hTime v hv).2)
    have hSub:I (tin+v)-I tin=∫w in tin..tin+v,R w:=by
      rw [hFTC (tin+v) (hTime v hv),hFTC tin hTin]
      simpa only [add_sub_add_left_eq_sub] using
        intervalIntegral.integral_interval_sub_left hR0time hR0tin
    have hTranslation:(∫w in 0..v,Rshift w)=∫w in tin..tin+v,R w:=by
      simpa only [Rshift,add_zero] using
        intervalIntegral.integral_comp_add_left (f:=R) (a:=0) (b:=v) tin
    rw [←hTranslation] at hSub
    exact (sub_eq_iff_eq_add.mp hSub).trans (add_comm _ _)
  have hIntegral (v:ℝ) (hv:v∈Icc (0:ℝ) U):D v≤D 0+∫w in 0..v,M*D w+f w:=by
    have hSub:uIcc (0:ℝ) v⊆uIcc 0 U:=by
      simpa only [uIcc_of_le hv.1,uIcc_of_le hU.le] using Icc_subset_Icc le_rfl hv.2
    have hNormI:IntervalIntegrable (fun w=>‖Rshift w‖) volume 0 v:=(hRSI.mono_set hSub).norm
    have hDomI:IntervalIntegrable (fun w=>M*D w+f w) volume 0 v:=hMajorI.mono_set hSub
    have hCompare:=intervalIntegral.integral_mono_ae_restrict hv.1 hNormI hDomI
      (hRateClosed.filter_mono (ae_mono
        (Measure.restrict_mono (Icc_subset_Icc le_rfl hv.2) le_rfl)))
    calc
      D v=‖I tin+∫w in 0..v,Rshift w‖:=congrArg norm (hStageFTC v hv)
      _≤‖I tin‖+‖∫w in 0..v,Rshift w‖:=norm_add_le _ _
      _≤‖I tin‖+∫w in 0..v,‖Rshift w‖:=add_le_add le_rfl
        (intervalIntegral.norm_integral_le_integral_norm hv.1)
      _≤D 0+∫w in 0..v,M*D w+f w:=by simpa only [D,add_zero] using add_le_add le_rfl hCompare
  have hStageGrowth:=ContinuousIntegratedGronwall.bound hU.le hM hDC hfI hf0 hIntegral
  have hForceIntegral (v:ℝ):(∫w in 0..v,f w)=H*Γ*(A*d^2*v+7*Γ*v^2):=by
    have hConstI:IntervalIntegrable (fun _:ℝ=>A*d^2) volume 0 v:=intervalIntegrable_const
    have hLinI:IntervalIntegrable (fun w:ℝ=>14*Γ*w) volume 0 v:=
      (continuous_id.intervalIntegrable 0 v).const_mul (14*Γ)
    dsimp only [f]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hConstI hLinI,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
    ring
  intro σ hσ
  have hElapsed:τ*σ∈Icc (0:ℝ) U:=⟨mul_nonneg hτ.le hσ.1,mul_le_mul_of_nonneg_left hσ.2 hτ.le⟩
  have hh:=hStageGrowth (τ*σ) hElapsed
  rw [hForceIntegral] at hh
  simpa only [D,add_zero,StageGrowthData,time] using hh

end EulerLean.Patch.HierarchyOutgoingPairImpulseGrowthC1

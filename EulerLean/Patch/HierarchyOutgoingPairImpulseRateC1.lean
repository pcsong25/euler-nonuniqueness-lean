import EulerLean.Patch.HierarchyOutgoingPairUnstoppedGeometryC1
import EulerLean.Patch.HierarchySignedImpulseRemainderC1

/-!
# Actual outgoing impulse rate with both neutral-pair products

Printed43--44. ONE outgoing producer retains its original constants,
matching potentials and all conclusions. Its actual probability cores and
pair/q geometry give the physical grouped cost on that SAME stage.
The generated current impulse and original physical clock are retained.
No source-box, pre-entry extrapolation or zero-current impulse is used.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyOutgoingPairImpulseRateC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

/-- Actual conclusions only, appended to the original outgoing outputs. -/
def ImpulseRateData (q L:ℝ) (N nPrev:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (tin K σ:ℝ):Prop:=
  let n:=nPrev+1
  let d:=Scales.d q L n
  let Γ:=Scales.Gamma q L n
  let t:=time tin (Scales.tau q L n) σ
  let b:=fun i=>center (μ n i t)
  let c:=SourceRigidResidual.mean b
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ n)
  let F:=fun s=>HierarchyExteriorFiniteGradient.field q L N n strength (fun j i=>μ j i s)
  let I:=TransportMoment.centroid ω
  let H:=256*Scales.h L^Scales.beta q*Scales.R L nPrev^(Scales.nu q-3)
  let cost:=‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c‖+‖GeneralPairs.d₁ b‖)+
    ‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c‖+‖GeneralPairs.d₂ b‖)+
    ∑i:Fin 4,variance (μ n i t)
  (∀i,Integrable (fun x:Plane=>μ n i t x • x) volume ∧
    Integrable (fun x:Plane=>μ n i t x • F t x) volume ∧
    Integrable (fun x:Plane=>μ n i t x*‖x-b i‖^2) volume) ∧
  (‖GeneralPairs.d₁ b‖≤2*d ∧ ‖GeneralPairs.d₂ b‖≤2*d) ∧
  (‖GeneralPairs.m₁ b-c‖=‖GeneralPairs.q b‖/2 ∧
    ‖GeneralPairs.m₂ b-c‖=‖GeneralPairs.q b‖/2) ∧
  (‖GeneralPairs.m₁ b-c‖≤7*d*(K+σ)/2 ∧ ‖GeneralPairs.m₂ b-c‖≤7*d*(K+σ)/2) ∧
  (∀i,0≤variance (μ n i t) ∧ variance (μ n i t)≤d^2) ∧
  (∑i:Fin 4,variance (μ n i t))≤4*d^2 ∧
  cost≤(14*K+12)*d^2+14*Γ*(t-tin) ∧
  cost≤(14*K+12)*d^2+14*Γ*t ∧
  HasDerivAt I (centroidRate ω F t) t ∧
  ‖fderiv ℝ (F t) c‖≤64*Scales.h L^Scales.beta q ∧
  ‖deriv I t-fderiv ℝ (F t) c (I t)‖≤H*Γ*((14*K+12)*d^2+14*Γ*(t-tin)) ∧
  ‖deriv I t‖≤64*Scales.h L^Scales.beta q*‖I t‖+
    H*Γ*((14*K+12)*d^2+14*Γ*(t-tin))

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
    ∀nPrev:ℕ,n=nPrev+1→∀σ∈Icc (0:ℝ) S,
      time tin τ σ∈Ioo (0:ℝ) T→ImpulseRateData q L N nPrev μ tin K σ :=by
  obtain ⟨Rpair,hR,hRr,hRl,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hFactory⟩:=
    HierarchyOutgoingPairUnstoppedGeometryC1.exists_constants hrn hap hapmax hrnmax hCinit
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
  obtain ⟨P02,B02,P13,B13,h02,h13,hBounds,hMd,hMdS,hMom,hReg,hEvAC,hEmAC,hPos,hGrowth,hGeom⟩:=
    hGiven hT hT1 hq hL hScale hδ hδmax hSmall hmargin hnN hrmax hflow hΩtr hΩ1 hΩTop μ μ₀
      htr hInit h1 hTop hpos hmass hCS hμ hcarrier hPoint hPatch02 hPatch13 hSameRemote hlocal hsep
      tin htin hS hEnd hell02 hell13 hPair02 hPair13 hMargin b₀ hDisk hEntry hEntry24 hEntrySupport
      hEta hCost ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot E hEtaE hEmax hGrowthSmall hEv0 hEm0
  refine ⟨P02,B02,P13,B13,h02,h13,hBounds,hMd,hMdS,hMom,hReg,hEvAC,hEmAC,hPos,hGrowth,hGeom,?_⟩
  intro nPrev hn σ hσ ht
  subst n
  dsimp only [ImpulseRateData]
  classical
  let d:=Scales.d q L (nPrev+1)
  let τ:=Scales.tau q L (nPrev+1)
  let Γ:=Scales.Gamma q L (nPrev+1)
  let t:=time tin τ σ
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ (nPrev+1))
  let y:=fun v i=>centroid (ν i) v
  let b:=fun i=>center (μ (nPrev+1) i t)
  let c0:=SourceRigidResidual.mean b
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ (nPrev+1))
  let F:=fun v=>HierarchyExteriorFiniteGradient.field q L N (nPrev+1) strength (fun j i=>μ j i v)
  let I:=TransportMoment.centroid ω
  let H:=256*Scales.h L^Scales.beta q*Scales.R L nPrev^(Scales.nu q-3)
  have hd:0<d:=Scales.d_pos q L (nPrev+1)
  have hΓ:0<Γ:=Scales.Gamma_pos q L (nPrev+1)
  have hH:0≤H:=mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤256)
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
    (Real.rpow_pos_of_pos (Scales.R_pos L nPrev) _).le
  have htC:t∈Icc (0:ℝ) T:=Ioo_subset_Icc_self ht
  have hNow1 (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (h1 j hj i) t htC).1
  have hNowTop (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (hTop j hj i) t htC).1
  have hProb (j:ℕ) (hj:j≤N) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htC)
      (htr j hj i t htC) (memLp_one_iff_integrable.mp (h1 j hj i)) (hpos j hj i)
  have hMass (j:ℕ) (hj:j≤N) (i:Fin 4):(∫x:Plane,μ j i t x)=1:=
    (hProb j hj i).2.2.trans (hmass j hj i)
  have hCenter (i:Fin 4):y σ i=d⁻¹ • b i:=(hMom σ hσ i).2.2
  have hD1:‖GeneralPairs.d₁ b‖=d*‖GeneralPairs.d₁ (y σ)‖:=by
    have he:GeneralPairs.d₁ b=d • GeneralPairs.d₁ (y σ):=by
      simp only [GeneralPairs.d₁,hCenter,smul_sub,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    rw [he,norm_smul,Real.norm_of_nonneg hd.le]
  have hD2:‖GeneralPairs.d₂ b‖=d*‖GeneralPairs.d₂ (y σ)‖:=by
    have he:GeneralPairs.d₂ b=d • GeneralPairs.d₂ (y σ):=by
      simp only [GeneralPairs.d₂,hCenter,smul_sub,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    rw [he,norm_smul,Real.norm_of_nonneg hd.le]
  have hQ:‖GeneralPairs.q b‖=d*‖GeneralPairs.q (y σ)‖:=by
    have he:GeneralPairs.q b=d • GeneralPairs.q (y σ):=by
      have hPhysical (i:Fin 4):b i=d • y σ i:=by
        rw [hCenter,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
      simp only [GeneralPairs.q,GeneralPairs.m₁,GeneralPairs.m₂,hPhysical,Complex.real_smul]
      ring
    rw [he,norm_smul,Real.norm_of_nonneg hd.le]
  have hPair1:‖GeneralPairs.d₁ b‖≤2*d:=by
    rw [hD1]; exact (mul_le_mul_of_nonneg_left (hGeom σ hσ).2.1.2.le hd.le).trans_eq (by ring)
  have hPair2:‖GeneralPairs.d₂ b‖≤2*d:=by
    rw [hD2]; exact (mul_le_mul_of_nonneg_left (hGeom σ hσ).2.2.1.2.le hd.le).trans_eq (by ring)
  have hQBound:‖GeneralPairs.q b‖≤7*d*(K+σ):=by
    rw [hQ]; exact (mul_le_mul_of_nonneg_left (hGeom σ hσ).2.2.2.2.1.le hd.le).trans_eq (by ring)
  have hMid1:GeneralPairs.m₁ b-c0=GeneralPairs.q b/2:=by
    dsimp only [GeneralPairs.m₁,GeneralPairs.q,GeneralPairs.m₂,c0,SourceRigidResidual.mean,Vortex.centroid]; ring
  have hMid2:GeneralPairs.m₂ b-c0=-(GeneralPairs.q b/2):=by
    dsimp only [GeneralPairs.m₁,GeneralPairs.q,GeneralPairs.m₂,c0,SourceRigidResidual.mean,Vortex.centroid]; ring
  have hMidNorm1:‖GeneralPairs.m₁ b-c0‖=‖GeneralPairs.q b‖/2:=by
    rw [hMid1,norm_div]; norm_num only [Complex.norm_ofNat]
  have hMidNorm2:‖GeneralPairs.m₂ b-c0‖=‖GeneralPairs.q b‖/2:=by
    rw [hMid2,norm_neg,norm_div]; norm_num only [Complex.norm_ofNat]
  have hMidBound1:‖GeneralPairs.m₁ b-c0‖≤7*d*(K+σ)/2:=by rw [hMidNorm1]; exact div_le_div_of_nonneg_right hQBound (by norm_num)
  have hMidBound2:‖GeneralPairs.m₂ b-c0‖≤7*d*(K+σ)/2:=by rw [hMidNorm2]; exact div_le_div_of_nonneg_right hQBound (by norm_num)
  have hR1:Rpair/2≤1:=by linarith only [hRr,hrnmax,hapmax]
  have hCore (i:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (b i) d→μ (nPrev+1) i t x=0:=by
    have hh:=((hBounds σ hσ).2 i).2.2.2.2.2.2
    filter_upwards [hh] with x hx hn
    apply hx
    exact fun hi=>hn (Metric.closedBall_subset_closedBall (by nlinarith only [hR1,hd]) hi)
  have hBase:=HierarchySignedImpulseRemainderC1.at_time hT hq hL hδ hδmax hnN
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass (hCS (nPrev+1) hnN) (hμ (nPrev+1) hnN)
    t ht (TransportedCanonicalReference.reference T Ω t) (hcarrier t htC)
  have hVar (i:Fin 4):0≤variance (μ (nPrev+1) i t) ∧ variance (μ (nPrev+1) i t)≤d^2:=by
    have hPos:∀ᵐx∂(volume:Measure Plane),0≤μ (nPrev+1) i t x:=(hProb (nPrev+1) hnN i).2.1
    have hBound:∀ᵐx∂(volume:Measure Plane),μ (nPrev+1) i t x*‖x-b i‖^2≤μ (nPrev+1) i t x*d^2:=by
      filter_upwards [hPos,hCore i] with x hx hcx
      by_cases hin:x∈Metric.closedBall (b i) d
      · have hn:‖x-b i‖≤d:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hx
      · simp only [hcx hin,zero_mul,le_refl]
    refine ⟨integral_nonneg_of_ae (hPos.mono fun x hx=>mul_nonneg hx (sq_nonneg _)),?_⟩
    have hh:=integral_mono_ae (hBase.1 i).2.2
      ((memLp_one_iff_integrable.mp (hNow1 (nPrev+1) hnN i)).mul_const _) hBound
    simpa only [variance,b,integral_mul_const,hMass (nPrev+1) hnN i,one_mul] using hh
  have hSumVar:(∑i:Fin 4,variance (μ (nPrev+1) i t))≤4*d^2:=by
    calc
      _≤∑i:Fin 4,d^2:=Finset.sum_le_sum fun i _=>(hVar i).2
      _=4*d^2:=by simp
  have hProduct1:‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c0‖+‖GeneralPairs.d₁ b‖)≤
      2*d*(7*d*(K+σ)/2+2*d):=
    mul_le_mul hPair1 (add_le_add hMidBound1 hPair1)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  have hProduct2:‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c0‖+‖GeneralPairs.d₂ b‖)≤
      2*d*(7*d*(K+σ)/2+2*d):=
    mul_le_mul hPair2 (add_le_add hMidBound2 hPair2)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  have hClock:Γ*(t-tin)=d^2*σ:=by
    dsimp only [t,time,τ,Scales.tau,Γ,d]
    field_simp [(Scales.Gamma_pos q L (nPrev+1)).ne']
    ring
  have hCostBound:‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c0‖+‖GeneralPairs.d₁ b‖)+
      ‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c0‖+‖GeneralPairs.d₂ b‖)+
      (∑i:Fin 4,variance (μ (nPrev+1) i t))≤(14*K+12)*d^2+14*Γ*(t-tin):=by
    calc
      _≤2*d*(7*d*(K+σ)/2+2*d)+2*d*(7*d*(K+σ)/2+2*d)+4*d^2:=
        add_le_add (add_le_add hProduct1 hProduct2) hSumVar
      _=(14*K+12)*d^2+14*Γ*(t-tin):=by rw [show 14*Γ*(t-tin)=14*(Γ*(t-tin)) by ring,hClock]; ring
  have hAbsCost:‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c0‖+‖GeneralPairs.d₁ b‖)+
      ‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c0‖+‖GeneralPairs.d₂ b‖)+
      (∑i:Fin 4,variance (μ (nPrev+1) i t))≤(14*K+12)*d^2+14*Γ*t:=by
    have hh:=mul_le_mul_of_nonneg_left (sub_le_self t htin) (by positivity : 0≤14*Γ)
    exact hCostBound.trans (add_le_add le_rfl hh)
  have hRemainder:‖deriv I t-fderiv ℝ (F t) c0 (I t)‖≤
      H*Γ*((14*K+12)*d^2+14*Γ*(t-tin)):=
    hBase.2.2.trans (mul_le_mul_of_nonneg_left hCostBound (mul_nonneg hH hΓ.le))
  have hCenters (i:Fin 4):b i∈Metric.closedBall
      (TransportedCanonicalReference.reference T Ω t+(Scales.R L (nPrev+1):Plane)) (δ*Scales.R L (nPrev+1)):=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall (hNow1 (nPrev+1) hnN i)
      (hNowTop (nPrev+1) hnN i) (hProb (nPrev+1) hnN i).2.1 (hMass (nPrev+1) hnN i)
      (mul_pos hδ (Scales.R_pos L (nPrev+1))).le (hcarrier t htC (nPrev+1) hnN i)).2.2
  have hMean:c0∈Metric.closedBall
      (TransportedCanonicalReference.reference T Ω t+(Scales.R L (nPrev+1):Plane)) (2*δ*Scales.R L (nPrev+1)):=by
    apply Metric.closedBall_subset_closedBall _ (NeutralClusterVelocityTaylor.mean_mem_closedBall b hCenters)
    have hh:=mul_nonneg hδ.le (Scales.R_pos L (nPrev+1)).le
    linarith only [hh]
  have hStrength (i:Fin 4):|strength i|=1:=by fin_cases i <;> norm_num [strength]
  have hGradient:=HierarchyExteriorFiniteGradient.gradient_bound hq hL hScale hδ.le hδmax hnN strength hStrength
    (fun j i=>μ j i t) (TransportedCanonicalReference.reference T Ω t) c0
    (fun j hj i=>memLp_one_iff_integrable.mp (hNow1 j hj i))
    (fun j hj i=>(hProb j hj i).2.1) hMass (hcarrier t htC) hMean
  refine ⟨hBase.1,⟨hPair1,hPair2⟩,⟨hMidNorm1,hMidNorm2⟩,⟨hMidBound1,hMidBound2⟩,
    hVar,hSumVar,hCostBound,hAbsCost,hBase.2.1,hGradient.2.2,hRemainder,?_⟩
  calc
    _=‖(deriv I t-fderiv ℝ (F t) c0 (I t))+fderiv ℝ (F t) c0 (I t)‖:=
      congrArg norm (sub_add_cancel _ _).symm
    _≤‖deriv I t-fderiv ℝ (F t) c0 (I t)‖+‖fderiv ℝ (F t) c0 (I t)‖:=norm_add_le _ _
    _≤H*Γ*((14*K+12)*d^2+14*Γ*(t-tin))+‖fderiv ℝ (F t) c0‖*‖I t‖:=
      add_le_add hRemainder (ContinuousLinearMap.le_opNorm _ _)
    _≤H*Γ*((14*K+12)*d^2+14*Γ*(t-tin))+(64*Scales.h L^Scales.beta q)*‖I t‖:=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hGradient.2.2 (norm_nonneg _))
    _=_:=add_comm _ _

end EulerLean.Patch.HierarchyOutgoingPairImpulseRateC1

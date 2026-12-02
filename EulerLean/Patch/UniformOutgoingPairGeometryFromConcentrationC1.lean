import EulerLean.Patch.UniformOutgoingGrowthFromConcentrationBudgetC1
import EulerLean.Vortex.SourceOutgoingReferenceNorms
import EulerLean.Vortex.SourceOutgoingPairGeometryImprovementC1

/-!
# Strict actual outgoing geometry with concentration and growth retained

PDF25,41--42,80--81. SAME actual four-tag concentration gives growth,
the SAME fixed isolated reference gives its genuine norm margins, and
one late numerical error threshold improves the pair/separation stops.
The schedule is D(s)=(K+s)/4; the original gap constant remains c<=1/4.
All original pre-entry spatial guards and actual initial matching remain
honest. No desired variance/geometry law, new reference, phase or L is
supplied. This is a stopped improvement, not simultaneous nonexit.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.UniformOutgoingPairGeometryFromConcentrationHelper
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
    (_hOutgoing:∀σ∈Ioo (0:ℝ) S,
      let BN:=fun j:Fin 4=>(Scales.d q L n)⁻¹ • centroid (μ n j) (time tin (Scales.tau q L n) σ)
      (K+σ)/4≤‖Vortex.GeneralPairs.q BN‖ ∧ ap≤‖Vortex.GeneralPairs.d₁ BN‖ ∧ ‖Vortex.GeneralPairs.d₁ BN‖≤2 ∧
      ap≤‖Vortex.GeneralPairs.d₂ BN‖ ∧ ‖Vortex.GeneralPairs.d₂ BN‖≤2)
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
    (_hStopped:∀σ∈Icc (0:ℝ) S,∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centroid (μ n i) (time tin (Scales.tau q L n) σ))
        (Scales.d q L n*Rpair)→μ n i (time tin (Scales.tau q L n) σ) x=0)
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
    UniformOutgoingGrowthFromConcentrationBudgetHelper.uniform_budget hrn hap hapmax hrnmax
  refine ⟨δPair,hδP,hδP1,?_⟩
  intro Cinit hCinit
  obtain ⟨Rpair,hR,hRr,hRl,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hFactory⟩ := hAll Cinit hCinit
  refine ⟨Rpair,hR,hRr,hRl,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,?_⟩
  intro K c hK hcGap hcQuarter
  have hc1:c≤1:=hcQuarter.trans (by norm_num)
  obtain ⟨Cstar,hCstar,hGiven⟩ := hFactory K c hK hcGap hc1
  refine ⟨Cstar,hCstar,?_⟩
  intro T q L δ s ellCenter ell02 ell13 S n N hT hT1 hq hL hScale hδ hδmax hSmall
    hmargin hnN hrmax Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    hcarrier hPoint hPatch02 hPatch13 hSameRemote hlocal hsep tin htin hS hEnd hell02 hell13 hPair02 hPair13
    hMargin hOutgoing b₀ hDisk hEntry hEntry24 hEntrySupport hStopped hEta hCost
    a ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot E hEtaE hEmax hGrowthSmall
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let y:=fun σ i=>centroid (ν i) σ
  let z:=SourceArcCenteredReference.reference qrot u
  let c_:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin
  let Md:=HierarchyRemoteClockCapsC1.clockCap q L n
  let D:=fun σ:ℝ=>(K+σ)/4
  have hD:ContinuousOn D (Icc (0:ℝ) S):=by fun_prop
  have hκ (σ:ℝ) (hσ:0≤σ):0<K+σ:=by linarith only [hK,hσ]
  have hLower (σ:ℝ) (hs:σ∈Icc (0:ℝ) S):c*(K+σ)≤D σ:=by
    simpa only [D,div_eq_mul_inv,mul_comm,one_mul] using
      mul_le_mul_of_nonneg_right hcQuarter (hκ σ hs.1).le
  have hD4 (σ:ℝ) (hs:σ∈Ioo (0:ℝ) S):4≤D σ:=by
    dsimp only [D]
    linarith only [hK,hs.1]
  have hUpper (σ:ℝ) (hs:σ∈Ioo (0:ℝ) S):D σ≤(K+σ)/2:=by
    dsimp only [D]
    linarith only [hK,hs.1]
  intro hX₀ hY₀
  obtain ⟨Pa,Ba,Pb,Bb,hPa,hPb,hBounds,hMd,hMdS,hCenters,hJets,hEvAC,hEmAC,hNonneg,hGrowth⟩ :=
    hGiven hT hT1 hq hL hScale hδ hδmax hSmall hmargin hnN hrmax hflow hΩtr hΩ1 hΩTop
      μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier hPoint hPatch02 hPatch13 hSameRemote hlocal hsep
      tin htin hS hEnd hell02 hell13 hPair02 hPair13 hMargin D hD hLower hD4 hUpper hOutgoing
      b₀ hDisk hEntry hEntry24 hEntrySupport hStopped hEta hCost ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot
      E hEtaE hEmax hX₀ hY₀
  refine ⟨Pa,Ba,Pb,Bb,hPa,hPb,hBounds,hMd,hMdS,hCenters,hJets,hEvAC,hEmAC,hNonneg,hGrowth,?_⟩
  let ε:=Cstar*(E+Md*S)
  have hE0:0≤E:=(sq_nonneg (Scales.eta q L n)).trans hEtaE
  have hC0:0≤Cstar:=zero_le_one.trans hCstar
  have hε0:0≤ε:=mul_nonneg hC0 (add_nonneg hE0 (mul_nonneg hMd.le hS.le))
  intro σ hs
  have hRef:=SourceOutgoingReferenceNorms.bounds ha hK (fun t ht=>(hu t ht).2)
    (fun t ht=>(hu t ht).1) hA₀ hV₀ hU₀ hC₀ hR₀ qrot σ hs.1
  have hBound:Cstar*(E+Md*σ)≤ε:=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hMd.le)) hC0
  have hVector:‖GeneralPairs.d₁ (y σ)-GeneralPairs.d₁ (z σ)‖+
      ‖GeneralPairs.d₂ (y σ)-GeneralPairs.d₂ (z σ)‖≤ε:=((hGrowth σ hs).1).trans hBound
  have hMidpoint:‖GeneralPairs.m₁ (y σ)-d⁻¹ • c_ (time tin τ σ)-GeneralPairs.m₁ (z σ)‖+
      ‖GeneralPairs.m₂ (y σ)-d⁻¹ • c_ (time tin τ σ)-GeneralPairs.m₂ (z σ)‖≤ε*(K+σ):=by
    calc
      _≤Cstar*(E*(1+σ)+Md*(σ+σ^2)):=(hGrowth σ hs).2
      _=(Cstar*(E+Md*σ))*(1+σ):=by ring
      _≤ε*(1+σ):=mul_le_mul_of_nonneg_right hBound (by linarith only [hs.1])
      _≤ε*(K+σ):=mul_le_mul_of_nonneg_left (by linarith only [hK]) hε0
  exact (SourceOutgoingPairGeometryImprovementC1.bounds (y σ) (z σ) (d⁻¹ • c_ (time tin τ σ))
    (hκ σ hs.1) hap hapmax ⟨hε0,hGrowthSmall⟩ hRef.1 hRef.2.1 ⟨hRef.2.2.1,hRef.2.2.2⟩
    hVector hMidpoint).2

end EulerLean.Patch.UniformOutgoingPairGeometryFromConcentrationHelper

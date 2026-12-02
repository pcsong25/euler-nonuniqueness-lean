import EulerLean.Patch.UniformAllFourMomentSupportBudgetC1
import EulerLean.Patch.HierarchyOutgoingPairGrowthC1

/-!
# Actual outgoing pair growth from the same concentration estimate

PDF25,41--42,80--81. ONE common concentration witness precedes K/c;
the growth constant at V=2C follows before all scales and histories.
Actual four-tag variance and physical half-carriers discharge the
provisional variance and open cores of the genuine outgoing growth
estimate on the SAME interval. Both matching potentials are retained.
Independent initial discrepancy E, true reference and fixed rotation,
D upper bound and other provisional spatial geometry remain honest.
No current variance law, derivative law, new L or phase is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.UniformOutgoingGrowthFromConcentrationBudgetHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem uniform_budget {rn ap : ℝ} (hrn : 0<rn) (hap : 0<ap)
    (hapmax : ap≤1/2) (hrnmax : rn≤ap/64) :
    ∃ δPair>0, δPair≤1 ∧ ∀ (Cinit:ℝ),0≤Cinit →
      ∃ Rpair>0, Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃ ηPair>0, ηPair<1 ∧ ηPair<Rpair ∧ ∃ Cpair≥1,
      ∀ (K c:ℝ),16≤K→0<c→c≤1→∃Cstar≥1,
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
    (D:ℝ→ℝ) (_hD:ContinuousOn D (Icc (0:ℝ) S))
    (_hLower:∀σ∈Icc (0:ℝ) S,c*(K+σ)≤D σ)
    (_hD4:∀σ∈Ioo (0:ℝ) S,4≤D σ)
    (_hUpper:∀σ∈Ioo (0:ℝ) S,D σ≤(K+σ)/2)
    (_hOutgoing:∀σ∈Ioo (0:ℝ) S,
      let BN:=fun j:Fin 4=>(Scales.d q L n)⁻¹ • centroid (μ n j) (time tin (Scales.tau q L n) σ)
      D σ≤‖Vortex.GeneralPairs.q BN‖ ∧ ap≤‖Vortex.GeneralPairs.d₁ BN‖ ∧ ‖Vortex.GeneralPairs.d₁ BN‖≤2 ∧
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
    (E:ℝ) (_hEtaE:(Scales.eta q L n)^2≤E) (_hEmax:E≤1),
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
    ∀s∈Icc (0:ℝ) S,
      Ev s≤Cstar*(E+Md*s) ∧ Em s≤Cstar*(E*(1+s)+Md*(s+s^2)) := by
  obtain ⟨δPair,hδP,hδP1,hAll⟩ :=
    UniformAllFourMomentSupportBudgetHelper.uniform_budget hrn hap hapmax hrnmax
  refine ⟨δPair,hδP,hδP1,?_⟩
  intro Cinit hCinit
  obtain ⟨Rpair,hR,hRr,hRl,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hUse⟩ := hAll Cinit hCinit
  refine ⟨Rpair,hR,hRr,hRl,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,?_⟩
  intro K c hK hcGap hc1
  have hC0:0≤Cpair:=zero_le_one.trans hCpair
  obtain ⟨Cstar,hCstar,hGrowth⟩ := HierarchyOutgoingPairGrowthC1.exists_constant K ap c (2*Cpair)
    hK hap hapmax hcGap (mul_nonneg (by norm_num) hC0)
  refine ⟨Cstar,hCstar,?_⟩
  intro T q L δ s ellCenter ell02 ell13 S n N hT hT1 hq hL hScale hδ hδmax hSmall
    hmargin hnN hrmax Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    hcarrier hPoint hPatch02 hPatch13 hSameRemote hlocal hsep tin htin hS hEnd hell02 hell13 hPair02 hPair13
    hMargin D hD hLower hD4 hUpper hOutgoing b₀ hDisk hEntry hEntry24 hEntrySupport hStopped hEta hCost
    a ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot E hEtaE hEmax
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let η:=Scales.eta q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hZ:ContinuousOn (TransportedCanonicalReference.reference T Ω) (Icc (0:ℝ) T):=
    (TransportedCanonicalReference.bounds (q:=3)
      (M:=(eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ 3 volume).toReal)
      hT (by norm_num) hflow hΩtr hΩ1 hΩTop (by simp)).1.continuous.continuousOn
  obtain ⟨Pa,Ba,Pb,Bb,hPa,hPb,hBounds⟩ := hUse hT hT1 hq hL hScale hδ hδmax hcGap hc1 hmargin hnN hrmax
    hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    hcarrier hPoint hPatch02 hPatch13 hSameRemote hlocal hsep tin htin hS hEnd hell02 hell13 hPair02 hPair13
    hMargin (by linarith only [hK]:1≤K) D hD hLower hD4 hOutgoing b₀ hDisk hEntry hEntry24 hEntrySupport hStopped hEta hCost
  have hTime (σ:ℝ) (hs:σ∈Icc (0:ℝ) S):time tin τ σ∈Icc (0:ℝ) T:=
    ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),
      (add_le_add (le_refl tin) (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have hCenters (σ:ℝ) (hs:σ∈Icc (0:ℝ) S) (i:Fin 4):
      centroid (ν i) σ=d⁻¹ • centroid (μ n i) (time tin τ σ):=by
    have hTopNow:MemLp (μ n i (time tin τ σ)) ⊤ volume:=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN i) (hTop n hnN i) _ (hTime σ hs)).1
    exact (SourceCenteredCarrierScalingC1.properties (r:=Rpair/2) hd hTopNow
      (hcarrier _ (hTime σ hs) n hnN i)).2.2.1
  have hR1:Rpair≤1:=by linarith only [hRr,hrnmax,hapmax]
  have hCore:∀σ∈Icc (0:ℝ) S,2*(d*Rpair)≤δ*Scales.R L n:=by
    intro σ _
    exact (by nlinarith only [hR1,hd]:2*(d*Rpair)≤2*d).trans hMargin
  have hSizes:∀σ∈Ioo (0:ℝ) S,0<Rpair ∧ Rpair≤ap/8 ∧ 4≤D σ ∧ D σ≤(K+σ)/2:=
    fun σ hs=>⟨hR,by linarith only [hRl,hap],hD4 σ hs,hUpper σ hs⟩
  have hPair:∀σ∈Ioo (0:ℝ) S,
      (ap≤‖GeneralPairs.d₁ (fun i=>centroid (ν i) σ)‖ ∧ ‖GeneralPairs.d₁ (fun i=>centroid (ν i) σ)‖≤2) ∧
      (ap≤‖GeneralPairs.d₂ (fun i=>centroid (ν i) σ)‖ ∧ ‖GeneralPairs.d₂ (fun i=>centroid (ν i) σ)‖≤2) ∧
      D σ≤‖GeneralPairs.q (fun i=>centroid (ν i) σ)‖:=by
    intro σ hs
    have hY:(fun i=>centroid (ν i) σ)=(fun i=>d⁻¹ • centroid (μ n i) (time tin τ σ)):=
      funext (hCenters σ (Ioo_subset_Icc_self hs))
    rw [hY]
    have hh:=hOutgoing σ hs
    exact ⟨⟨hh.2.1,hh.2.2.1⟩,⟨hh.2.2.2.1,hh.2.2.2.2⟩,hh.1⟩
  have hOpen:∀σ∈Ioo (0:ℝ) S,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (centroid (μ n i) (time tin τ σ)) (d*Rpair)→μ n i (time tin τ σ) x=0:=by
    intro σ hs i
    filter_upwards [((hBounds σ (Ioo_subset_Icc_self hs)).2 i).2.2.2.2.2.2] with x hx
    exact fun hn=>hx (fun hin=>hn (Metric.closedBall_subset_ball
      (mul_lt_mul_of_pos_left (half_lt_self hR) hd) hin))
  have hE0:0≤E:=(sq_nonneg η).trans hEtaE
  have hBudgets:∀σ∈Ioo (0:ℝ) S,c*(K+σ)≤D σ ∧ (∑i,variance (ν i σ))≤(2*Cpair)*E:=by
    intro σ hs
    exact ⟨hLower σ (Ioo_subset_Icc_self hs),((hBounds σ (Ioo_subset_Icc_self hs)).1).trans
      (mul_le_mul_of_nonneg_left hEtaE (mul_nonneg (by norm_num) hC0))⟩
  have hG:=hGrowth hT hT1 hq hL hScale hδ hδmax hSmall hnN hS.le htin hEnd
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass (hCS n hnN) (hμ n hnN)
    hcarrier ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot (fun _=>Rpair) D hCore hSizes hPair hOpen
    E hE0 hEmax hBudgets
  intro hX₀ hY₀
  refine ⟨Pa,Ba,Pb,Bb,hPa,hPb,hBounds,?_⟩
  exact hG hX₀ ⟨add_nonneg (norm_nonneg _) (norm_nonneg _),hY₀⟩

end EulerLean.Patch.UniformOutgoingGrowthFromConcentrationBudgetHelper

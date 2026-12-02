import EulerLean.Patch.TopOutgoingInitialStage
import EulerLean.Patch.TriggeredHierarchyTopImprovementOnPrefixC1
import EulerLean.Scales.TriggeredOutgoingContinuationParameters

/-! Genuine top donor at every tested positive endpoint.
Weak whole macro and lower source-box/core monitors suffice: actual top
core/pair/q bounds are derived by stopped continuation on the SAME tags.
Top constants precede K, the given source/family and one all-later scale. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalTopTestedEndpoint
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open CorrectedEnergyStatic SourceNormalizationJetsC1 MatchedTriggeredOutgoingImpulse
open TriggeredOutgoingFullAgeImpulseHelper TriggeredFixedArcEntryImpulseHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- At physical zero, genuine balanced impulse and zero normalized offset
suffice. The elapsed arc has zero length; a top saddle-chart premise is
neither imposed nor manufactured. -/
private theorem zero_entry {q L δ C : ℝ} {k : ℕ} (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) :
    let n := k+1
    let d := d q L n
    let Γ := Gamma q L n
    let ρ := fun i => CanonicalSpatialRescaling.density d 1 (μ n i 0)
    let ω := ClusterVarianceDynamics.clusterVorticity (fun i => Γ*strength i) (μ n)
    let I := TransportMoment.centroid ω
    let ξ := (CenteredChart.axesCLM (fun i => center (ρ i))).2
    (∀ i, Integrable (fun x : Plane => μ n i 0 x • x) volume ∧
      Integrable (fun x : Plane => ρ i x • x) volume ∧ center (ρ i) = d⁻¹ • center (μ n i 0)) →
    Integrable (fun x : Plane => ω 0 x • x) volume → I 0 = 0 → ξ = 0 →
      TriggeredEntryData q L δ 0 C n n μ 0 := by
  dsimp only
  intro hMom hI hZero hξ B hq p v e he ψ hμ k' hIndex Z hCar hCore hChart
  have hkk : k'=k := by omega
  subst k'
  dsimp only
  refine ⟨⟨hI,hZero,?_⟩,?_⟩
  · intro t ht
    have : t=0 := le_antisymm ht.2 ht.1
    subst t
    exact ⟨hMom,by simp only [hZero,hξ,smul_zero],by simp only [hZero,norm_zero,mul_zero,zero_mul,le_refl],
      by simp only [hξ,norm_zero,mul_zero,zero_mul,le_refl]⟩
  · intro s hs
    have : s=0 := le_antisymm hs.2 hs.1
    subst s
    simp only [time,mul_zero,add_zero,hZero,norm_zero,zero_mul,le_refl]

/-- No startup horizon is chosen here: every tested positive physical T
with its already-proved top comparison gives the exact original stage
and full-age impulse. All old comparison outputs are retained FIRST. -/
private theorem from_comparison {q L B δ rn ap Rp Cp Cg K T Cgeometry : ℝ} {k : ℕ} {hq₀ : 1 < q}
    (hT : 0 < T) (hT1 : T ≤ 1) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hCg : 1 ≤ Cg) (hGrow : Cg*((eta q L (k+1))^2+320*h L^beta q) ≤ 1/8)
    (p : Parameters q L B (k+1)) (u : ℝ → VortexState)
    {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ : ℝ) :
    let n := k+1
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let S := T/tau q L n
    TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rp Cp Cg K T n μ Ω u (Circle.exp ψ) →
    TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rp Cp Cg K T n μ Ω u (Circle.exp ψ) ∧
    0<S ∧ Cg*((eta q L n)^2+HierarchyRemoteClockCapsC1.clockCap q L n*S) ≤ 1/8 ∧
    OutgoingStageData q L T 0 S rn ap Rp Cp Cg K ((eta q L n)^2) n n Ω μ u (Circle.exp ψ) ∧
    FullAgeImpulseData T q L δ 0 Cgeometry K 0 0 S n k Ω μ := by
  dsimp only
  intro hComp
  let n := k+1
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω := (e ψ).vorticity
  let τ := tau q L n
  let Γ := Gamma q L n
  let S := T/τ
  let I := TransportMoment.centroid (ClusterVarianceDynamics.clusterVorticity (fun i => Γ*strength i) (μ n))
  have hτ := tau_pos q L n
  have hS : 0 < S := div_pos hT hτ
  have hEnd : 0+τ*S=T := by dsimp only [S];rw [mul_div_cancel₀ _ hτ.ne',zero_add]
  obtain ⟨hF,hΩ,h1,hTop,hInit,hTr,hTags,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hPart : TriggeredHierarchyInitialData.initial q L B p (u 0) ψ =ᵐ[volume]
      HierarchyVelocitySplitting.density q L n strength μ₀ := Eventually.of_forall (congrFun hInit)
  have hNow (j : ℕ) (hj : j ≤ n) (i : Fin 4) :=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hTags j hj i).2.2.2.2.2 hT1
  have hNorm := HierarchySignedImpulseNormalizationC1.at_time zero_lt_one (m:=n) (N:=n) le_rfl
    hF hΩ h1 hTop μ μ₀ (fun j _ i => hTr j i) hPart (fun j hj i => (hTags j hj i).1)
    (fun j hj i => (hTags j hj i).2.1) (fun i => (hTags n le_rfl i).2.2.2.2.1)
    (fun i => (hTags n le_rfl i).2.2.2.2.2) 0 ⟨le_rfl,zero_le_one⟩
  have hInitial := TriggeredHierarchyFiniteTagDataC1.initial_impulse p (u 0) he ψ n le_rfl
  have hZero : I 0 = 0 := hInitial.2.2
  have hξ := hNorm.2.2.2.2.1
  rw [show TransportMoment.centroid _ 0 = (0:Plane) from hZero,smul_zero] at hξ
  have hEntry : TriggeredEntryData q L δ 0 (max 52 (12*Cgeometry^2+4)) n n μ 0 :=
    zero_entry μ hNorm.1 hInitial.2.1 hZero hξ
  have hClock := HierarchyRemoteClockCapsC1.stage_duration (q:=q) (L:=L) (n:=n)
    (tin:=0) le_rfl hS.le hEnd.le hT1
  have hBudget := (mul_le_mul_of_nonneg_left (add_le_add (le_refl ((eta q L n)^2)) hClock.2.1)
    (zero_le_one.trans hCg)).trans hGrow
  refine ⟨hComp,hS,hBudget,OutgoingStageRestriction.of_top hComp,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hRate,hGrowth,_⟩ := hComp
  have hDynamics := HierarchySignedImpulseDynamicsC1.at_index hT (m:=n) (N:=n) le_rfl
    (hF.restrict hT.le hT1) (hΩ.restrict hT1) h1 hTop μ μ₀ (fun j _ i => (hTr j i).restrict hT1)
    hPart (fun j hj i => (hTags j hj i).1) (fun j hj i => (hTags j hj i).2.1)
    (fun i => (hTags n le_rfl i).2.2.2.2.1) (hNow n le_rfl)
  dsimp only [FullAgeImpulseData]
  rw [show time 0 (tau q L (k+1)) 0 = 0 by simp [time]]
  refine ⟨hEntry,fun v hv ht => hRate k rfl v hv ht,⟨hDynamics,fun v hv => hGrowth k rfl v hv⟩,?_⟩
  intro v hv
  let t := τ*v
  let H := 256*h L^beta q*R L k^(nu q-3)
  let C := fullAgeConstant Cgeometry K
  have ht : 0 ≤ t := mul_nonneg hτ.le hv.1
  have ht1 : t ≤ 1 := (mul_le_mul_of_nonneg_left hv.2 hτ.le).trans (by simpa only [zero_add] using hEnd.le.trans hT1)
  have hPow : 0 ≤ h L^beta q := (Real.rpow_pos_of_pos (h_pos L) _).le
  have hPow1 : h L^beta q ≤ 1 := by
    rw [Scales.h,←Real.exp_mul,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (L_pos_of_log_eight_le hL).le) (beta_pos hq).le
  have hH : 0 ≤ H := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤256) hPow)
    (Real.rpow_nonneg (R_pos L k).le _)
  have hΓ : 0 ≤ Γ := (Gamma_pos q L n).le
  have hAC : 14*K+12 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h7 : 7 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 7).trans h7
  have hStage := hGrowth k rfl v hv
  change ‖I (0+t)‖ ≤ (‖I 0‖+H*Γ*((14*K+12)*(d q L n)^2*t+7*Γ*t^2))*Real.exp ((64*h L^beta q)*t) at hStage
  rw [hZero,norm_zero,zero_add,zero_add] at hStage
  have hCost : (14*K+12)*(d q L n)^2*t+7*Γ*t^2 ≤ C*((d q L n)^2*t+Γ*t^2) := by
    rw [mul_add]
    simp only [mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hAC (mul_nonneg (sq_nonneg _) ht))
      (mul_le_mul_of_nonneg_right h7 (mul_nonneg hΓ (sq_nonneg t)))
  have hExp : Real.exp ((64*h L^beta q)*t) ≤ Real.exp 64 := by
    apply Real.exp_le_exp.mpr
    have hh := (mul_le_mul_of_nonneg_left ht1 hPow).trans (by simpa only [mul_one] using hPow1)
    linarith only [hh]
  have hBound := hStage.trans (mul_le_mul (mul_le_mul_of_nonneg_left hCost (mul_nonneg hH hΓ)) hExp
    (Real.exp_pos _).le (by positivity : 0 ≤ H*Γ*(C*((d q L n)^2*t+Γ*t^2))))
  simpa only [time,zero_add] using hBound.trans_eq (by ring)


/-- One fixed TOP constant choice for ANY original angular family.
Actual outgoing pair/q guards are derived on every tested slab from the
weak raw macro and lower source-box/core stops. These top
constants need not equal distinct ordinary-donor constants. -/
theorem exists_constants {rn ap:ℝ} (hrn:0<rn) (hap:0<ap)
    (hapmax:ap≤1/2) (hrnmax:rn≤ap/64):
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∀K:ℝ,16≤K→∃Cstar≥1,
      ∀{q L B δ a:ℝ} {N:ℕ} {hq0:1<q},
      3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→
      0<δ→δ≤1/64→136*Scales.h L^Scales.beta q<δ→
      Scales.eta q L N<ηPair→
      Scales.OutgoingPairConcentrationCostSmall.cost q L ap (ap/2) K≤δPair→
      Cstar*((Scales.eta q L N)^2+320*Scales.h L^Scales.beta q)≤1/8→
      (136*Scales.h L^Scales.beta q+((25/8:ℝ)*K+2)*(Scales.d q L N/Scales.R L N)+
        (25/8:ℝ)*((Scales.d q L N/Scales.tau q L N)/Scales.R L N)≤δ/2)→
      a<0→∀u:ℝ→VortexState,
      (∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)→
      Intrinsic.A (u 0).1 (u 0).2=1→ActualSaddle.V (u 0).1 (u 0).2=0→
      0<ActualSaddle.U (u 0).1 (u 0).2→0<Intrinsic.C (u 0).1 (u 0).2→
      Intrinsic.R (u 0).1 (u 0).2=8*K^2→OutgoingAsymptotics.outDirection u=1→
      ∀p:Parameters q L B N,
      ∀{e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e→∀ψ T:ℝ,0<T→T≤1→
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
      let Z:=TransportedCanonicalReference.reference 1 Ω
      let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (ClusterCorrectedTransport.centers (μ k))
      let macroRadius:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F
        (fun _ t=>Z t+(Scales.R L k:Plane))
      let axes:=fun k t=>CenteredChart.axesCLM (fun j=>center
        (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))
      (∀t∈Icc (0:ℝ) T,∀k≤N,macroRadius k t≤δ*Scales.R L k)→
      (∀t∈Icc (0:ℝ) T,∀k<N,
        axes k t∈SourceQuietChartClosure.sourceBox ∧ core k t≤Scales.d q L k*(rn/2))→
      (∀t∈Icc (0:ℝ) T,
        TransportedCanonicalReference.reference T Ω t=Z t ∧
        CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0 t=
          CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0 t) ∧
      (let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L N*strength i) (fun i=>μ N i 0);
        Integrable (fun x:Plane=>ω x •x) volume ∧ (∫x:Plane,ω x •x)=0) ∧
      TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ) ∧
      TriggeredHierarchyTopImprovementOnPrefixC1.StrictData q L δ ap Rpair Cstar K T N μ μ0 Ω ∧
      (∀t∈Icc (0:ℝ) T,∀i j:Fin 4,i≠j→(ap/2)*Scales.d q L N<‖center (μ N i t)-center (μ N j t)‖) ∧
      ∀ k:ℕ,N=k+1→∀ Cgeometry:ℝ,
        0<T/Scales.tau q L N ∧
        Cstar*((Scales.eta q L N)^2+HierarchyRemoteClockCapsC1.clockCap q L N*(T/Scales.tau q L N))≤1/8 ∧
        OutgoingStageData q L T 0 (T/Scales.tau q L N) rn ap Rpair Cpair Cstar K ((Scales.eta q L N)^2) N N Ω μ u (Circle.exp ψ) ∧
        FullAgeImpulseData T q L δ 0 Cgeometry K 0 0 (T/Scales.tau q L N) N k Ω μ:=by
  obtain ⟨Rpair,hR,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hFactory⟩:=
    TriggeredHierarchyTopImprovementOnPrefixC1.exists_constants hrn hap hapmax hrnmax
  refine ⟨Rpair,hR,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,?_⟩
  intro K hK
  obtain ⟨Cstar,hCstar,hRun⟩:=hFactory K hK
  refine ⟨Cstar,hCstar,?_⟩
  intro q L B δ a N hq0 hq hL hScale hδ hδmax hSmall hEta hCost hGrow hMacroSmall
    ha u hu hA hV hU hC hR0 hDir p e he ψ T hT hT1
  dsimp only
  intro hMacro hLower
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω:=(e ψ).vorticity
  let d:=Scales.d q L N
  let τ:=Scales.tau q L N
  let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let core:=SourceSupportRadiusContinuity.rawRadius (μ₀ N) F (ClusterCorrectedTransport.centers (μ N))
  let y:=fun t i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t))
  let f₁:=fun t=>‖GeneralPairs.d₁ (y t)‖
  let f₂:=fun t=>‖GeneralPairs.d₂ (y t)‖
  let g:=fun t=>‖GeneralPairs.q (y t)‖-(K+t/τ)/4
  let Good:Set ℝ:= (fun t=>(core t,f₁ t,f₂ t,g t)) ⁻¹' (Iic (d*Rpair) ×ˢ (Icc ap 2 ×ˢ (Icc ap 2 ×ˢ Ici 0)))
  have hτ:=Scales.tau_pos q L N
  have hRunAt (H:ℝ)(hH:0<H)(hHT:H≤T)(hGood:Icc (0:ℝ) H⊆Good):
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      (∀t∈Icc (0:ℝ) H,
        TransportedCanonicalReference.reference H Ω t=TransportedCanonicalReference.reference 1 Ω t ∧
        CanonicalClusterExteriorReferenceC1.reference H Ω (Gamma q L N) (μ N) 0 t=
          CanonicalClusterExteriorReferenceC1.reference 1 Ω (Gamma q L N) (μ N) 0 t) ∧
      (let ω:=ClusterEnergy.vorticity (fun i=>Gamma q L N*strength i) (fun i=>μ N i 0);
        Integrable (fun x:Plane=>ω x •x) volume ∧ (∫x:Plane,ω x •x)=0) ∧
      TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K H N μ Ω u (Circle.exp ψ) ∧
      TriggeredHierarchyTopImprovementOnPrefixC1.StrictData q L δ ap Rpair Cstar K H N μ μ₀ Ω:=by
    apply hRun hq hL hScale hδ hδmax hSmall hEta hCost hGrow hMacroSmall
      ha u hu hA hV hU hC hR0 hDir p he ψ H hH (hHT.trans hT1)
    · exact fun t ht=>hMacro t ⟨ht.1,ht.2.trans hHT⟩
    · exact fun t ht=>hLower t ⟨ht.1,ht.2.trans hHT⟩
    · intro t ht
      have hh:=hGood ht
      exact ⟨hh.1,hh.2.1.1,hh.2.1.2,hh.2.2.1.1,hh.2.2.1.2,sub_nonneg.mp hh.2.2.2⟩
  obtain ⟨hF,hΩ,h1,hTop,_,hTr,hTags,_⟩:=TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hReg:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L N) hF hΩ h1 hTop
    (μ N) (μ₀ N) (hTr N) (fun i=>(hTags N le_rfl i).1) (fun i=>(hTags N le_rfl i).2.1)
    (fun i=>(hTags N le_rfl i).2.2.1) (fun i=>(hTags N le_rfl i).2.2.2.1)
    (fun i=>(hTags N le_rfl i).2.2.2.2.1) (fun i=>(hTags N le_rfl i).2.2.2.2.2) (Scales.R L N:Plane)
  obtain ⟨_,_,hCoreC,_,hCI,_,_,_,hMom,hY,_,_,_,_⟩:=hReg
  have hCoreCt:ContinuousOn core (Icc (0:ℝ) T):=hCoreC.mono (Icc_subset_Icc_right hT1)
  have hPointC (i:Fin 4):ContinuousOn (fun t=>y t i) (Icc (0:ℝ) T):=
    ((continuous_apply i).comp_continuousOn hY).mono (Icc_subset_Icc_right hT1)
  have hf₁:ContinuousOn f₁ (Icc (0:ℝ) T):=((hPointC 0).sub (hPointC 2)).norm
  have hf₂:ContinuousOn f₂ (Icc (0:ℝ) T):=((hPointC 1).sub (hPointC 3)).norm
  have hg:ContinuousOn g (Icc (0:ℝ) T):=by
    have hqC:ContinuousOn (fun t=>GeneralPairs.q (y t)) (Icc (0:ℝ) T):=
      (((hPointC 0).add (hPointC 2)).div_const 2).sub (((hPointC 1).add (hPointC 3)).div_const 2)
    exact hqC.norm.sub (by fun_prop)
  obtain ⟨t₀,ht₀,_,_,_,_,hStart⟩:=TriggeredHierarchyTopSeparatedPrefixC1.exists_prefix ha hK hap
    (by linarith only [hapmax]) hCpair (hEta.trans hηPR) u (fun t ht=>(hu t ht).2)
    (fun t ht=>(hu t ht).1) hA hV hU hC hR0 p he ψ
  have hInitial:=hStart 0 ⟨le_rfl,ht₀.le⟩
  have hStrict0:core 0<d*Rpair ∧ f₁ 0∈Ioo ap 2 ∧ f₂ 0∈Ioo ap 2 ∧ 0<g 0:=
    ⟨hInitial.2.1,hInitial.2.2.2.1,hInitial.2.2.2.2.1,sub_pos.mpr hInitial.2.2.2.2.2.1⟩
  have hClosed:IsClosed (Good∩Icc (0:ℝ) T):=by
    let F:=fun t=>(core t,f₁ t,f₂ t,g t)
    have hc:ContinuousOn F (Icc (0:ℝ) T):=hCoreCt.prodMk (hf₁.prodMk (hf₂.prodMk hg))
    simpa only [Good,F,inter_comm] using
      hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic.prod (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Ici)))
  have hNear (t:ℝ)(ht:t∈Icc (0:ℝ) T)(hs:core t<d*Rpair ∧ f₁ t∈Ioo ap 2 ∧ f₂ t∈Ioo ap 2 ∧ 0<g t):
      Good∈𝓝[Icc (0:ℝ) T] t:=by
    have h0:=(hCoreCt t ht).eventually (gt_mem_nhds hs.1)
    have h1:=(hf₁ t ht).eventually (isOpen_Ioo.mem_nhds hs.2.1)
    have h2:=(hf₂ t ht).eventually (isOpen_Ioo.mem_nhds hs.2.2.1)
    have h3:=(hg t ht).eventually (lt_mem_nhds hs.2.2.2)
    filter_upwards [h0,h1,h2,h3] with s h0 h1 h2 h3
    exact ⟨h0.le,⟨h1.1.le,h1.2.le⟩,⟨h2.1.le,h2.2.le⟩,h3.le⟩
  have hAll:Icc (0:ℝ) T⊆Good:=hClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    ⟨hStrict0.1.le,⟨hStrict0.2.1.1.le,hStrict0.2.1.2.le⟩,⟨hStrict0.2.2.1.1.le,hStrict0.2.2.1.2.le⟩,hStrict0.2.2.2.le⟩
    (fun t ht hPast=>by
      have hStrict:core t<d*Rpair ∧ f₁ t∈Ioo ap 2 ∧ f₂ t∈Ioo ap 2 ∧ 0<g t:=by
        by_cases ht0:t=0
        · simpa only [ht0] using hStrict0
        · have hh:=((hRunAt t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) ht.2.le hPast).2.2.2) t ⟨ht.1,le_rfl⟩
          exact ⟨hh.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,sub_pos.mpr hh.2.2.2.2.2.2.1⟩
      have hh:=hNear t (Ico_subset_Icc_self ht) hStrict
      have hi:Ioc t T⊆Icc (0:ℝ) T:=fun s hs=>⟨ht.1.trans hs.1.le,hs.2⟩
      rw [←nhdsWithin_Ioc_eq_nhdsGT ht.2]
      exact (nhdsWithin_mono t hi) hh)
  obtain ⟨hRefs,hZero,hComparison,hStrict⟩:=hRunAt T hT le_rfl hAll
  have hRawGap (t:ℝ)(ht:t∈Icc (0:ℝ) T)(i j:Fin 4)(hij:i≠j):
      (ap/2)*Scales.d q L N<‖center (μ N i t)-center (μ N j t)‖:=by
    have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hT1⟩
    have hSt:=hStrict t ht
    have hLocal:= (hCI t ht1 (d*Rpair) (mul_nonneg (Scales.d_pos q L N).le hR.le)).mp hSt.2.2.1.le
    have hD:4≤(K+t/τ)/4:=by have hh:=div_nonneg ht.1 hτ.le;linarith only [hK,hh]
    have hID:(fun l:Fin 4=>d⁻¹ •(TransportMoment.centroid (μ N l) t-(0:Plane)))=y t:=by
      funext l
      simpa only [y,d,sub_zero,TransportMoment.centroid,CorrectedEnergyStatic.center,ClusterCorrectedTransport.centers] using (hMom t ht1 l).2.2.symm
    have hG:=SourceOutgoingQueryGapsC1.at_time (Scales.d_pos q L N) hD hap hapmax hR.le
      (by linarith only [hRap,hap] : Rpair≤ap/8) hF (μ N) (μ₀ N) (hTr N)
      (fun l=>(hTags N le_rfl l).2.1) t ht1 0 hLocal (by
        dsimp only
        rw [hID]
        exact ⟨hSt.2.2.2.2.2.2.1.le,hSt.2.2.2.2.1.1.le,hSt.2.2.2.2.1.2.le,
          hSt.2.2.2.2.2.1.1.le,hSt.2.2.2.2.2.1.2.le⟩)
    exact (mul_lt_mul_of_pos_right (half_lt_self hap) (Scales.d_pos q L N)).trans_le (hG.2.1 i j hij)
  refine ⟨hRefs,hZero,hComparison,hStrict,hRawGap,?_⟩
  intro k hk Cgeometry
  subst N
  exact (from_comparison (Cgeometry:=Cgeometry) hT hT1 hq hL hCstar hGrow p u he ψ hComparison).2


/-- All numerical requirements hold after ONE scale threshold, before
EVERY cutoff, original family, angle and tested physical endpoint. K may
exceed any preassigned lower bound; top constants are chosen separately
from ordinary donors, without identifying existential witnesses. -/
theorem exists_threshold {q δ rn ap:ℝ} (hq:3≤q)(hδ:0<δ)(hδmax:δ≤1/64)
    (hrn:0<rn)(hap:0<ap)(hapmax:ap≤1/2)(hrnmax:rn≤ap/64)(B Kmin:ℝ):
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤ap/64 ∧ ∃Cpair≥1,∃K₀≥max 16 Kmin,
    ∀K≥K₀,∃Cstar≥1,∀a<0,∀(u:ℝ→VortexState)(C₀:ℝ),
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u→
      ∀Lbase:ℝ,∃L₀≥Lbase,∀L≥L₀,Real.log 8≤L ∧
      ∀{N:ℕ}{hq0:1<q}(p:Parameters q L B N)
        {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e→∀ψ T:ℝ,0<T→T≤1→
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
      let Z:=TransportedCanonicalReference.reference 1 Ω
      let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (ClusterCorrectedTransport.centers (μ k))
      let macroRadius:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (fun _ t=>Z t+(Scales.R L k:Plane))
      let axes:=fun k t=>CenteredChart.axesCLM (fun j=>center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))
      (∀t∈Icc (0:ℝ) T,∀k≤N,macroRadius k t≤δ*Scales.R L k)→
      (∀t∈Icc (0:ℝ) T,∀k<N,axes k t∈SourceQuietChartClosure.sourceBox ∧ core k t≤Scales.d q L k*(rn/2))→
      (∀t∈Icc (0:ℝ) T,
        TransportedCanonicalReference.reference T Ω t=Z t ∧
        CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0 t=
          CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0 t) ∧
      (let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L N*strength i) (fun i=>μ N i 0);
        Integrable (fun x:Plane=>ω x •x) volume ∧ (∫x:Plane,ω x •x)=0) ∧
      TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ) ∧
      TriggeredHierarchyTopImprovementOnPrefixC1.StrictData q L δ ap Rpair Cstar K T N μ μ0 Ω ∧
      (∀t∈Icc (0:ℝ) T,∀i j:Fin 4,i≠j→(ap/2)*Scales.d q L N<‖center (μ N i t)-center (μ N j t)‖) ∧
      ∀ k:ℕ,N=k+1→∀ Cgeometry:ℝ,
        0<T/Scales.tau q L N ∧
        Cstar*((Scales.eta q L N)^2+HierarchyRemoteClockCapsC1.clockCap q L N*(T/Scales.tau q L N))≤1/8 ∧
        OutgoingStageData q L T 0 (T/Scales.tau q L N) rn ap Rpair Cpair Cstar K ((Scales.eta q L N)^2) N N Ω μ u (Circle.exp ψ) ∧
        FullAgeImpulseData T q L δ 0 Cgeometry K 0 0 (T/Scales.tau q L N) N k Ω μ:=by
  obtain ⟨Rpair,hR,hRrn,hRap,δPair,hδP,_,ηPair,hηP,_,_,Cpair,hCpair,hFactory⟩:=
    exists_constants hrn hap hapmax hrnmax
  obtain ⟨K₀,hK₀,hNum⟩:=TriggeredOutgoingContinuationParameters.exists_threshold
    hq hap (half_pos hap) hδP hδ hηP hrn B Kmin
  refine ⟨Rpair,hR,hRrn,by linarith only [hRap],Cpair,hCpair,K₀,hK₀,?_⟩
  intro K hKK
  have hK:16≤K:=(le_max_left 16 Kmin).trans (hK₀.trans hKK)
  obtain ⟨Cstar,hCstar,hRun⟩:=hFactory K hK
  refine ⟨Cstar,hCstar,?_⟩
  intro a ha u C₀ hSource Lbase
  obtain ⟨L₀,hL₀,_,hLater⟩:=hNum K hKK (u 0) Cstar hCstar Lbase
  refine ⟨L₀,hL₀,?_⟩
  intro L hL₀L
  obtain ⟨hInit,_,hMacro,_⟩:=hLater L hL₀L
  obtain ⟨hL,hScale,_,hEta,_,hSmall,hCost,hGrow⟩:=hInit
  refine ⟨hL,?_⟩
  intro N hq0 p e he ψ T hT hT1
  obtain ⟨hu,hA,hV,hU,hC,hR0,hDir,_,_⟩:=hSource
  exact hRun hq hL hScale hδ hδmax hSmall (hEta N).2.1 hCost.le (hGrow N) (hMacro N)
    ha u hu hA hV hU hC hR0 hDir p he ψ T hT hT1

end EulerLean.Patch.OriginalTopTestedEndpoint

import EulerLean.Patch.OriginalMixedTopOutgoing
import EulerLean.Patch.PresectionDonorCoverage

/-! One fixed section K and one original physical endpoint supply every
past top-donor query, including zero. No measured witness is reselected. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalMixedTopPastCoverage
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 PresectionReceiverTail PresectionDonorCoverage
open TriggeredOutgoingFullAgeImpulseHelper MatchedTriggeredOutgoingImpulse
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- The entire original mixed-top result is retained as an output. -/
def TopData (q L δ rn ap Rpair Cpair Cstar K T ψ : ℝ) (N:ℕ)
    (Ω:ℝ→Plane→ℝ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:ℕ→Fin 4→Plane→ℝ)
    (u:ℝ→VortexState) : Prop :=
    let Z := TransportedCanonicalReference.reference 1 Ω;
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
        FullAgeImpulseData T q L δ 0 Cgeometry K 0 0 (T/Scales.tau q L N) N k Ω μ

/-- Reuse one actual outgoing packet, including at the zero query. -/
private theorem past_of_top {q L δ rn ap Rpair Cpair Cstar K T ψ : ℝ} {N:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ} {μ0:ℕ→Fin 4→Plane→ℝ}
    {u:ℝ→VortexState} (hT:T≤1) (hRp:Rpair≤2)
    (h:TopData q L δ rn ap Rpair Cpair Cstar K T ψ N Ω μ μ0 u) :
    ∀k:ℕ,N=k+1→∀Ccover≥(0:ℝ),∀H≤T,
      ThroughHorizon q L δ Ccover K H N k Ω μ := by
  intro k hk Ccover hC H hHT
  obtain ⟨hS,hBudget,hStage,hFull⟩ := h.2.2.2.2.2 k hk 0
  let τ := tau q L N
  have hτ := tau_pos q L N
  have hEnd : (0:ℝ)+τ*(T/τ)=T := by rw [mul_div_cancel₀ _ hτ.ne',zero_add]
  subst N
  refine Or.inr ⟨T,0,0,T/tau q L (k+1),(eta q L (k+1))^2,rn,ap,Rpair,Cpair,Cstar,
    0,0,u,Circle.exp ψ,?_⟩
  simp only [time,mul_zero,add_zero,zero_add]
  exact ⟨hT,le_rfl,le_rfl,hRp,le_rfl,hC,by simpa only [zero_add] using hEnd.le,
    by simpa only [zero_add] using hHT.trans_eq hEnd.symm,
    (by intro hz;linarith only [hz]),hStage,hFull⟩


/-- Ordinary stopped geometry remains explicit and is evaluated on the
same original tags at every tested endpoint. -/
def OnFamily (q L B δ rn ap Rpair Cpair Cstar K:ℝ) (N:ℕ) {hq0:1<q}
    (p:Parameters q L B N) (u:ℝ→VortexState)
    (e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)) : Prop :=
    ∀ψ T:ℝ,0<T→T≤1→
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let μ0 := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
    let Z := TransportedCanonicalReference.reference 1 Ω
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ0 j) F (ClusterCorrectedTransport.centers (μ j))
    (∀t∈Icc (0:ℝ) T,∀j≤N,SourceSupportRadiusContinuity.rawRadius (μ0 j) F
      (fun _ t=>Z t+(R L j:Plane)) t≤δ*R L j) →
    (∀t∈Icc (0:ℝ) T,∀j<N,OriginalStageSeparation.StageBounds q L rn ap j (μ j) (core j t) t) →
    TopData q L δ rn ap Rpair Cpair Cstar K T ψ N Ω μ μ0 u ∧
    (∀k:ℕ,N=k+1→∀Ccover≥(0:ℝ),∀H≤T,ThroughHorizon q L δ Ccover K H N k Ω μ) ∧
    ∀k:ℕ,N=k+1→∀Ccover≥(0:ℝ),∀H≤T,∀t∈Icc (0:ℝ) H,
      core N t<d q L N*Rpair ∧
      SourceSupportRadiusContinuity.rawRadius (μ0 N) F (fun _ z=>Z z+(R L N:Plane)) t<δ*R L N ∧
      (∀i j:Fin 4,i≠j→(ap/2)*d q L N<‖center (μ N i t)-center (μ N j t)‖) ∧
      (CompactThrough q L Ccover t (k+1) μ ∨ OutgoingAt q L δ Ccover K t N k Ω μ)

private def Factory (rn ap Rpair δPair ηPair Cpair Cstar K : ℝ) : Prop :=
      ∀{q L B δ a:ℝ} {N:ℕ} {hq0:1<q},
      3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→
      0<δ→δ≤1/64→136*Scales.h L^Scales.beta q<δ→
      Scales.eta q L N<ηPair→
      Scales.OutgoingPairConcentrationCostSmall.cost q L ap (ap/4) K≤δPair→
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
      let _axes:=fun k t=>CenteredChart.axesCLM (fun j=>center
        (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))
      (∀t∈Icc (0:ℝ) T,∀k≤N,macroRadius k t≤δ*Scales.R L k)→
      (∀t∈Icc (0:ℝ) T,∀k<N,
        OriginalStageSeparation.StageBounds q L rn ap k (μ k) (core k t) t)→
      TopData q L δ rn ap Rpair Cpair Cstar K T ψ N Ω μ μ0 u

private def Numeric (q L δ ap K δPair ηPair Cstar : ℝ) : Prop :=
  Real.log 8≤L ∧ Real.log 2≤3*alpha q*L ∧ 136*h L^beta q<δ ∧
  (∀n:ℕ,eta q L n<ηPair) ∧ OutgoingPairConcentrationCostSmall.cost q L ap (ap/4) K≤δPair ∧
  (∀n:ℕ,Cstar*((eta q L n)^2+320*h L^beta q)≤1/8) ∧
  ∀n:ℕ,136*h L^beta q+((25/8:ℝ)*K+2)*(d q L n/R L n)+
    (25/8:ℝ)*((d q L n/tau q L n)/R L n)≤δ/2

private theorem of_priced_factory {q δ rn ap B K Rpair δPair ηPair Cpair Cstar:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hRp:Rpair≤2)
    (hRun:Factory rn ap Rpair δPair ηPair Cpair Cstar K)
    (hPrice:∀_v:VortexState,∀Lbase:ℝ,∃L0≥Lbase,∀L≥L0,Numeric q L δ ap K δPair ηPair Cstar) :
    ∀a<0,∀(u:ℝ→VortexState)(C0:ℝ),
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C0 u →
      ∀Lbase:ℝ,∃L0≥Lbase,∀L≥L0,Real.log 8≤L ∧
      ∀{N:ℕ}{hq0:1<q}(p:Parameters q L B N)
        {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e →
      OnFamily q L B δ rn ap Rpair Cpair Cstar K N p u e := by
  intro a ha u C0 hSource Lbase
  obtain ⟨L0,hL0,hLater⟩ := hPrice (u 0) Lbase
  refine ⟨L0,hL0,?_⟩
  intro L hLL
  obtain ⟨hL,hScale,hSmall,hEta,hCost,hGrowth,hMacro⟩ := hLater L hLL
  refine ⟨hL,?_⟩
  intro N hq0 p e he ψ T hT hT1
  dsimp only
  intro hM hLower
  obtain ⟨hu,hA,hV,hU,hC,hR,hDir,_,_⟩ := hSource
  have hh := hRun hq hL hScale hδ hδmax hSmall (hEta N) hCost (hGrowth N) (hMacro N)
    ha u hu hA hV hU hC hR hDir p he ψ T hT hT1 hM hLower
  have hPast := past_of_top hT1 hRp hh
  refine ⟨hh,hPast,?_⟩
  intro k hk Ccover hCv H hHT t ht
  have htT:t∈Icc (0:ℝ) T:=⟨ht.1,ht.2.trans hHT⟩
  have hs:=hh.2.2.2.1 t htT
  exact ⟨hs.2.2.1,hs.2.2.2.1,hh.2.2.2.2.1 t htT,
    PresectionDonorCoverage.query (hPast k hk Ccover hCv H hHT) ht⟩

private theorem radius_le_two {r rn ap:ℝ} (hR:r<3*rn/4) (hrn:rn≤ap/64) (hap:ap≤1/2) : r≤2 := by
  linarith only [hR,hrn,hap]

/-- The exact witnessed low threshold is paid at this GIVEN K. No new
section chooser or source-family selection occurs in this wrapper. -/
theorem exists_scale {q δ rn ap B K:ℝ} (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (hKfloor:(MixedTopOutgoingParameters.exists_threshold hq hrn hap hapmax hrnmax hδ B 16).choose≤K) :
    let f := HierarchyOutgoingPairGroupedCostC1.exists_constants hrn hap hapmax hrnmax
      (by norm_num : (0:ℝ)≤2)
    let Rpair := f.choose
    let Cpair := f.choose_spec.2.2.2.choose_spec.2.2.choose_spec.2.2.2.choose
    ∃Cstar≥(1:ℝ),∀a<0,∀(u:ℝ→VortexState)(C0:ℝ),
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C0 u →
      ∀Lbase:ℝ,∃L0≥Lbase,∀L≥L0,Real.log 8≤L ∧
      ∀{N:ℕ}{hq0:1<q}(p:Parameters q L B N)
        {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e →
      OnFamily q L B δ rn ap Rpair Cpair Cstar K N p u e := by
  let f := HierarchyOutgoingPairGroupedCostC1.exists_constants hrn hap hapmax hrnmax
    (by norm_num : (0:ℝ)≤2)
  have hNum := (MixedTopOutgoingParameters.exists_threshold hq hrn hap hapmax hrnmax hδ B 16).choose_spec
  have hK:16≤K := (le_max_left 16 16).trans (hNum.1.trans hKfloor)
  obtain ⟨Cstar,hCstar,hRun⟩ := OriginalMixedTopOutgoing.on_tests hrn hap hapmax hrnmax K hK
  have hRp : f.choose≤2 := radius_le_two f.choose_spec.2.1 hrnmax hapmax
  refine ⟨Cstar,hCstar,of_priced_factory hq hδ hδmax hRp hRun ?_⟩
  intro v Lbase
  obtain ⟨L0,hL0,_,hLater⟩ := hNum.2 K hKfloor v Cstar hCstar Lbase
  refine ⟨L0,hL0,?_⟩
  intro L hLL
  obtain ⟨hInit,_,hMacro,_⟩ := hLater L hLL
  obtain ⟨hL,hScale,_,hEta,_,hSmall,hCost,hGrowth⟩ := hInit
  exact ⟨hL,hScale,hSmall,fun n=>(hEta n).2.1,hCost.le,hGrowth,hMacro⟩

end EulerLean.Patch.OriginalMixedTopPastCoverage

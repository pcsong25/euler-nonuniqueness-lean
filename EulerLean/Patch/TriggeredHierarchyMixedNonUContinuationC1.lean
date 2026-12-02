import EulerLean.Patch.TriggeredHierarchyLowerImprovementOnPrefixC1
import EulerLean.Patch.TriggeredHierarchyTopImprovementOnPrefixC1
import EulerLean.Scales.TriggeredOutgoingContinuationParameters
import EulerLean.Patch.TriggeredHierarchyCommonMacroPrefixC1
import EulerLean.Patch.TriggeredHierarchyInitialNonUPrefixC1
import EulerLean.Patch.TriggeredHierarchyTopSeparatedPrefixC1
import Mathlib.Topology.Order.IntermediateValue

/-!
# Actual mixed non-U continuation of the original triggered history

Printed33--35,41--44,69. Distinct lower and pair constants precede K,
the fixed orbit, growth constant and ONE L. A genuine closed product of
actual monitors is strictly improved on every weak-safe prefix. The
primary closed-time induction removes all non-U stops; the intentional
lower-U shooting-box bound remains the sole time-dependent guard input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyMixedNonUContinuationC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic Vortex
open ConfigurationField SourceNormalizationJetsC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- Literal strict actual monitors, used ONLY as an output. -/
def ContinuationData (q L δ rn C ap Rpair K H:ℝ) (N:ℕ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:ℕ→Fin 4→Plane→ℝ) (Ω:ℝ→Plane→ℝ):Prop:=
  let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let Z:=TransportedCanonicalReference.reference 1 Ω
  let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ k))
  let macroRadius:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F
    (fun _ t=>Z t+(Scales.R L k:Plane))
  let y:=fun k t i=>center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k i t))
  ∀t∈Icc (0:ℝ) H,
    (∀k≤N,macroRadius k t<δ*Scales.R L k) ∧
    (∀k<N,CenteredChart.axesCLM (y k t)∈interior SourceQuietChartClosure.sourceBox ∧
      core k t<Scales.d q L k*(rn/2) ∧
      (∑i:Fin 4,variance (μ k i t))<8*C*(Scales.a q L k)^2) ∧
    core N t<Scales.d q L N*Rpair ∧
    (ap<‖GeneralPairs.d₁ (y N t)‖ ∧ ‖GeneralPairs.d₁ (y N t)‖<2) ∧
    (ap<‖GeneralPairs.d₂ (y N t)‖ ∧ ‖GeneralPairs.d₂ (y N t)‖<2) ∧
    (K+t/Scales.tau q L N)/4<‖GeneralPairs.q (y N t)‖

/-- All inherited numerical conclusions; this predicate is OUTPUT only. -/
def NumericalData (q L B ε δ rn ap ηQ ηPair δPair Cstar K Cvar:ℝ) (v:VortexState) (degrees:Finset ℕ):Prop:=
  Real.log 8≤L ∧ Real.log 2≤3*Scales.alpha q*L ∧
  (∀n:ℕ,0<Scales.eta q L n ∧ Scales.eta q L n<ηQ ∧ Scales.eta q L n<1) ∧
  (∀n:ℕ,4*(Scales.d q L n*rn)<δ*Scales.R L n) ∧ Scales.ScaleMarginsAt q L ∧
  (∀m∈degrees,Scales.varianceMarginSup q L m<ε) ∧ Scales.distanceMarginSup q L<ε ∧
  (∑'n:ℕ,Scales.tau q L n*(1+Scales.ell q L n))<ε ∧
  (∀n:ℕ,B*Scales.ReferenceBox.width q L n<1/16) ∧
  (∀n:ℕ,Scales.a q L n+2*Scales.d q L n≤δ*Scales.R L n/2) ∧
  (∀n:ℕ,
    ((136+8*HierarchySourceMidpointScaleC1.offsetConstant Cvar)*
      Scales.h L^Scales.beta q*Scales.R L n+
      33792*Cvar*(Scales.d q L n/Scales.tau q L n)*(Scales.eta q L n)^2≤δ*Scales.R L n/4) ∧
    ((2+rn)*Scales.d q L n≤δ*Scales.R L n/2)) ∧
  (∀n:ℕ,Scales.eta q L n<ηPair ∧ Scales.eta q L n<rn/2) ∧
  Scales.OutgoingPairConcentrationCostSmall.cost q L ap (ap/2) K≤δPair
  ∧ (∀n:ℕ,Cstar*((Scales.eta q L n)^2+320*Scales.h L^Scales.beta q)≤1/8) ∧
  (∀n:ℕ,Scales.a q L n+max 2 ‖centralState v.1 v.2‖*Scales.d q L n≤δ*Scales.R L n/2) ∧
  136*Scales.h L^Scales.beta q<δ ∧
  (136*Scales.h L^Scales.beta q+((25/8:ℝ)*K+2)*Scales.h L+
    (25/8:ℝ)*Scales.h L^(Scales.beta q-1)≤δ/2) ∧
  ∀n:ℕ,136*Scales.h L^Scales.beta q+((25/8:ℝ)*K+2)*(Scales.d q L n/Scales.R L n)+
    (25/8:ℝ)*((Scales.d q L n/Scales.tau q L n)/Scales.R L n)≤δ/2

/-- Final same-horizon analytic outputs, never incoming assumptions. -/
def FinalData (q L δ rn C C0 ap Rpair Cpair Cstar K H:ℝ) (N:ℕ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:ℕ→Fin 4→Plane→ℝ) (Ω:ℝ→Plane→ℝ)
    (u:ℝ→VortexState) (ψ:ℝ):Prop:=
  (∀k<N,TriggeredHierarchyLowerImprovementOnPrefixC1.ImprovementData q L δ rn C C0 H k μ Ω) ∧
  (∀t∈Icc (0:ℝ) H,
    TransportedCanonicalReference.reference H Ω t=TransportedCanonicalReference.reference 1 Ω t ∧
    CanonicalClusterExteriorReferenceC1.reference H Ω (Scales.Gamma q L N) (μ N) 0 t=
      CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0 t) ∧
  (let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L N*strength i) (fun i=>μ N i 0);
    Integrable (fun x:Plane=>ω x •x) volume ∧ (∫x:Plane,ω x •x)=0) ∧
  TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K H N μ Ω u (Circle.exp ψ) ∧
  TriggeredHierarchyTopImprovementOnPrefixC1.StrictData q L δ ap Rpair Cstar K H N μ μ0 Ω

theorem exists_constants {q Cfr rn ap:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (ε δ:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64) (degrees:Finset ℕ):
    let C0:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda
    ∃ηQ>0,ηQ<1 ∧ ∃CQ≥1,
    let Cvar:=2*CQ
    let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K0:ℝ,16≤K0 ∧ ∀K:ℝ,K0≤K→∃Cstar≥1,
      ∀a:ℝ,a<0→∀u:ℝ→VortexState,
      (∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)→
      Intrinsic.A (u 0).1 (u 0).2=1→ActualSaddle.V (u 0).1 (u 0).2=0→
      0<ActualSaddle.U (u 0).1 (u 0).2→0<Intrinsic.C (u 0).1 (u 0).2→
      Intrinsic.R (u 0).1 (u 0).2=8*K^2→OutgoingAsymptotics.outDirection u=1→
      ∀Lbase:ℝ,∃L:ℝ,Lbase≤L ∧
      NumericalData q L BRef ε δ rn ap ηQ ηPair δPair Cstar K Cvar (u 0) degrees ∧
      ∀{N:ℕ}{hq0:1<q},∀p:Parameters q L BRef N,
      ∀{e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L BRef p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e→∀ψ H:ℝ,0≤H→H≤1→
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L BRef p (u 0) ψ
      (∀t∈Icc (0:ℝ) H,∀k<N,
        |ContinuousUnstableObservable.value (CenteredChart.axesCLM
          (fun j=>center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))).1|
            ≤BRef*Scales.ReferenceBox.width q L k)→
      ContinuationData q L δ rn CQ ap Rpair K H N μ μ0 Ω ∧
      (0<H→FinalData q L δ rn CQ C0 ap Rpair Cpair Cstar K H N μ μ0 Ω u ψ):=by
  dsimp only
  classical
  obtain ⟨ηQ,hηQ,hηQ1,CQ,hCQ,hLowerAll⟩:=TriggeredHierarchyLowerImprovementOnPrefixC1.exists_constants
    hq hCfr ε δ hε hδ hδmax hrn hap hapmax hrnmax degrees
  obtain ⟨Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hTopFactory⟩:=
    TriggeredHierarchyTopImprovementOnPrefixC1.exists_constants hrn hap hapmax hrnmax
  obtain ⟨K0,hK0,hNumeric⟩:=Scales.TriggeredOutgoingContinuationParameters.exists_threshold
    hq hap (half_pos hap) hδP hδ hηP hrn
    (HierarchyQuietUnstableFacesC1.referenceConstant (2*CQ)) 16
  refine ⟨ηQ,hηQ,hηQ1,CQ,hCQ,Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,
    Cpair,hCpair,K0,(le_max_left 16 16).trans hK0,?_⟩
  intro K hK
  have hK16:16≤K:=(le_max_left 16 16).trans (hK0.trans hK)
  obtain ⟨Cstar,hCstar,hTopGiven⟩:=hTopFactory K hK16
  refine ⟨Cstar,hCstar,?_⟩
  intro a ha u hu hA hV hU hC hR hDir Lbase
  obtain ⟨Ln,hLn,_,hLater⟩:=hNumeric K hK (u 0) Cstar hCstar Lbase
  obtain ⟨L,hLLn,hL8,hL2,hEtaQ,hMargin,hMargins,hVarMargin,hDist,hTime,hBox,hStatic,hMacroAll,hLowerGiven⟩:=
    hLowerAll Ln
  obtain ⟨hInitial,hMacroGlobal,hMacroIndex,hHalf⟩:=hLater L hLLn
  obtain ⟨_,_,_,hEtaP,hCv,hSmall,hCost,hGrowth⟩:=hInitial
  refine ⟨L,hLn.trans hLLn,?_,?_⟩
  · exact ⟨hL8,hL2,hEtaQ,hMargin,hMargins,hVarMargin,hDist,hTime,hBox,hStatic,hMacroAll,
      fun n=>⟨(hEtaP n).2.1,hHalf n⟩,hCost.le,hGrowth,hCv,hSmall,hMacroGlobal,hMacroIndex⟩
  intro N hq0 p e he ψ H hH hH1
  let Ω:=(e ψ).vorticity
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L
    (HierarchyQuietUnstableFacesC1.referenceConstant (2*CQ)) p (u 0) ψ
  let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let Z:=TransportedCanonicalReference.reference 1 Ω
  let core:=fun k:Fin (N+1)=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ k))
  let macroRadius:=fun k:Fin (N+1)=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F
    (fun _ t=>Z t+(Scales.R L k:Plane))
  let y:=fun (k:Fin (N+1)) t i=>center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k i t))
  let axes:=fun (k:Fin (N+1)) t=>CenteredChart.axesCLM (y k t)
  let vs:=fun (k:Fin (N+1)) t=>∑i:Fin 4,variance (μ k i t)
  let top:Fin (N+1):=Fin.last N
  let d:=Scales.d q L N
  let τ:=Scales.tau q L N
  have hd:0<d:=Scales.d_pos q L N
  have hτ:0<τ:=Scales.tau_pos q L N
  have hKpos:0<K:=lt_of_lt_of_le (by norm_num) hK16
  intro hUbox
  obtain ⟨hflow,hΩtr,hΩ1,hΩTop,hPart,htr,hTag,_⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hRegular (k:Fin (N+1)):
      ContinuousOn (core k) (Icc (0:ℝ) 1) ∧ ContinuousOn (macroRadius k) (Icc (0:ℝ) 1) ∧
      ContinuousOn (vs k) (Icc (0:ℝ) 1) ∧ ContinuousOn (y k) (Icc (0:ℝ) 1) ∧
      (∀t∈Icc (0:ℝ) 1,∀R≥0,core k t≤R ↔
        ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ k j t)) R→μ k j t x=0) ∧
      ∀t∈Icc (0:ℝ) 1,∀R≥0,macroRadius k t≤R ↔
        ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L k:Plane)) R→μ k j t x=0:=by
    have hk:(k:ℕ)≤N:=Nat.le_of_lt_succ k.isLt
    have hh:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L k)
      hflow hΩtr hΩ1 hΩTop (μ k) (μ0 k) (htr k)
      (fun j=>(hTag k hk j).1) (fun j=>(hTag k hk j).2.1)
      (fun j=>(hTag k hk j).2.2.1) (fun j=>(hTag k hk j).2.2.2.1)
      (fun j=>(hTag k hk j).2.2.2.2.1) (fun j=>(hTag k hk j).2.2.2.2.2) (Scales.R L k:Plane)
    dsimp only at hh
    obtain ⟨_,_,hCore,hMacro,hCI,hMI,_,hVar,_,hY,_,_,_,_⟩:=hh
    exact ⟨hCore,hMacro,hVar,hY,hCI,hMI⟩
  let TopWeak:=fun t=>core top t≤d*Rpair ∧
    ap≤‖GeneralPairs.d₁ (y top t)‖ ∧ ‖GeneralPairs.d₁ (y top t)‖≤2 ∧
    ap≤‖GeneralPairs.d₂ (y top t)‖ ∧ ‖GeneralPairs.d₂ (y top t)‖≤2 ∧
    (K+t/τ)/4≤‖GeneralPairs.q (y top t)‖
  let TopStrict:=fun t=>core top t<d*Rpair ∧
    (ap<‖GeneralPairs.d₁ (y top t)‖ ∧ ‖GeneralPairs.d₁ (y top t)‖<2) ∧
    (ap<‖GeneralPairs.d₂ (y top t)‖ ∧ ‖GeneralPairs.d₂ (y top t)‖<2) ∧
    (K+t/τ)/4<‖GeneralPairs.q (y top t)‖
  let Strict:=fun t=>(∀k:Fin (N+1),macroRadius k t<δ*Scales.R L k) ∧
    (∀k:Fin (N+1),(k:ℕ)<N→axes k t∈interior SourceQuietChartClosure.sourceBox ∧
      core k t<Scales.d q L k*(rn/2) ∧ vs k t<8*CQ*(Scales.a q L k)^2) ∧ TopStrict t
  have hStart:Strict 0:=by
    obtain ⟨M,hM,hBound,ht0,ht01,hInitCarrier,hMacroAt⟩:=
      TriggeredHierarchyCommonMacroPrefixC1.common_prefix p (u 0) hq
        (Scales.L_pos_of_log_eight_le hL8).le hδ hBox hCv he
    have hMacro0 (k:Fin (N+1)):macroRadius k 0<δ*Scales.R L k:=by
      have hk:(k:ℕ)≤N:=Nat.le_of_lt_succ k.isLt
      have hCar (i:Fin 4):∀ᵐx∂(volume:Measure Plane),
          x∉Metric.closedBall (Z 0+(Scales.R L k:Plane)) (3*δ*Scales.R L k/4)→μ k i 0 x=0:=by
        simpa only [μ,TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hk,Fin.eta] using
          (hMacroAt ψ 0 ⟨le_rfl,ht0.le⟩ k i).1
      have hRad:macroRadius k 0≤3*δ*Scales.R L k/4:=
        ((hRegular k).2.2.2.2.2 0 ⟨le_rfl,zero_le_one⟩ _
          (by have hRpos:=Scales.R_pos L k;positivity)).mpr hCar
      exact hRad.trans_lt (by have hRpos:=Scales.R_pos L k;nlinarith only [hδ,hRpos])
    obtain ⟨tp,htp,_,hLowerAt⟩:=TriggeredHierarchyInitialNonUPrefixC1.exists_prefix
      (half_pos hrn) hCQ hBox (fun n _=>hHalf n) p (u 0) he ψ
    have hLower0 (k:Fin (N+1)) (hk:(k:ℕ)<N):
        axes k 0∈interior SourceQuietChartClosure.sourceBox ∧
        core k 0<Scales.d q L k*(rn/2) ∧ vs k 0<8*CQ*(Scales.a q L k)^2:=by
      have hh:=hLowerAt 0 ⟨le_rfl,htp.le⟩ k hk
      exact ⟨hh.2.2.1,by simpa only [mul_comm] using hh.1,hh.2.1⟩
    obtain ⟨tt,htt,_,_,_,_,hTopAt⟩:=TriggeredHierarchyTopSeparatedPrefixC1.exists_prefix
      ha hK16 hap (by linarith only [hapmax]) hCpair ((hEtaP N).2.1.trans hηPR)
      u (fun t ht=>(hu t ht).2) (fun t ht=>(hu t ht).1) hA hV hU hC hR p he ψ
    have ht:=hTopAt 0 ⟨le_rfl,htt.le⟩
    exact ⟨hMacro0,hLower0,ht.2.1,ht.2.2.2.1,ht.2.2.2.2.1,ht.2.2.2.2.2.1⟩
  let LowerSet:=fun k:Fin (N+1)=>
    if (k:ℕ)<N then SourceQuietChartClosure.sourceBox ×ˢ
      (Iic (Scales.d q L k*(rn/2)) ×ˢ Iic (8*CQ*(Scales.a q L k)^2))
    else (univ:Set (FullChartSmooth.AxesOffset×ℝ×ℝ))
  let TopSet:Set (ℝ×ℝ×ℝ×ℝ):=Iic (d*Rpair) ×ˢ (Icc ap 2 ×ˢ (Icc ap 2 ×ˢ Ici 0))
  let ClosedSet:=Set.pi univ (fun k:Fin (N+1)=>Iic (δ*Scales.R L k)) ×ˢ
    (Set.pi univ LowerSet ×ˢ TopSet)
  let topMap:=fun t=>(core top t,‖GeneralPairs.d₁ (y top t)‖,‖GeneralPairs.d₂ (y top t)‖,
    ‖GeneralPairs.q (y top t)‖-(K+t/τ)/4)
  let Γ:=fun t=>((fun k:Fin (N+1)=>macroRadius k t),
    (fun k:Fin (N+1)=>(axes k t,core k t,vs k t)),topMap t)
  let Good:Set ℝ:=Γ ⁻¹' ClosedSet
  have hGood (t:ℝ):t∈Good ↔
      (∀k:Fin (N+1),macroRadius k t≤δ*Scales.R L k) ∧
      (∀k:Fin (N+1),(k:ℕ)<N→axes k t∈SourceQuietChartClosure.sourceBox ∧
        core k t≤Scales.d q L k*(rn/2) ∧ vs k t≤8*CQ*(Scales.a q L k)^2) ∧ TopWeak t:=by
    change ((∀k∈(univ:Set (Fin (N+1))),macroRadius k t∈Iic (δ*Scales.R L k)) ∧
      (∀k∈(univ:Set (Fin (N+1))),(axes k t,core k t,vs k t)∈LowerSet k) ∧ topMap t∈TopSet) ↔ _
    simp only [mem_univ,true_implies,mem_Iic]
    constructor
    · rintro ⟨hm,hl,ht⟩
      refine ⟨hm,?_,?_⟩
      · intro k hk
        simpa only [LowerSet,if_pos hk,mem_prod,mem_Iic] using hl k
      · change core top t≤d*Rpair ∧ (ap≤‖GeneralPairs.d₁ (y top t)‖ ∧ ‖GeneralPairs.d₁ (y top t)‖≤2) ∧
          (ap≤‖GeneralPairs.d₂ (y top t)‖ ∧ ‖GeneralPairs.d₂ (y top t)‖≤2) ∧
          0≤‖GeneralPairs.q (y top t)‖-(K+t/τ)/4 at ht
        exact ⟨ht.1,ht.2.1.1,ht.2.1.2,ht.2.2.1.1,ht.2.2.1.2,sub_nonneg.mp ht.2.2.2⟩
    · rintro ⟨hm,hl,ht⟩
      refine ⟨hm,?_,?_⟩
      · intro k
        by_cases hk:(k:ℕ)<N
        · simpa only [LowerSet,if_pos hk,mem_prod,mem_Iic] using hl k hk
        · simp only [LowerSet,if_neg hk,mem_univ]
      · exact ⟨ht.1,⟨ht.2.1,ht.2.2.1⟩,⟨ht.2.2.2.1,ht.2.2.2.2.1⟩,sub_nonneg.mpr ht.2.2.2.2.2⟩
  have hStrictGood (t:ℝ) (ht:Strict t):t∈Good:=
    (hGood t).mpr ⟨fun k=>(ht.1 k).le,
      fun k hk=>⟨interior_subset (ht.2.1 k hk).1,(ht.2.1 k hk).2.1.le,(ht.2.1 k hk).2.2.le⟩,
      ht.2.2.1.le,ht.2.2.2.1.1.le,ht.2.2.2.1.2.le,ht.2.2.2.2.1.1.le,
      ht.2.2.2.2.1.2.le,ht.2.2.2.2.2.le⟩
  have hImprove (T:ℝ) (hT:0<T) (hTH:T≤H) (hSafe:Icc (0:ℝ) T⊆Good):
      Strict T ∧ FinalData q L δ rn CQ
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda)
        ap Rpair Cpair Cstar K T N μ μ0 Ω u ψ:=by
    have hT1:T≤1:=hTH.trans hH1
    have hMacro (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N):
        SourceSupportRadiusContinuity.rawRadius (μ0 k) F
          (fun _ s=>Z s+(Scales.R L k:Plane)) t≤δ*Scales.R L k:=
      (hGood t).mp (hSafe ht) |>.1 ⟨k,Nat.lt_succ_of_le hk⟩
    have hLowerStop (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k<N):
        CenteredChart.axesCLM (fun j=>center (CanonicalSpatialRescaling.density
          (Scales.d q L k) 1 (μ k j t)))∈SourceQuietChartClosure.sourceBox ∧
        SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ k)) t≤Scales.d q L k*(rn/2) ∧
        (∑j:Fin 4,variance (μ k j t))≤8*CQ*(Scales.a q L k)^2 ∧
        |ContinuousUnstableObservable.value (CenteredChart.axesCLM (fun j=>center
          (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))).1|
          ≤HierarchyQuietUnstableFacesC1.referenceConstant (2*CQ)*Scales.ReferenceBox.width q L k:=by
      have hh:=((hGood t).mp (hSafe ht)).2.1 ⟨k,Nat.lt_succ_of_le hk.le⟩ hk
      exact ⟨hh.1,hh.2.1,hh.2.2,hUbox t ⟨ht.1,ht.2.trans hTH⟩ k hk⟩
    have hTopStop (t:ℝ) (ht:t∈Icc (0:ℝ) T):
        SourceSupportRadiusContinuity.rawRadius (μ0 N) F (centers (μ N)) t≤d*Rpair ∧
        ap≤‖GeneralPairs.d₁ (y top t)‖ ∧ ‖GeneralPairs.d₁ (y top t)‖≤2 ∧
        ap≤‖GeneralPairs.d₂ (y top t)‖ ∧ ‖GeneralPairs.d₂ (y top t)‖≤2 ∧
        (K+t/τ)/4≤‖GeneralPairs.q (y top t)‖:=
      ((hGood t).mp (hSafe ht)).2.2
    have hLow:=hLowerGiven p (u 0) he ψ K Rpair T hK16 hRp
      (by linarith only [hRap,hap]) hT hT1 hMacro hLowerStop hTopStop
    have hTopResult:=hTopGiven hq hL8 hL2 hδ hδmax hSmall (hEtaP N).2.1 hCost.le
      (hGrowth N) (hMacroIndex N) ha u hu hA hV hU hC hR hDir p he ψ T hT hT1
      hMacro (fun t ht k hk=>⟨(hLowerStop t ht k hk).1,(hLowerStop t ht k hk).2.1⟩) hTopStop
    obtain ⟨hRefs,hI0,hComparison,hTopStrict⟩:=hTopResult
    have ht:=hTopStrict T ⟨hT.le,le_rfl⟩
    have hStrict:Strict T:=by
      refine ⟨?_,?_,ht.2.2.1,ht.2.2.2.2.1,ht.2.2.2.2.2.1,ht.2.2.2.2.2.2.1⟩
      · intro k
        by_cases hk:(k:ℕ)<N
        · exact (hLow.2 T ⟨hT.le,le_rfl⟩ k hk).2.2.1
        · have hkN:(k:ℕ)=N:=Nat.le_antisymm (Nat.le_of_lt_succ k.isLt) (Nat.le_of_not_gt hk)
          simpa only [macroRadius,top,hkN] using ht.2.2.2.1
      · intro k hk
        have hh:=hLow.2 T ⟨hT.le,le_rfl⟩ k hk
        exact ⟨hh.1,hh.2.1,hh.2.2.2⟩
    exact ⟨hStrict,hLow.1,hRefs,hI0,hComparison,hTopStrict⟩
  have hSub:Icc (0:ℝ) H⊆Icc (0:ℝ) 1:=Icc_subset_Icc_right hH1
  have hAxesC (k:Fin (N+1)):ContinuousOn (axes k) (Icc (0:ℝ) H):=
    (CenteredChart.axesCLM.continuous.comp_continuousOn (hRegular k).2.2.2.1).mono hSub
  have hPointC (i:Fin 4):ContinuousOn (fun t=>y top t i) (Icc (0:ℝ) H):=
    ((continuous_apply i).comp_continuousOn (hRegular top).2.2.2.1).mono hSub
  have hD1C:ContinuousOn (fun t=>‖GeneralPairs.d₁ (y top t)‖) (Icc (0:ℝ) H):=
    ((hPointC 0).sub (hPointC 2)).norm
  have hD2C:ContinuousOn (fun t=>‖GeneralPairs.d₂ (y top t)‖) (Icc (0:ℝ) H):=
    ((hPointC 1).sub (hPointC 3)).norm
  have hQC:ContinuousOn (fun t=>‖GeneralPairs.q (y top t)‖-(K+t/τ)/4) (Icc (0:ℝ) H):=by
    have hq:ContinuousOn (fun t=>GeneralPairs.q (y top t)) (Icc (0:ℝ) H):=
      (((hPointC 0).add (hPointC 2)).div_const 2).sub
        (((hPointC 1).add (hPointC 3)).div_const 2)
    exact hq.norm.sub (by fun_prop)
  have hTopMapC:ContinuousOn topMap (Icc (0:ℝ) H):=
    ((hRegular top).1.mono hSub).prodMk (hD1C.prodMk (hD2C.prodMk hQC))
  have hΓ:ContinuousOn Γ (Icc (0:ℝ) H):=
    (continuousOn_pi.mpr fun k=>(hRegular k).2.1.mono hSub).prodMk
      ((continuousOn_pi.mpr fun k=>(hAxesC k).prodMk
        (((hRegular k).1.mono hSub).prodMk ((hRegular k).2.2.1.mono hSub))).prodMk hTopMapC)
  have hLowerClosed (k:Fin (N+1)):IsClosed (LowerSet k):=by
    dsimp only [LowerSet]
    split_ifs
    · exact SourceQuietChartClosure.isCompact_sourceBox.isClosed.prod (isClosed_Iic.prod isClosed_Iic)
    · exact isClosed_univ
  have hSetClosed:IsClosed ClosedSet:=
    (isClosed_set_pi fun _ _=>isClosed_Iic).prod
      ((isClosed_set_pi fun k _=>hLowerClosed k).prod
        (isClosed_Iic.prod (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Ici))))
  have hClosed:IsClosed (Good∩Icc (0:ℝ) H):=by
    simpa only [Good,inter_comm] using hΓ.preimage_isClosed_of_isClosed isClosed_Icc hSetClosed
  have hNear (t:ℝ) (ht:t∈Icc (0:ℝ) H) (hStrict:Strict t):Good∈𝓝[Icc (0:ℝ) H] t:=by
    have hm:∀ᶠs in 𝓝[Icc (0:ℝ) H] t,∀k:Fin (N+1),macroRadius k s≤δ*Scales.R L k:=by
      apply Filter.eventually_all.mpr
      intro k
      exact (((hRegular k).2.1.mono hSub t ht).eventually (gt_mem_nhds (hStrict.1 k))).mono
        fun s hs=>hs.le
    have hl:∀ᶠs in 𝓝[Icc (0:ℝ) H] t,∀k:Fin (N+1),(k:ℕ)<N→
        axes k s∈SourceQuietChartClosure.sourceBox ∧ core k s≤Scales.d q L k*(rn/2) ∧
          vs k s≤8*CQ*(Scales.a q L k)^2:=by
      apply Filter.eventually_all.mpr
      intro k
      by_cases hk:(k:ℕ)<N
      · have ha:=(hAxesC k t ht).eventually
          (mem_interior_iff_mem_nhds.mp (hStrict.2.1 k hk).1)
        have hc:=((hRegular k).1.mono hSub t ht).eventually (gt_mem_nhds (hStrict.2.1 k hk).2.1)
        have hv:=((hRegular k).2.2.1.mono hSub t ht).eventually (gt_mem_nhds (hStrict.2.1 k hk).2.2)
        filter_upwards [ha,hc,hv] with s ha hc hv
        exact fun _=>⟨ha,hc.le,hv.le⟩
      · exact Eventually.of_forall fun _ hbad=>False.elim (hk hbad)
    have hc:=((hRegular top).1.mono hSub t ht).eventually (gt_mem_nhds hStrict.2.2.1)
    have hd1:=(hD1C t ht).eventually (isOpen_Ioo.mem_nhds hStrict.2.2.2.1)
    have hd2:=(hD2C t ht).eventually (isOpen_Ioo.mem_nhds hStrict.2.2.2.2.1)
    have hq:=(hQC t ht).eventually (lt_mem_nhds (sub_pos.mpr hStrict.2.2.2.2.2))
    filter_upwards [hm,hl,hc,hd1,hd2,hq] with s hm hl hc hd1 hd2 hq
    exact (hGood s).mpr ⟨hm,hl,hc.le,hd1.1.le,hd1.2.le,hd2.1.le,hd2.2.le,(sub_pos.mp hq).le⟩
  have hAllGood:Icc (0:ℝ) H⊆Good:=hClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    (hStrictGood 0 hStart) (fun t ht hPast=>by
      have hStrict:Strict t:=by
        by_cases ht0:t=0
        · simpa only [ht0] using hStart
        · exact (hImprove t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) ht.2.le hPast).1
      have hh:=hNear t (Ico_subset_Icc_self ht) hStrict
      have hsub:Ioc t H⊆Icc (0:ℝ) H:=fun s hs=>⟨ht.1.trans hs.1.le,hs.2⟩
      rw [←nhdsWithin_Ioc_eq_nhdsGT ht.2]
      exact (nhdsWithin_mono t hsub) hh)
  have hStrictAll (t:ℝ) (ht:t∈Icc (0:ℝ) H):Strict t:=by
    by_cases ht0:t=0
    · simpa only [ht0] using hStart
    · exact (hImprove t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) ht.2
        (fun s hs=>hAllGood ⟨hs.1,hs.2.trans ht.2⟩)).1
  refine ⟨?_,fun hHpos=>(hImprove H hHpos le_rfl hAllGood).2⟩
  intro t ht
  have hh:=hStrictAll t ht
  refine ⟨?_,?_,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩
  · intro k hk
    exact hh.1 ⟨k,Nat.lt_succ_of_le hk⟩
  · intro k hk
    exact hh.2.1 ⟨k,Nat.lt_succ_of_le hk.le⟩ hk

end EulerLean.Patch.TriggeredHierarchyMixedNonUContinuationC1

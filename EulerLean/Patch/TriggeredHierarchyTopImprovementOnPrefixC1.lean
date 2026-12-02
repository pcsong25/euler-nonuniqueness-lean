import EulerLean.Patch.TriggeredHierarchyTopOutgoingPrefixC1
import EulerLean.Patch.SourceChartPhysicalPairGapC1
import EulerLean.Patch.SourceQuietChartPaths
import EulerLean.Patch.SourceCenteredCarrierScalingC1
import EulerLean.Patch.CanonicalQuietStopMonitorsC1
import EulerLean.Patch.HierarchyExteriorReferenceEntryConfinementC1
import EulerLean.Vortex.SourceOutgoingConfigurationExtent
import EulerLean.Vortex.SourceOutgoingReferenceNorms
import EulerLean.Scales.OutgoingPairMacroMarginSmall

/-!
# Actual top improvements on any original weak mixed prefix

Printed33--35,41--44,69. ONE outgoing factory retains all pair constants,
potentials and comparison conclusions. Weak actual lower charts/cores and
top pair/core monitors supply every current geometry input internally.
The SAME comparison, genuine anchored exterior confinement and a literal
late macro envelope give strict top guards about the original reference.
No top quiet chart, independent285 witness, future stage or reset is used.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyTopImprovementOnPrefixC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 HierarchyOutgoingPairImpulseGrowthC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- Literal strict top outputs on the SAME original physical interval. -/
def StrictData (q L δ ap Rpair Cstar K T:ℝ) (N:ℕ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:ℕ→Fin 4→Plane→ℝ) (Ω:ℝ→Plane→ℝ):Prop:=
  let d:=Scales.d q L N
  let τ:=Scales.tau q L N
  let ε:=Cstar*((Scales.eta q L N)^2+HierarchyRemoteClockCapsC1.clockCap q L N*(T/τ))
  let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let Z:=TransportedCanonicalReference.reference 1 Ω
  let c:=CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0
  let core:=SourceSupportRadiusContinuity.rawRadius (μ0 N) F (ClusterCorrectedTransport.centers (μ N))
  let macroRadius:=SourceSupportRadiusContinuity.rawRadius (μ0 N) F (fun _ t=>Z t+(Scales.R L N:Plane))
  ∀t∈Icc (0:ℝ) T,
    let y:=fun i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t))
    (∀i,‖center (μ N i t)-c t‖≤d*((3+ε)*(K+t/τ)+1)) ∧
    (∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L N:Plane))
      (3*δ*Scales.R L N/4)→μ N i t x=0) ∧
    core t<d*Rpair ∧ macroRadius t<δ*Scales.R L N ∧
    (ap<‖GeneralPairs.d₁ y‖ ∧ ‖GeneralPairs.d₁ y‖<2) ∧
    (ap<‖GeneralPairs.d₂ y‖ ∧ ‖GeneralPairs.d₂ y‖<2) ∧
    (K+t/τ)/4<‖GeneralPairs.q y‖ ∧ ‖GeneralPairs.q y‖<7*(K+t/τ)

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
        let y:=fun i=>center (CanonicalSpatialRescaling.density (Scales.d q L N) 1 (μ N i t))
        core N t≤Scales.d q L N*Rpair ∧
        ap≤‖GeneralPairs.d₁ y‖ ∧ ‖GeneralPairs.d₁ y‖≤2 ∧
        ap≤‖GeneralPairs.d₂ y‖ ∧ ‖GeneralPairs.d₂ y‖≤2 ∧
        (K+t/Scales.tau q L N)/4≤‖GeneralPairs.q y‖)→
      (∀t∈Icc (0:ℝ) T,
        TransportedCanonicalReference.reference T Ω t=Z t ∧
        CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0 t=
          CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0 t) ∧
      (let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L N*strength i) (fun i=>μ N i 0);
        Integrable (fun x:Plane=>ω x •x) volume ∧ (∫x:Plane,ω x •x)=0) ∧
      TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ) ∧
      StrictData q L δ ap Rpair Cstar K T N μ μ0 Ω:=by
  obtain ⟨Rpair,hR,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hFactory⟩:=
    HierarchyOutgoingPairGroupedCostC1.exists_constants hrn hap hapmax hrnmax (by norm_num : (0:ℝ)≤2)
  refine ⟨Rpair,hR,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,?_⟩
  intro K hK
  obtain ⟨Cstar,hCstar,hGiven⟩:=hFactory K (ap/2) hK (half_pos hap) (by linarith only [hapmax])
  refine ⟨Cstar,hCstar,?_⟩
  intro q L B δ a N hq0 hq hL hScale hδ hδmax hSmall hEta hCost hGrowthSmall0 hMacroSmall
    ha u hu hA hV hU hC hR0 hDir p e he ψ T hT hT1
  dsimp only
  let Ω:=(e ψ).vorticity
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let d:=Scales.d q L N
  let τ:=Scales.tau q L N
  let Rn:=Scales.R L N
  let S:=T/τ
  let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let Z:=TransportedCanonicalReference.reference 1 Ω
  let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (ClusterCorrectedTransport.centers (μ k))
  let macroRadius:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F
    (fun _ t=>Z t+(Scales.R L k:Plane))
  let axes:=fun k t=>CenteredChart.axesCLM (fun j=>center
    (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))
  have hd:0<d:=Scales.d_pos q L N
  have hτ:0<τ:=Scales.tau_pos q L N
  have hRn:0<Rn:=Scales.R_pos L N
  have hS:0<S:=div_pos hT hτ
  have hEnd:0+τ*S=T:=by dsimp only [S];field_simp;ring
  have hτS:τ*S=T:=by simpa only [zero_add] using hEnd
  have hrn32:rn≤1/32:=by linarith only [hrnmax,hapmax]
  have hRone:Rpair≤1:=by linarith only [hRrn,hrnmax,hapmax]
  have hRap8:Rpair≤ap/8:=by linarith only [hRap,hap]
  intro hMacro hLowerStop hTopStop
  obtain ⟨hflow,hΩtr,hΩ1,hΩTop,hPart,htr,hTag,_⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hTime {t:ℝ} (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hT1⟩
  have hReg (k:ℕ) (hk:k≤N):
      (∀t∈Icc (0:ℝ) 1,∀R≥0,core k t≤R ↔
        ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ k j t)) R→μ k j t x=0) ∧
      (∀t∈Icc (0:ℝ) 1,∀R≥0,macroRadius k t≤R ↔
        ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L k:Plane)) R→μ k j t x=0) ∧
      ∀t∈Icc (0:ℝ) 1,∀j,
        Integrable (fun x:Plane=>μ k j t x •x) volume ∧
        Integrable (fun y:Plane=>CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t) y •y) volume ∧
        center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t))=
          (Scales.d q L k)⁻¹ •center (μ k j t):=by
    have hh:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L k)
      hflow hΩtr hΩ1 hΩTop (μ k) (μ0 k) (htr k)
      (fun j=>(hTag k hk j).1) (fun j=>(hTag k hk j).2.1)
      (fun j=>(hTag k hk j).2.2.1) (fun j=>(hTag k hk j).2.2.2.1)
      (fun j=>(hTag k hk j).2.2.2.2.1) (fun j=>(hTag k hk j).2.2.2.2.2) (Scales.R L k:Plane)
    dsimp only at hh
    obtain ⟨_,_,_,_,hCI,hMI,_,_,hMom,_,_,_,_,_⟩:=hh
    exact ⟨hCI,hMI,hMom⟩
  have hCarrier (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N):
      ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ k j t x=0:=
    ((hReg k hk).2.1 t (hTime ht) _ (mul_pos hδ (Scales.R_pos L k)).le).mp (hMacro t ht k hk)
  have hNowTop (k:ℕ) (hk:k≤N) (j:Fin 4) (t:ℝ) (ht:t∈Icc (0:ℝ) T):MemLp (μ k j t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k j) (hTag k hk j).2.1 t (hTime ht)).1
  have hLowerCore (k:ℕ) (hk:k<N) (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ k j t))
        (Scales.d q L k*(rn/2))→μ k j t x=0:=
    ((hReg k hk.le).1 t (hTime ht) _ (mul_pos (Scales.d_pos q L k) (half_pos hrn)).le).mp
      (hLowerStop t ht k hk).2
  have hNormCore (k:ℕ) (hk:k<N) (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball
        (center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t))) rn→
          CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t) x=0:=by
    intro j
    have hh:=SourceCenteredCarrierScalingC1.properties (r:=rn/2) (Scales.d_pos q L k)
      (hNowTop k hk.le j t ht) (hCarrier t ht k hk.le j)
    have hn:=hh.2.2.2.mp (hLowerCore k hk t ht j)
    exact hn.mono fun x hx hout=>hx (fun hin=>hout (Metric.closedBall_subset_ball (half_lt_self hrn) hin))
  have hLowerGap (k:ℕ) (hk:k<N) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),μ k i t x≠0→∀j∈Finset.univ.erase i,
        ∀ᵐy∂(volume:Measure Plane),μ k j t y≠0→(ap/2)*Scales.d q L k≤‖x-y‖:=by
    obtain ⟨_,_,hA,hU,hV,hξ,θ,hChart⟩:=SourceQuietChartPaths.coordinates (hLowerStop t ht k hk).1
    have hh:=SourceChartPhysicalPairGapC1.properties (Scales.d_pos q L k) (fun j=>μ k j t)
      (fun j=>hNowTop k hk.le j t ht) (fun _=>Z t+(Scales.R L k:Plane))
      (fun _=>δ*Scales.R L k) (hCarrier t ht k hk.le) hA hU hV hξ hChart (hNormCore k hk t ht)
    have hCoef:ap/2≤1/2-2*rn:=by linarith only [hrnmax,hapmax]
    have hBound:=mul_le_mul_of_nonneg_right hCoef (Scales.d_pos q L k).le
    exact (hh.2.2.2 i).mono fun x hx hActive j hj=>(hx hActive j hj).mono fun y hy hActiveY=>
      hBound.trans (hy hActiveY)
  have hTopData (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      (∀i,Integrable (fun x:Plane=>μ N i t x •x) volume) ∧
      (∀i j:Fin 4,i≠j→ap*d≤‖centroid (μ N i) t-centroid (μ N j) t‖) ∧
      (∀i:Fin 4,∀j∈Finset.univ.erase i,∀ᵐx∂(volume:Measure Plane),
        μ N j t x≠0→ap*d/2≤‖centroid (μ N i) t-x‖) ∧
      ∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),μ N i t x≠0→∀j∈Finset.univ.erase i,
        ∀ᵐy∂(volume:Measure Plane),μ N j t y≠0→ap*d/2≤‖x-y‖:=by
    let D:=(K+t/τ)/4
    let y:=fun j=>center (CanonicalSpatialRescaling.density d 1 (μ N j t))
    have hD:4≤D:=by have hh:=div_nonneg ht.1 hτ.le;dsimp only [D];linarith only [hK,hh]
    have hCore:=((hReg N le_rfl).1 t (hTime ht) _ (mul_pos hd hR).le).mp (hTopStop t ht).1
    have hID:(fun j:Fin 4=>d⁻¹ •(centroid (μ N j) t-(0:Plane)))=y:=by
      funext j
      simpa only [d,y,sub_zero,TransportMoment.centroid,CorrectedEnergyStatic.center] using
        ((hReg N le_rfl).2.2 t (hTime ht) j).2.2.symm
    exact SourceOutgoingQueryGapsC1.at_time hd hD hap hapmax hR.le hRap8 hflow (μ N) (μ0 N)
      (htr N) (fun j=>(hTag N le_rfl j).2.1) t (hTime ht) 0 hCore (by
        dsimp only
        rw [hID]
        exact ⟨(hTopStop t ht).2.2.2.2.2,(hTopStop t ht).2.1,(hTopStop t ht).2.2.1,
          (hTopStop t ht).2.2.2.1,(hTopStop t ht).2.2.2.2.1⟩)
  have hSame (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (k:ℕ) (hk:k∈(Finset.range (N+1)).erase N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),μ k i t x≠0→∀j∈Finset.univ.erase i,
        ∀ᵐy∂(volume:Measure Plane),μ k j t y≠0→(ap/2)*Scales.d q L k≤‖x-y‖:=by
    have hkN:k≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))
    exact hLowerGap k (lt_of_le_of_ne hkN (Finset.ne_of_mem_erase hk)) t (Ioo_subset_Icc_self ht) i
  have hRef:=TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT hT1 hflow hΩtr hΩ1 hΩTop
  have hFlowT:=hflow.restrict hT.le hT1
  have hTrT (k:ℕ) (i:Fin 4):Flow.ExactTransportOn T (μ k i) (μ0 k i) (e ψ).flow:=(htr k i).restrict hT1
  have hμT (k:ℕ) (hk:k≤N) (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ k i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hTag k hk i).2.2.2.2.2 hT1
  have hCarrierT (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
        (TransportedCanonicalReference.reference T Ω t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k i t x=0:=by
    rw [hRef t ht]
    exact hCarrier t ht k hk i
  have hcRef:=CanonicalClusterExteriorReferenceRestrictionC1.reference_eq_on_prefix hT hT1
    hflow hΩtr hΩ1 hΩTop (Scales.Gamma q L N) (μ N) (μ0 N)
    (htr N) (fun i=>(hTag N le_rfl i).1) (fun i=>(hTag N le_rfl i).2.1)
    (fun i=>(hTag N le_rfl i).2.2.2.2.1) (fun i=>(hTag N le_rfl i).2.2.2.2.2)
    (tout:=0) ⟨le_rfl,hT.le⟩
  have hPoint (t:ℝ) (ht:t∈Ioo (0:ℝ) T):
      (ap/2)*d≤‖centroid (μ N 0) t-centroid (μ N 2) t‖ ∧
      (ap/2)*d≤‖centroid (μ N 1) t-centroid (μ N 3) t‖:=by
    have hh:=(hTopData t (Ioo_subset_Icc_self ht)).2.1
    constructor
    · exact (mul_le_mul_of_nonneg_right (half_le_self hap.le) hd.le).trans (hh 0 2 (by decide))
    · exact (mul_le_mul_of_nonneg_right (half_le_self hap.le) hd.le).trans (hh 1 3 (by decide))
  have hPatch (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (i j:Fin 4) (hij:i≠j):
      ∀ᵐx∂(volume:Measure Plane),μ N j t x≠0→(ap/2)*d≤‖centroid (μ N i) t-x‖:=by
    simpa only [div_mul_eq_mul_div] using (hTopData t (Ioo_subset_Icc_self ht)).2.2.1 i j
      (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)
  have hDisjoint:Disjoint ({0,2}:Finset (Fin 4)) {1,3}:=by decide
  have hPatch02 (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (i:Fin 4) (hi:i∈({0,2}:Finset (Fin 4)))
      (j:Fin 4) (hj:j∈({1,3}:Finset (Fin 4))):
      ∀ᵐx∂(volume:Measure Plane),μ N j t x≠0→(ap/2)*d≤‖centroid (μ N i) t-x‖:=by
    apply hPatch t ht i j
    intro heq
    subst j
    exact Finset.disjoint_left.mp hDisjoint hi hj
  have hPatch13 (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (i:Fin 4) (hi:i∈({1,3}:Finset (Fin 4)))
      (j:Fin 4) (hj:j∈({0,2}:Finset (Fin 4))):
      ∀ᵐx∂(volume:Measure Plane),μ N j t x≠0→(ap/2)*d≤‖centroid (μ N i) t-x‖:=by
    apply hPatch t ht i j
    intro heq
    subst j
    exact Finset.disjoint_left.mp hDisjoint hj hi
  have hLocal (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      ∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centroid (μ N i) t) (d*Rpair)→μ N i t x=0:=
    ((hReg N le_rfl).1 t (hTime ht) _ (mul_pos hd hR).le).mp (hTopStop t ht).1
  have hSep (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4) (hi:i∈({0,2}:Finset (Fin 4)))
      (j:Fin 4) (hj:j∈({1,3}:Finset (Fin 4))):
      ap*d≤‖centroid (μ N i) t-centroid (μ N j) t‖:=by
    apply (hTopData t ht).2.1 i j
    intro heq
    subst j
    exact Finset.disjoint_left.mp hDisjoint hi hj
  have hPair02 (t:ℝ) (ht:t∈Icc (0:ℝ) T):ap*d≤‖centroid (μ N 0) t-centroid (μ N 2) t‖:=
    (hTopData t ht).2.1 0 2 (by decide)
  have hPair13 (t:ℝ) (ht:t∈Icc (0:ℝ) T):ap*d≤‖centroid (μ N 1) t-centroid (μ N 3) t‖:=
    (hTopData t ht).2.1 1 3 (by decide)
  have hmargin:3*(d*rn)+d*Rpair<ap*d:=by
    have hh:3*rn+Rpair<ap:=by linarith only [hRrn,hrnmax,hap]
    nlinarith only [mul_lt_mul_of_pos_left hh hd]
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
  have hPower:0<Scales.h L^Scales.beta q:=Real.rpow_pos_of_pos (Scales.h_pos L) _
  have hMacroMargin:2*d≤δ*Rn:=by
    have hCoeff:2≤(25/8:ℝ)*K+2:=by linarith only [hK]
    have hPos0:0≤136*Scales.h L^Scales.beta q*Rn:=by positivity
    have hPos1:0≤(25/8:ℝ)*(d/τ):=by positivity
    have hδRn:0≤δ*Rn:=(mul_pos hδ hRn).le
    nlinarith only [hScaleBudget,mul_le_mul_of_nonneg_right hCoeff hd.le,hPos0,hPos1,hδRn]
  have hrmax:3*(d*rn)≤δ*Rn:=by
    have hh:3*rn≤2:=by linarith only [hrn32]
    exact (by nlinarith only [mul_le_mul_of_nonneg_left hh hd.le] : 3*(d*rn)≤2*d).trans hMacroMargin
  have hInit:=TriggeredHierarchyInitialConcentrationC1.at_zero p (u 0) he ψ N le_rfl (hEta.trans hηP1).le
  have hDisk (i:Fin 4):μ0 N i=ᵐ[volume]fun x=>DiskDensity.density (Scales.a q L N)
      (x-TriggeredHierarchyInitialData.centers q L B p (u 0) ψ (⟨N,Nat.lt_succ_self N⟩,i)):=by
    exact Eventually.of_forall fun x=>by
      simp only [μ0,TriggeredHierarchyFiniteTagDataC1.initialTag,dif_pos (le_refl N),
        TriggeredHierarchyInitialData.initialTag,QuietHierarchyEulerParameterFamily.radii,
        TranslatedDiskLp.density,sub_eq_add_neg]
  have hClock:=HierarchyRemoteClockCapsC1.stage_duration (q:=q) (L:=L) (n:=N)
    (tin:=0) (by norm_num) hS.le hEnd.le hT1
  have hGrowthSmall:Cstar*((Scales.eta q L N)^2+HierarchyRemoteClockCapsC1.clockCap q L N*S)≤1/8:=
    (mul_le_mul_of_nonneg_left
      (by linarith only [hClock.2.1] : (Scales.eta q L N)^2+HierarchyRemoteClockCapsC1.clockCap q L N*S≤
        (Scales.eta q L N)^2+320*Scales.h L^Scales.beta q)
      (le_trans zero_le_one hCstar)).trans hGrowthSmall0
  have hEmax:(Scales.eta q L N)^2≤1:=by
    have hSq:0≤(Scales.eta q L N)^2:=sq_nonneg _
    nlinarith only [hGrowthSmall0,hCstar,hSq,hPower]
  have hMatching:=TriggeredHierarchyTopOutgoingMatchingC1.at_zero p u he ψ
  have hEv0:=hMatching.2.2.2.2.2.2.1
  have hEm0:=hMatching.2.2.2.2.2.2.2
  rw [←hcRef 0 ⟨le_rfl,hT.le⟩] at hEm0
  have hResult:=hGiven hT hT1 hq hL hScale hδ hδmax hSmall hmargin le_rfl hrmax
    hFlowT (hΩtr.restrict hT1) hΩ1 hΩTop μ μ0 (fun k _ i=>hTrT k i) (Eventually.of_forall (congrFun hPart))
    (fun k hk i=>(hTag k hk i).1) (fun k hk i=>(hTag k hk i).2.1)
    (fun k hk i=>(hTag k hk i).2.2.1) (fun k hk i=>(hTag k hk i).2.2.2.1)
    (fun k hk i=>(hTag k hk i).2.2.2.2.1) hμT hCarrierT hPoint hPatch02 hPatch13 hSame hLocal hSep
    0 (by norm_num) hS hEnd.le (mul_pos hap hd) (mul_pos hap hd) hPair02 hPair13 hMacroMargin
    (fun i=>TriggeredHierarchyInitialData.centers q L B p (u 0) ψ (⟨N,Nat.lt_succ_self N⟩,i)) hDisk
    (fun i=>(hInit i).2.2.2.2.2.2.2.1)
    (by intro i;simpa only [μ,TransportMoment.centroid,CorrectedEnergyStatic.center,zero_div,add_zero,mul_one] using (hInit i).2.2.2.2.2.2.2.2.2.2.2.1)
    (by intro i;simpa only [μ,TransportMoment.centroid,CorrectedEnergyStatic.center,zero_div] using (hInit i).2.2.2.2.2.2.2.2.2.2.2.2.2)
    hEta hCost ha u hu hA hV hU hC hR0 hDir (Circle.exp ψ)
    ((Scales.eta q L N)^2) le_rfl hEmax hGrowthSmall hEv0
    (by simpa only [time,mul_zero,add_zero] using hEm0)
  have hComparison:TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ):=hResult
  obtain ⟨Pa,Ba,Pb,Bb,hPa,hPb,hBounds,hMd,hMdS,hMom,hJets,hEvAC,hEmAC,hNonneg,hGrowth,hGeometry,hRate,hStage,hGrouped⟩:=hResult
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ N)
  let y:=fun σ i=>centroid (ν i) σ
  let z:=SourceArcCenteredReference.reference (Circle.exp ψ) u
  let c_:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0
  let Md:=HierarchyRemoteClockCapsC1.clockCap q L N
  let ε:=Cstar*((Scales.eta q L N)^2+Md*S)
  have hε0:0≤ε:=mul_nonneg (zero_le_one.trans hCstar)
    (add_nonneg (sq_nonneg _) (mul_nonneg hMd.le hS.le))
  have hStageTime (σ:ℝ) (hs:σ∈Icc (0:ℝ) S):time 0 τ σ∈Icc (0:ℝ) T:=
    ⟨by simpa only [time,zero_add] using mul_nonneg hτ.le hs.1,
      by simpa only [hτS,zero_add,time] using mul_le_mul_of_nonneg_left hs.2 hτ.le⟩
  have hPhysical (σ:ℝ) (hs:σ∈Icc (0:ℝ) S) (i:Fin 4):
      ‖centroid (μ N i) (time 0 τ σ)-c_ (time 0 τ σ)‖≤d*((3+ε)*(K+σ)+1):=by
    have hκ:0<K+σ:=by linarith only [hK,hs.1]
    have hRefBounds:=SourceOutgoingReferenceNorms.bounds ha hK (fun t ht=>(hu t ht).2)
      (fun t ht=>(hu t ht).1) hA hV hU hC hR0 (Circle.exp ψ) σ hs.1
    have hRefMean:SourceRigidResidual.mean (z σ)=0:=
      (SourceArcCenteredReference.properties (Circle.exp ψ) (hu σ (ha.trans_le hs.1)).2
        (hu σ (ha.trans_le hs.1)).1).2.1
    have hBound:Cstar*((Scales.eta q L N)^2+Md*σ)≤ε:=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hMd.le)) (zero_le_one.trans hCstar)
    have hMidpoint:‖GeneralPairs.m₁ (y σ)-d⁻¹ •c_ (time 0 τ σ)-GeneralPairs.m₁ (z σ)‖+
        ‖GeneralPairs.m₂ (y σ)-d⁻¹ •c_ (time 0 τ σ)-GeneralPairs.m₂ (z σ)‖≤ε*(K+σ):=by
      calc
        _≤Cstar*((Scales.eta q L N)^2*(1+σ)+Md*(σ+σ^2)):=(hGrowth σ hs).2
        _=(Cstar*((Scales.eta q L N)^2+Md*σ))*(1+σ):=by ring
        _≤ε*(1+σ):=mul_le_mul_of_nonneg_right hBound (by linarith only [hs.1])
        _≤ε*(K+σ):=mul_le_mul_of_nonneg_left (by linarith only [hK]) hε0
    have hGeo:=hGeometry σ hs
    have hExtent:=SourceOutgoingConfigurationExtent.bound hRefMean hRefBounds.2.2.2
      hGeo.2.1.2.le hGeo.2.2.1.2.le hMidpoint i
    have hIdentity:centroid (μ N i) (time 0 τ σ)-c_ (time 0 τ σ)=
        d •(y σ i-d⁻¹ •c_ (time 0 τ σ)):=by
      have hScaleID:y σ i=d⁻¹ •centroid (μ N i) (time 0 τ σ):=(hMom σ hs i).2.2
      simp only [hScaleID,smul_sub,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    rw [hIdentity,norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left hExtent hd.le
  have hZzero:TransportedCanonicalReference.reference T Ω 0=0:=
    (TransportedCanonicalReference.bounds (q:=3) hT (by norm_num)
      hFlowT (hΩtr.restrict hT1) hΩ1 hΩTop
      (M:=(eLpNorm (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ) 1 volume).toReal+
        (eLpNorm (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ) (ENNReal.ofReal 3) volume).toReal) le_rfl).2.1
  have hMean0:SourceMeanCenter.center (μ N) 0=(Rn:Plane):=hMatching.2.1.symm.trans hMatching.2.2.1
  have hEntry:‖SourceMeanCenter.center (μ N) 0-(TransportedCanonicalReference.reference T Ω 0+(Rn:Plane))‖≤(0:ℝ):=by
    rw [hMean0,hZzero,zero_add,sub_self,norm_zero]
  have hRemote:=HierarchyExteriorReferenceEntryConfinementC1.bound hT hT1 hq hL hScale hδ hδmax hSmall
    (Nat.le_refl N) ⟨le_rfl,hT.le⟩ hFlowT (hΩtr.restrict hT1) hΩ1 hΩTop μ μ0
    (fun k _ i=>hTrT k i) (Eventually.of_forall (congrFun hPart))
    (fun k hk i=>(hTag k hk i).1) (fun k hk i=>(hTag k hk i).2.1)
    (fun k hk i=>(hTag k hk i).2.2.1) (fun k hk i=>(hTag k hk i).2.2.2.1)
    (fun i=>(hTag N le_rfl i).2.2.2.2.1) (hμT N le_rfl) hCarrierT 0 le_rfl
    (by positivity) hEntry
  have hMacroStage (σ:ℝ) (hs:σ∈Icc (0:ℝ) S) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
        (TransportedCanonicalReference.reference T Ω (time 0 τ σ)+(Rn:Plane)) (3*δ*Rn/4)→μ N i (time 0 τ σ) x=0:=by
    have hTauSigma:τ*σ≤1:=by simpa only [time,zero_add] using (hStageTime σ hs).2.trans hT1
    have hStage:d*σ≤d/τ:=by
      apply (le_div_iff₀ hτ).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hTauSigma hd.le]
    have hεBound:3+ε≤(25/8:ℝ):=by linarith only [hGrowthSmall]
    have hκ0:0≤K+σ:=by linarith only [hK,hs.1]
    have hWidth:(3+ε)*(K+σ)≤(25/8:ℝ)*(K+σ):=mul_le_mul_of_nonneg_right hεBound hκ0
    have hInternal:d*((3+ε)*(K+σ)+1+Rpair)≤((25/8:ℝ)*K+2)*d+(25/8:ℝ)*(d/τ):=by
      calc
        _≤d*((25/8:ℝ)*(K+σ)+2):=mul_le_mul_of_nonneg_left (by linarith only [hWidth,hRone]) hd.le
        _=((25/8:ℝ)*K+2)*d+(25/8:ℝ)*(d*σ):=by ring
        _≤((25/8:ℝ)*K+2)*d+(25/8:ℝ)*(d/τ):=add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hStage (by norm_num : (0:ℝ)≤25/8))
    have hRemoteHere:‖c_ (time 0 τ σ)-(TransportedCanonicalReference.reference T Ω (time 0 τ σ)+(Rn:Plane))‖≤
        136*Scales.h L^Scales.beta q*Rn:=by
      have hh:=(hRemote (time 0 τ σ) (hStageTime σ hs)).1
      have hPos:0≤136*Scales.h L^Scales.beta q*Rn:=by positivity
      have hRate:‖c_ (time 0 τ σ)-(TransportedCanonicalReference.reference T Ω (time 0 τ σ)+(Rn:Plane))‖≤
          (136*Scales.h L^Scales.beta q*Rn)*(τ*σ):=by
        simpa only [zero_add,sub_zero,time] using hh
      exact hRate.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hTauSigma hPos)
    have hCore:=((hBounds σ hs).2 i).2.2.2.2.2.2
    filter_upwards [hCore] with x hx hout
    by_contra hNonzero
    have hxCore:x∈Metric.closedBall (centroid (μ N i) (time 0 τ σ)) (d*(Rpair/2)):=by
      by_contra hn
      exact hNonzero (hx hn)
    have hxDist:‖x-centroid (μ N i) (time 0 τ σ)‖≤d*(Rpair/2):=by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hxCore
    apply hout
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hTri:‖x-(TransportedCanonicalReference.reference T Ω (time 0 τ σ)+(Rn:Plane))‖≤
        ‖x-centroid (μ N i) (time 0 τ σ)‖+
        ‖centroid (μ N i) (time 0 τ σ)-c_ (time 0 τ σ)‖+
        ‖c_ (time 0 τ σ)-(TransportedCanonicalReference.reference T Ω (time 0 τ σ)+(Rn:Plane))‖:=
      (norm_sub_le_norm_sub_add_norm_sub x (c_ (time 0 τ σ)) _).trans
        (add_le_add (norm_sub_le_norm_sub_add_norm_sub x (centroid (μ N i) (time 0 τ σ)) _) le_rfl)
    have hHalf:d*(Rpair/2)≤d*Rpair:=mul_le_mul_of_nonneg_left (by linarith only [hR]) hd.le
    have hδRn:0<δ*Rn:=mul_pos hδ hRn
    nlinarith only [hTri,hxDist,hPhysical σ hs i,hRemoteHere,hInternal,hScaleBudget,hHalf,hδRn]
  have hImpulse:=TriggeredHierarchyFiniteTagDataC1.initial_impulse p (u 0) he ψ N le_rfl
  refine ⟨fun t ht=>⟨hRef t ht,hcRef t ht⟩,⟨hImpulse.2.1,hImpulse.2.2⟩,hComparison,?_⟩
  dsimp only [StrictData]
  intro t ht
  let σ:=t/τ
  have hs:σ∈Icc (0:ℝ) S:=⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
  have hClockT:time 0 τ σ=t:=by dsimp only [time,σ];field_simp;ring
  have hCoreHalf:core N t≤d*(Rpair/2):=((hReg N le_rfl).1 t (hTime ht) _
    (mul_nonneg hd.le (half_pos hR).le)).mpr fun i=>by
      have hh:=((hBounds σ hs).2 i).2.2.2.2.2.2
      change ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ N i (time 0 τ σ)))
        (d*(Rpair/2))→μ N i (time 0 τ σ) x=0 at hh
      simpa only [hClockT] using hh
  have hMacroNow (i:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
      (Z t+(Rn:Plane)) (3*δ*Rn/4)→μ N i t x=0:=by
    have hh:=hMacroStage σ hs i
    rw [hClockT,hRef t ht] at hh
    exact hh
  have hMacroRadius:macroRadius N t≤3*δ*Rn/4:=((hReg N le_rfl).2.1 t (hTime ht) _
    (by positivity)).mpr hMacroNow
  have hGeo:=hGeometry σ hs
  have hYPhysical:y σ=(fun i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t))):=by
    funext i
    change center (CanonicalSpatialRescaling.density d 1 (μ N i (time 0 τ σ)))=_
    rw [hClockT]
  have hGeoNative:
      (ap<‖GeneralPairs.d₁ (y σ)‖ ∧ ‖GeneralPairs.d₁ (y σ)‖<2) ∧
      (ap<‖GeneralPairs.d₂ (y σ)‖ ∧ ‖GeneralPairs.d₂ (y σ)‖<2) ∧
      (K+σ)/4<‖GeneralPairs.q (y σ)‖ ∧ ‖GeneralPairs.q (y σ)‖<7*(K+σ):=
    ⟨hGeo.2.1,hGeo.2.2.1,hGeo.2.2.2.2.2,hGeo.2.2.2.2.1⟩
  rw [hYPhysical] at hGeoNative
  have hGeoPhysical:
      (ap<‖GeneralPairs.d₁ (fun i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t)))‖ ∧
        ‖GeneralPairs.d₁ (fun i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t)))‖<2) ∧
      (ap<‖GeneralPairs.d₂ (fun i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t)))‖ ∧
        ‖GeneralPairs.d₂ (fun i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t)))‖<2) ∧
      (K+t/τ)/4<‖GeneralPairs.q (fun i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t)))‖ ∧
      ‖GeneralPairs.q (fun i=>center (CanonicalSpatialRescaling.density d 1 (μ N i t)))‖<7*(K+t/τ):=
    hGeoNative
  refine ⟨?_,hMacroNow,hCoreHalf.trans_lt (mul_lt_mul_of_pos_left (half_lt_self hR) hd),?_,
    hGeoPhysical.1,hGeoPhysical.2.1,hGeoPhysical.2.2.1,hGeoPhysical.2.2.2⟩
  · intro i
    have hh:=hPhysical σ hs i
    dsimp only [c_] at hh
    rw [hClockT,hcRef t ht] at hh
    exact hh
  · have hδRn:0<δ*Rn:=mul_pos hδ hRn
    nlinarith only [hMacroRadius,hδRn]

end EulerLean.Patch.TriggeredHierarchyTopImprovementOnPrefixC1

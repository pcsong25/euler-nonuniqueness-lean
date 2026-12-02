import EulerLean.Patch.HierarchyQuietOtherStopsC1
import EulerLean.Patch.TriggeredHierarchyFiniteTagDataC1
import EulerLean.Patch.SourceQuietChartPaths
import EulerLean.Vortex.SourceQuietChartInterior
import EulerLean.Patch.SourceChartPhysicalPairGapC1
import EulerLean.Patch.SourceOutgoingQueryGapsC1
import EulerLean.Patch.SourceCenteredCarrierScalingC1
import EulerLean.Patch.TransportedCanonicalReferenceRestrictionC1
import EulerLean.Euler.IntervalFlowRestriction

/-!
# Actual lower improvements on an original mixed triggered prefix

Printed28--35,41--42,69. A quiet chart is imposed ONLY at strictly lower
indices; the top has its actual outgoing pair/core monitors. Their true
active gaps provide the ordinary single-observed source engine's hSame.
ONE quiet factory fixes its constants before the original history. Its
cofinal selector is used last above genuine all-later scalar thresholds.
Weak closed stops are a-priori hypotheses here, not future conclusions.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyLowerImprovementOnPrefixC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic Vortex
open ConfigurationField SourceNormalizationJetsC1 MaterialStreamHessian HierarchySourceConcentrationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- Actual full single-observed conclusion; this is an OUTPUT only. -/
def ImprovementData (q L δ rn C C0 T:ℝ) (n:ℕ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (Ω:ℝ→Plane→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let O:=fun s=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ s)
  let Z:=TransportedCanonicalReference.reference 1 Ω
  let γ:=fun s=>CenteredChart.axesCLM (fun j=>ClusterCorrectedTransport.centers ν j s)
  let A:=fun s=>Intrinsic.A (γ s).1.1 (γ s).1.2
  let U:=fun s=>ContinuousUnstableObservable.value (γ s).1
  let V:=fun s=>CanonicalQuietStopMonitorsC1.stableValue (γ s).1
  let ξ:=fun s=>(γ s).2
  AbsolutelyContinuousOnInterval O 0 S ∧
    Integrable (LiteralNormSourceSupport.budget rn strength ν Vn O)
      ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    (∀ σ∈Icc (0:ℝ) S,
      BddAbove (SourceRotationBudget.instantaneous rn ν Vn O '' Icc (0:ℝ) σ) ∧
      SourceRotationBudget.total σ rn strength ν Vn O<C0 ∧
      ExtendedSourceRotationBudget.total σ rn strength ν Vn O<ENNReal.ofReal C0) ∧
    Concentration (Scales.eta q L n) rn C S ν un ∧
    AbsolutelyContinuousOnInterval A 0 S ∧ AbsolutelyContinuousOnInterval U 0 S ∧
    AbsolutelyContinuousOnInterval V 0 S ∧
    (∀s∈Icc (0:ℝ) S,
      |A s-1|<1/32 ∧ |V s|<1/32 ∧ ‖ξ s‖<1/32 ∧
      C*SupportScale.polynomialRadius (Scales.eta q L n) s<rn/2 ∧
      ∀j:Fin 4,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (ClusterCorrectedTransport.centers ν j s) (rn/2)→ν j s x=0) ∧
  ∀t∈Icc (0:ℝ) T,
    ‖SourceMeanCenter.center (μ n) t-Z t-(Scales.R L n:Plane)‖≤δ*Scales.R L n/4 ∧
    (∑ j,variance (μ n j t))≤4*C*(Scales.a q L n)^2 ∧
    ∀j:Fin 4,
      (Integrable (fun x:Plane=>μ n j t x • x) volume ∧
        Integrable (fun y:Plane=>ν j (t/τ) y • y) volume ∧
        ClusterCorrectedTransport.centers ν j (t/τ)=d⁻¹ • ClusterCorrectedTransport.centers (μ n) j t) ∧
      (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (ClusterCorrectedTransport.centers (μ n) j t) (d*rn)→μ n j t x=0) ∧
      (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L n:Plane))
        (3*δ*Scales.R L n/4)→μ n j t x=0) ∧
      SourceEssentialSupport.essentialSupport (μ n j t)⊆
        Metric.ball (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n)

theorem exists_constants {q Cfr rn ap:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (ε δ:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64) (degrees:Finset ℕ):
    let C0:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda
    ∃ η₀>0,η₀<1 ∧ ∃ C≥1,
    let Cvar:=2*C
    let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∀ L₀ : ℝ, ∃ L:ℝ,L₀≤L ∧ Real.log 8≤L ∧ Real.log 2≤3*Scales.alpha q*L ∧
      (∀ n:ℕ,0<Scales.eta q L n ∧ Scales.eta q L n<η₀ ∧ Scales.eta q L n<1) ∧
      (∀ n:ℕ,4*(Scales.d q L n*rn)<δ*Scales.R L n) ∧ Scales.ScaleMarginsAt q L ∧
      (∀ m∈degrees,Scales.varianceMarginSup q L m<ε) ∧ Scales.distanceMarginSup q L<ε ∧
      (∑' n:ℕ,Scales.tau q L n*(1+Scales.ell q L n))<ε ∧
      (∀ n:ℕ,BRef*Scales.ReferenceBox.width q L n<1/16) ∧
      (∀ n:ℕ,Scales.a q L n+2*Scales.d q L n≤δ*Scales.R L n/2) ∧
      (∀ n:ℕ,
        ((136+8*HierarchySourceMidpointScaleC1.offsetConstant Cvar)*
          Scales.h L^Scales.beta q*Scales.R L n+
          33792*Cvar*(Scales.d q L n/Scales.tau q L n)*(Scales.eta q L n)^2≤
            δ*Scales.R L n/4) ∧
        ((2+rn)*Scales.d q L n≤δ*Scales.R L n/2)) ∧
      ∀{N:ℕ}{hq0:1<q},∀p:Parameters q L BRef N,∀v:VortexState,
      ∀{e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L BRef p v ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p v e→∀ψ K Rpair T:ℝ,
      16≤K→0<Rpair→Rpair≤ap/8→0<T→T≤1→
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
      let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L BRef p v ψ
      let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
      let Z:=TransportedCanonicalReference.reference 1 Ω
      let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (ClusterCorrectedTransport.centers (μ k))
      let macroRadius:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F
        (fun _ t=>Z t+(Scales.R L k:Plane))
      let axes:=fun k t=>CenteredChart.axesCLM (fun j=>center
        (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))
      (∀t∈Icc (0:ℝ) T,∀k≤N,macroRadius k t≤δ*Scales.R L k)→
      (∀t∈Icc (0:ℝ) T,∀k<N,
        axes k t∈SourceQuietChartClosure.sourceBox ∧ core k t≤Scales.d q L k*(rn/2) ∧
        (∑j:Fin 4,variance (μ k j t))≤8*C*(Scales.a q L k)^2 ∧
        |ContinuousUnstableObservable.value (axes k t).1|≤BRef*Scales.ReferenceBox.width q L k)→
      (∀t∈Icc (0:ℝ) T,
        let y:=fun i=>center (CanonicalSpatialRescaling.density (Scales.d q L N) 1 (μ N i t))
        core N t≤Scales.d q L N*Rpair ∧
        ap≤‖GeneralPairs.d₁ y‖ ∧ ‖GeneralPairs.d₁ y‖≤2 ∧
        ap≤‖GeneralPairs.d₂ y‖ ∧ ‖GeneralPairs.d₂ y‖≤2 ∧
        (K+t/Scales.tau q L N)/4≤‖GeneralPairs.q y‖)→
      (∀k<N,ImprovementData q L δ rn C C0 T k μ Ω) ∧
      ∀t∈Icc (0:ℝ) T,∀k<N,
        axes k t∈interior SourceQuietChartClosure.sourceBox ∧ core k t<Scales.d q L k*(rn/2) ∧
        macroRadius k t<δ*Scales.R L k ∧ (∑j:Fin 4,variance (μ k j t))<8*C*(Scales.a q L k)^2:=by
  dsimp only
  classical
  have hrnmax':rn≤1/32:=by linarith only [hrnmax,hapmax]
  obtain ⟨η0,hη0,hη01,C,hC,hAll⟩:=HierarchyQuietOtherStopsC1.exists_constants
    hq hCfr (ap/2) ε δ rn (half_pos hap) (by linarith only [hapmax]) hε hδ hδmax hrn hrnmax' degrees
  refine ⟨η0,hη0,hη01,C,hC,?_⟩
  intro L0
  obtain ⟨L,hLower,hL8,hL2,hEta,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hActual⟩:=hAll L0
  refine ⟨L,hLower,hL8,hL2,hEta,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,?_⟩
  intro N hq0 p v e he ψ K Rpair T hK hRp hRpmax hT hT1
  let Ω:=(e ψ).vorticity
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L
    (HierarchyQuietUnstableFacesC1.referenceConstant (2*C)) p v ψ
  let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let Z:=TransportedCanonicalReference.reference 1 Ω
  let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (ClusterCorrectedTransport.centers (μ k))
  let macroRadius:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F
    (fun _ t=>Z t+(Scales.R L k:Plane))
  let axes:=fun k t=>CenteredChart.axesCLM (fun j=>center
    (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))
  intro hMacro hLowerStop hTopStop
  obtain ⟨hflow,hΩtr,hΩ1,hΩTop,hPart,htr,hTag,_⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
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
      (hLowerStop t ht k hk).2.1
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
  have hTopGap (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),μ N i t x≠0→∀j∈Finset.univ.erase i,
        ∀ᵐy∂(volume:Measure Plane),μ N j t y≠0→(ap/2)*Scales.d q L N≤‖x-y‖:=by
    let d:=Scales.d q L N
    let τ:=Scales.tau q L N
    let D:=(K+t/τ)/4
    let y:=fun j=>center (CanonicalSpatialRescaling.density d 1 (μ N j t))
    have hd:0<d:=Scales.d_pos q L N
    have hD:4≤D:=by have hh:=div_nonneg ht.1 (Scales.tau_pos q L N).le;dsimp only [D,τ];linarith only [hK,hh]
    have hCore:=((hReg N le_rfl).1 t (hTime ht) _ (mul_pos hd hRp).le).mp (hTopStop t ht).1
    have hID:(fun j:Fin 4=>d⁻¹ •(TransportMoment.centroid (μ N j) t-(0:Plane)))=y:=by
      funext j
      simpa only [d,y,sub_zero,TransportMoment.centroid,CorrectedEnergyStatic.center] using
        ((hReg N le_rfl).2.2 t (hTime ht) j).2.2.symm
    have hh:=SourceOutgoingQueryGapsC1.at_time hd hD hap hapmax hRp.le hRpmax hflow (μ N) (μ0 N)
      (htr N) (fun j=>(hTag N le_rfl j).2.1) t (hTime ht) 0 hCore (by
        dsimp only
        rw [hID]
        exact ⟨(hTopStop t ht).2.2.2.2.2,(hTopStop t ht).2.1,(hTopStop t ht).2.2.1,
          (hTopStop t ht).2.2.2.1,(hTopStop t ht).2.2.2.2.1⟩)
    simpa only [div_mul_eq_mul_div] using hh.2.2.2 i
  have hSame (n:ℕ) (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (k:ℕ)
      (hk:k∈(Finset.range (N+1)).erase n) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),μ k i t x≠0→∀j∈Finset.univ.erase i,
        ∀ᵐy∂(volume:Measure Plane),μ k j t y≠0→(ap/2)*Scales.d q L k≤‖x-y‖:=by
    have hkN:k≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))
    by_cases hkn:k<N
    · exact hLowerGap k hkn t (Ioo_subset_Icc_self ht) i
    · have hkEq:k=N:=Nat.le_antisymm hkN (Nat.le_of_not_gt hkn)
      subst k
      exact hTopGap t (Ioo_subset_Icc_self ht) i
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
  have hEach (n:ℕ) (hn:n<N):ImprovementData q L δ rn C
      (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) T n μ Ω:=by
    let τ:=Scales.tau q L n
    let S:=Icc (0:ℝ) (T/τ)
    let ζ:=fun s=>axes n (τ*s)
    have hτ:0<τ:=Scales.tau_pos q L n
    have hClock (s:ℝ):time 0 τ s=τ*s:=zero_add _
    have hTimeS (s:ℝ) (hs:s∈S):τ*s∈Icc (0:ℝ) T:=
      ⟨mul_nonneg hτ.le hs.1,(by simpa only [mul_comm] using (le_div_iff₀ hτ).mp hs.2)⟩
    have hζ:∀s∈S,ζ s∈SourceQuietChartClosure.sourceBox:=fun s hs=>(hLowerStop _ (hTimeS s hs) n hn).1
    obtain ⟨θ,hCoords⟩:=SourceQuietChartPaths.exists_phase ζ S hζ
    let A:=fun s=>Intrinsic.A (ζ s).1.1 (ζ s).1.2
    let U:=fun s=>ContinuousUnstableObservable.value (ζ s).1
    let V:=fun s=>CanonicalQuietStopMonitorsC1.stableValue (ζ s).1
    let ξ:=fun s=>(ζ s).2
    have hUbox (s:ℝ) (hs:s∈S):|U s|≤HierarchyQuietUnstableFacesC1.referenceConstant (2*C)*Scales.ReferenceBox.width q L n:=
      (hLowerStop _ (hTimeS s hs) n hn).2.2.2
    have hDisk (i:Fin 4):μ0 n i=ᵐ[volume]InitialClusterEnergy.translatedDensity (Scales.a q L n)
        ((Scales.R L n:Plane)+Scales.d q L n •CenteredGeometry.configuration 1
          (p.val ⟨n,Nat.lt_succ_of_le hn.le⟩) 0 0 0 i):=by
      have hh:=(TriggeredHierarchyInitialData.lower_initial_eq p v ψ ⟨n,Nat.lt_succ_of_le hn.le⟩ hn i).2
      exact Eventually.of_forall fun x=>by
        dsimp only [μ0,TriggeredHierarchyFiniteTagDataC1.initialTag]
        rw [dif_pos hn.le,hh]
        rfl
    have hResult:=hActual hT hT1 hn.le hFlowT (hΩtr.restrict hT1) hΩ1 hΩTop μ μ0
      (fun k _ i=>hTrT k i) (Eventually.of_forall (congrFun hPart))
      (fun k hk i=>(hTag k hk i).1) (fun k hk i=>(hTag k hk i).2.1)
      (fun k hk i=>(hTag k hk i).2.2.1) (fun k hk i=>(hTag k hk i).2.2.2.1)
      (fun k hk i=>(hTag k hk i).2.2.2.2.1) hμT hCarrierT (hSame n)
      (fun t ht=>(hLowerStop t ht n hn).2.2.1)
      (p.val ⟨n,Nat.lt_succ_of_le hn.le⟩) 0
      ((p.property _).trans (hBox n).le) hDisk
      (by intro s hs i;simpa only [SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,time,zero_add] using
        hNormCore n hn _ (hTimeS s hs) i)
      A U V θ ξ (fun s hs=>(hCoords s hs).1) hUbox (fun s hs=>(hCoords s hs).2.2.1)
      (fun s hs=>(hCoords s hs).2.2.2.1) (fun s hs=>by
        simpa only [ζ,axes,τ,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,time,zero_add]
          using (hCoords s hs).2.2.2.2)
    dsimp only [ImprovementData]
    dsimp only [A,U,V,ξ,ζ,axes,τ] at hResult
    simp only [SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,time,zero_add] at hResult ⊢
    refine ⟨hResult.1,hResult.2.1,hResult.2.2.1,hResult.2.2.2.1,
      hResult.2.2.2.2.1,hResult.2.2.2.2.2.1,hResult.2.2.2.2.2.2.1,hResult.2.2.2.2.2.2.2.1,?_⟩
    intro t ht
    simpa only [hRef t ht] using hResult.2.2.2.2.2.2.2.2 t ht
  refine ⟨hEach,?_⟩
  intro t ht n hn
  have hh:=hEach n hn
  dsimp only [ImprovementData] at hh
  obtain ⟨_,_,_,hCon,_,_,_,hShape,hPhysical⟩:=hh
  let τ:=Scales.tau q L n
  let s:=t/τ
  have hτ:0<τ:=Scales.tau_pos q L n
  have hs:s∈Icc (0:ℝ) (T/τ):=⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
  have hClock:time 0 τ s=t:=by dsimp only [time,s];field_simp;ring
  have hShapeT:=hShape s hs
  have hMem:axes n t∈SourceQuietChartClosure.sourceBox:=(hLowerStop t ht n hn).1
  have hTrace:=SourceQuietChartPaths.coordinates hMem
  have hInt:axes n t∈interior SourceQuietChartClosure.sourceBox:=by
    apply SourceQuietChartInterior.mem_interior hMem
    · exact (show |Intrinsic.A (axes n t).1.1 (axes n t).1.2-1|<1/32 by
        simpa only [axes,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,τ,hClock] using hShapeT.1).trans (by norm_num : (1/32:ℝ)<1/16)
    · rw [←hTrace.1]
      exact (hLowerStop t ht n hn).2.2.2 |>.trans_lt (hBox n)
    · rw [←hTrace.2.1]
      exact (show |CanonicalQuietStopMonitorsC1.stableValue (axes n t).1|<1/32 by
        simpa only [axes,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,τ,hClock] using hShapeT.2.1).trans (by norm_num : (1/32:ℝ)<1/16)
    · exact (show ‖(axes n t).2‖<1/32 by
        simpa only [axes,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,τ,hClock] using hShapeT.2.2.1).trans (by norm_num : (1/32:ℝ)<1/16)
  let R:=C*SupportScale.polynomialRadius (Scales.eta q L n) s
  have hR:0≤R:=by
    dsimp only [R,SupportScale.polynomialRadius]
    have hC0:0≤C:=zero_le_one.trans hC
    have hηpos:=Scales.eta_pos q L n
    have hspos:0<1+s:=by linarith only [hs.1]
    positivity
  have hNorm (j:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
      (center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ n j t))) R→
        CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ n j t) x=0:=by
    simpa only [SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,τ,hClock,R] using
      (hCon.1 s hs j).2.2.2.2.2.2.1
  have hCore:core n t≤Scales.d q L n*R:=((hReg n hn.le).1 t (hTime ht) _
    (mul_nonneg (Scales.d_pos q L n).le hR)).mpr fun j=>
      (SourceCenteredCarrierScalingC1.properties (r:=R) (Scales.d_pos q L n)
        (hNowTop n hn.le j t ht) (hCarrier t ht n hn.le j)).2.2.2.mpr (hNorm j)
  have hMacroNow:macroRadius n t≤3*δ*Scales.R L n/4:=((hReg n hn.le).2.1 t (hTime ht) _
    (by have hRn:=Scales.R_pos L n;positivity)).mpr fun j=>(hPhysical t ht).2.2 j |>.2.2.1
  have hVar:(∑j:Fin 4,variance (μ n j t))≤4*C*(Scales.a q L n)^2:=(hPhysical t ht).2.1
  have hVarPos:0<C*(Scales.a q L n)^2:=mul_pos (lt_of_lt_of_le zero_lt_one hC) (sq_pos_of_pos (Scales.a_pos q L n))
  refine ⟨hInt,hCore.trans_lt (mul_lt_mul_of_pos_left hShapeT.2.2.2.1 (Scales.d_pos q L n)),?_,?_⟩
  · exact hMacroNow.trans_lt (by have hRn:=Scales.R_pos L n;nlinarith only [hδ,hRn])
  · nlinarith only [hVar,hVarPos]

end EulerLean.Patch.TriggeredHierarchyLowerImprovementOnPrefixC1

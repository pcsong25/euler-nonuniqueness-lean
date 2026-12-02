import EulerLean.Patch.SelectedFinePhaseComparisonC1

/-! Composition at the SAME chosen selected phase and graph.
ONE existing shape query is retained ENTIRE before the new phase output.
The actual coordinate packet is extracted from old26, not a new premise.
No selected factory, threshold, family or independent witness is chosen. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedFinePhaseSameCapHelper
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyQuietSelectedAlignedMeanC1 SelectedFineTriangularComparisonHelper
open SelectedFineTriangularWeightedRemainderHelper QuietHierarchyEulerParameterFamily
open SelectedFineTriangularSameCapHelper SelectedFinePhaseComparisonHelper
open scoped ENNReal Topology

/-- The entire inferred proposition of an already-proved output, not True. -/
private def proofProposition {P:Prop} (_h:P):Prop:=P

theorem phase_from_same_selected_shape_cap
    {Cf Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy
      CphaseLower Ccompare Cproj Cp Cchart Cpatch Λ Cgraph τStar J Cphase Cres Cquad Clinear
      Cscaled Cevt CpatchQ epsilon:ℝ}
    (hCf:0<Cf) (hJac:ShapeJacobianBounds Cf) (hCqShape:0≤CqShape)
    (hCqPhase:0<CqPhase) (hL:0≤L)
    (hStatic:CoarseInternalQuadraticCapability Ccentral CqShape CqPhase)
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁
      (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁
      (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hCap:SelectedAlignedFineSharpPatchCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction
      Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch Λ Cgraph τStar J
      Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ epsilon N p u eQ eT)
    (ψ:ℝ) (n:Fin (N+1)) (hn:(n:ℕ)<N) (T:ℝ) (hT:0<T) (hEnd:T≤1):
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    ∀(hMacro:∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
        (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)
      (hBox:∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM
        (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)
      (hCore:∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)
      (hHighGap:∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
        (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)
      (hHighCore:∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64)),
    let hQuery:=hCap ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
    let Φ:=Classical.choose hQuery
    let hΦ:=Classical.choose_spec hQuery
    let G:=Classical.choose hΦ.2.2.2
    let hShape:=weighted_from_same_selected_cap hCf hJac hCqShape hL hStatic
      hCap ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
    proofProposition hShape ∧
    Φ=Classical.choose (hCap ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore) ∧
    G=Classical.choose (Classical.choose_spec
      (hCap ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore)).2.2.2 ∧
    ∀(t:ℝ)(ht:t∈Ioo (0:ℝ) T)(tinObs sObs:ℝ)
      (hObs:time tinObs (Scales.tau q L n) sObs=t)
      (hClock:∀j:Fin (n:ℕ),t/Scales.tau q L j≤τStar),
    let hCurrent:=hShape.2.2.2 t ht tinObs sObs hObs hClock
    proofProposition hCurrent ∧
    ActualParameterJetsData q L T n N Ω μ Φ ∧
    ScaledQueryData q L 0 (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)) ∧
    ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G ∧
    ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
    ActualFinePatchSizeData q L (2*rn) t n Ω μ ∧
    FinePhaseJetData q L t tinObs sObs n N Ω μ Φ ∧
    FinePhaseRemainderData CqPhase CphaseLower Cevt Cy q L (1/4) Λ t n N Ω μ Φ G:=by
  dsimp only
  intro hMacro hBox hCore hHighGap hHighCore
  let hQuery:=hCap ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  let Φ:=Classical.choose hQuery
  let hΦ:=Classical.choose_spec hQuery
  let G:=Classical.choose hΦ.2.2.2
  let hShape:=weighted_from_same_selected_cap hCf hJac hCqShape hL hStatic
    hCap ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  -- These are the literal110 witnesses, so no family/graph uniqueness is needed.
  have hPhiLiteral:Φ=Classical.choose
      (hCap ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore):=rfl
  have hGLiteral:G=Classical.choose (Classical.choose_spec
      (hCap ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore)).2.2.2:=rfl
  have hActual:ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G:=
    (hShape.2.2.1).1.2.1
  refine ⟨hShape,hPhiLiteral,hGLiteral,?_⟩
  intro t ht tinObs sObs hObs hClock
  let hCurrent:=hShape.2.2.2 t ht tinObs sObs hObs hClock
  have hJets:ActualParameterJetsData q L T n N Ω μ Φ:=hCurrent.2.1
  have hScaled:ScaledQueryData q L 0 (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)):=hCurrent.2.2.1
  have hLower:ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G:=hCurrent.2.2.2.1
  have hPatch:ActualFinePatchSizeData q L (2*rn) t n Ω μ:=hCurrent.2.2.2.2.1
  have hParam (h:Fin 2):
      (actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
        FullChartSmooth.inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t):=by
    have hRows:=(hShape.2.1).2.2.1 t (Ioo_subset_Icc_self ht) h (Fin.last n)
    have hBothFirst:=hRows.1
    exact hRows.2
  exact ⟨hCurrent,fine_phase_comparison_at hCqPhase.le hL hStatic hn.le Ω μ Φ G
    hJets hScaled hLower hActual hPatch ht hObs hClock hParam⟩

end EulerLean.Patch.SelectedFinePhaseSameCapHelper

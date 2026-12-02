import EulerLean.Patch.OriginalReceiverStoppedHistory
import EulerLean.Patch.HierarchyQuietSelectedFineSharpPatchC1

/-! The original cofinal hierarchy supplies the fine and coarse
comparison on one set of material charts and one set of graph paths. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedPresectionOriginalRows
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField CorrectedEnergyStatic
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedCoarseSlopeC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedAlignedMeanC1
open WeightedWienerSpace
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- All current tags are nonnegative at each physical time by
invertible, measure-preserving transport of the original disks. -/
theorem positive_tags {q L B δ rn CQ : ℝ} {N : ℕ} {hq₀ : 1 < q}
    (p : Parameters q L B N) (v : VortexState)
    (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ))
    (hQ : QuietData q L B δ rn CQ N eQ p) (hTag : TriggeredHierarchyEulerParameterFamily.TagData p v eT) (ψ : ℝ) :
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ
    ∀ t ∈ Icc (0:ℝ) 1, ∀ h j, j ≤ N → ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ h j i t x := by
  obtain ⟨hFQ,_,_,_,_,hTrQ,hPQ,_⟩ := QuietHierarchyFiniteTagDataC1.properties hQ.2.1 hQ.2.2.2.2.2.2.2.2.1 p
  obtain ⟨hFT,_,_,_,_,hTrT,hPT,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v hTag ψ
  dsimp only
  intro t ht h j hj i
  fin_cases h
  · exact (ActiveTransportTransfer.properties_of_original_transport (hFQ.inverse_at t ht) (hTrQ j i t ht)
      (memLp_one_iff_integrable.mp (hPQ j hj i).1) (hPQ j hj i).2.2.1).2.1
  · exact (ActiveTransportTransfer.properties_of_original_transport (hFT.inverse_at t ht) (hTrT j i t ht)
      (memLp_one_iff_integrable.mp (hPT j hj i).1) (hPT j hj i).2.2.1).2.1

/-- Recover continuity of the actual coarse maximum from the complete physical discrepancy and the closed fine charts. -/
theorem coarse_continuous {q L κ Λ T : ℝ} {n : ℕ}
    {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ} {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    {G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ}
    (hClosed : ClosedParameterData q L T n μ Φ)
    (hW : ContinuousOn (PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G) (Icc 0 T)) :
    ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc 0 T) := by
  let P := fun (h : Fin 2) => actualParameters q L (μ h) n (Φ (Fin.last n) h)
  have hp (h : Fin 2) : ContinuousOn (P h) (Icc 0 T) := ((hClosed (Fin.last n)).1 h).2
  have hX : ContinuousOn (fun t => (positionRatio q L n)⁻¹ • ((P 1 t).2.2-(P 0 t).2.2)) (Icc 0 T) :=
    (continuousOn_const (c:=(positionRatio q L n)⁻¹)).smul ((hp 1).snd.snd.sub (hp 0).snd.snd)
  apply (hW.sub (((hp 1).sub (hp 0)).norm.add hX.norm)).congr
  intro t _
  change _ = (‖P 1 t-P 0 t‖+_+coordinateMaximum q L κ Λ μ n Φ G t)-(‖P 1 t-P 0 t‖+_)
  abel

/-- Query the existing cofinal family's simultaneous comparison
once on the given stopped physical interval. The two charts and
coarser graph functions in all conclusions are the same witnesses. -/
theorem on_stopped_interval
    {q L B δ rn ap CQ Cs Cp Cc Ccentral Cqs Cqp Cfine Csh Cph Caction Cshape
      Cy CphaseLower Ccompare Cproj CpMean Cchart Cpatch Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ ε : ℝ}
    {N n : ℕ} {hq₀ : 1 < q} (hn : n < N) (hStar : 0 ≤ τStar)
    (p : Parameters q L B N) (u : ℝ → VortexState)
    (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hQuiet : QuietData q L B δ rn CQ N eQ p) (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hMatch : LowerMatchingData q L B N p u eQ eT)
    (hCap : SelectedAlignedFineSharpPatchCapability Cs Cp Cc Ccentral Cqs Cqp Cfine Csh Cph Caction Cshape q L B δ rn ap
      Cy CphaseLower Ccompare Cproj CpMean Cchart Cpatch Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ ε N p u eQ eT)
    (ψ : ℝ) {T : ℝ} (hT₀ : 0 < T) (hT : T ≤ 1) :
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun w => canonicalVelocity (Ω 1 w))
    let Z := TransportedCanonicalReference.reference 1 (Ω 1)
    let core := fun k => SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (centers (μ 1 k))
    let M := 7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ k) F
      (fun _ z => Z z+(R L k:Plane)) w ≤ δ*R L k) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ n, CenteredChart.axesCLM (fun i => center (density (d q L k) 1 (μ 1 k i w))) ∈ SourceQuietChartClosure.sourceBox) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ n, core k w ≤ d q L k*rn) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ N, n < k → ∀ i j : Fin 4, j ≠ i → (ap/2)*d q L k ≤ ‖centers (μ 1 k) i w-centers (μ 1 k) j w‖) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ N, n < k → core k w ≤ d q L k*(ap/64)) →
    ∃ (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
      (∀ (j : Fin (n+1)) (h : Fin 2), PhaseWitnessData q L δ 0 (T/tau q L j) Cphase Cres j N (Ω h) (μ h) (Φ j h)) ∧
      (∀ j : Fin (n+1), ActualReceiverCenteredPaths.ChartRows q L T j μ (Φ j)) ∧
      GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8) M Cgraph τStar J CpMean Cchart Cpatch Cproj Cy CphaseLower Ccompare
        (by norm_num) (fun _=>N) strength Ω μ n G ∧
      ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
      ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G ∧
      GraphSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
      ActualParameterJetsData q L T n N Ω μ Φ ∧ ClosedParameterData q L T n μ Φ ∧
      PaidFullGradientCoordinateData q L T (1/4) Λ τStar Cy Cfine (fun _=>N) μ n Φ G ∧
      CurrentGradientPaidSlopeData Cs Cp Cc Ccentral Cqs Cqp Clinear Cfine Csh Cph Caction Cpatch Cy M Cgraph q L T (1/4) Λ τStar n N Ω μ Φ G ∧
      FineConfigurationData Cc q L T n μ Φ ∧ SelectedSharpFinePatchData q L rn T n N Ω μ ∧
      PresectionEntryDiscrepancy.size q L (1/4) Λ n μ Φ G 0=0 ∧
      ∀ (_hClock : ∀ j : Fin n, T/tau q L j ≤ τStar),
        ContinuousOn (coordinateMaximum q L (1/4) Λ μ n Φ G) (Icc 0 T) ∧
        ContinuousOn (PresectionEntryDiscrepancy.size q L (1/4) Λ n μ Φ G) (Icc 0 T) ∧
        ∀ S, tau q L n*S ≤ T → ContinuousOn (fun s => PresectionEntryDiscrepancy.size q L (1/4) Λ n μ Φ G (tau q L n*s)) (Icc 0 S) := by
  dsimp only
  intro hMacro hBox hCore hGap hHigh
  let nf : Fin (N+1) := ⟨n,Nat.lt_succ_of_lt hn⟩
  obtain ⟨Φ,hGiven,_,hRows,G,hG,hSharp⟩ := hCap ψ nf hn T hT₀ hT hMacro hBox hCore hGap hHigh
  obtain ⟨hGraph,hActual,_,hShape,hGSl,_,_,_,hJets,hClosed,_,_,_,hPaid,_,_,hSlope,hConfig,_⟩ := hG
  have hPhase := fun (j : Fin (n+1)) => (hGiven j).1
  have hDonor := hGraph.1.1.1
  have hZ := PresectionEntryDiscrepancy.initial hn hT₀.le hStar (by norm_num : (0:ℝ)<1/4) p u eQ eT hMatch ψ Φ G hPhase hDonor
  refine ⟨Φ,G,hPhase,(fun j t ht h => hRows t ht h j),hGraph,hActual,hShape,hGSl,hJets,hClosed,hPaid,hSlope,hConfig,hSharp,hZ,?_⟩
  intro hClock
  obtain ⟨_,hW,hA⟩ := OriginalReceiverStoppedHistory.anchored hn hT₀.le hT hStar (by norm_num : (0:ℝ)<1/4)
    p u eQ eT hQuiet hTag hMatch ψ Φ G hPhase hClosed hDonor hClock
  exact ⟨coarse_continuous hClosed hW,hW,hA⟩

end EulerLean.Patch.SelectedPresectionOriginalRows

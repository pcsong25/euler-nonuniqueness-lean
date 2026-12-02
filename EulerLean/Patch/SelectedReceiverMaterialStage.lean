import EulerLean.Patch.SelectedInheritedReceiverEstimate
import EulerLean.Patch.OriginalFineWeightedFeedback

/-! The original selected finite family and the inherited receiver
comparison at printed p. 55. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedReceiverMaterialStage
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CorrectedEnergyStatic CanonicalSpatialRescaling ClusterCorrectedTransport
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedCoarseSlopeC1
open HierarchyQuietSelectedLowerGraphSlopeC1 SelectedFineTriangularWeightedRemainderHelper
open ActivatedLargerObserverTailBounds PresectionDonorCoverage PresectionReceiverTail PresectionComparisonClock WeightedWienerSpace
open QuietHierarchyEulerParameterFamily (Parameters)
open HierarchyQuietSelectedAlignedMeanC1 HierarchyMatchedLowerGradientBoundC1
open ActivatedDeepGradientTails HierarchyQuietSelectedStableRateC1 ReceiverMaterialSupremum ReceiverFineWeightedIntegral
open scoped ENNReal Topology

/-- Select the physical charts once on the longer interval. Their
inherited value and all fine weighted prefixes then use the same
material witnesses as the coarser center, chart, and graph equations. -/
theorem on_original_family
    {q B δ rn ap K Cgeo CQ Cf Ccentral Cshape Cqs CphaseLower Cqp Cy Cg CpMean
      Csh Cph Caction Cpatch Cs Cp Cc Clinear Cfine τStar : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32) (hap : 0 < ap)
    (hK : 16 ≤ K) (hGeo : 0 ≤ Cgeo) (hCQ : 1 ≤ CQ) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf)
    (hShape : 0 ≤ Cshape) (hqs : 0 ≤ Cqs) (hPhaseL : 0 ≤ CphaseLower) (hqp : 0 ≤ Cqp) (hy : 0 ≤ Cy)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) (hCg : 0 ≤ Cg)
    (hMean : 0 ≤ CpMean) (hSh : 0 ≤ Csh) (hPh : 0 ≤ Cph) (hAct : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch)
    (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc) (hCentral : 0 ≤ Ccentral) (hLinear : 0 ≤ Clinear)
    (hFineC : 0 ≤ Cfine) (hStar : 0 < τStar) :
    ∃ CfineRow ≥ (1:ℝ), ∀ tol > (0:ℝ), ∀ entry > (0:ℝ), ∀ Csched ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {Cb ε η₀ Λ Cproj Ccompare J Cchart Cphase Cres Cquad Cscaled Cevt CpatchQ : ℝ} {N : ℕ} {hq₀ : 1 < q},
    ∀ (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT →
    QuietStableData q L (2*CQ) Cb N (QuietHierarchyInitialCarrier.tag eQ p) →
    SelectedAlignedFineSharpPatchCapability Cs Cp Cc Ccentral Cqs Cqp Cfine Csh Cph Caction Cshape q L B δ rn ap
      Cy CphaseLower Ccompare Cproj CpMean Cchart Cpatch Λ Cg τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ ε N p u eQ eT →
    ∀ (ψ : ℝ) (n : ℕ), n < N → ∀ T te : ℝ, 0 < T → T ≤ 1 → 0 ≤ te → te ≤ T →
    T ≤ Csched*(∑ j ∈ Finset.Icc n N, tau q L j*(1+ell q L j)) →
    te ≤ Csched*(∑ j ∈ Finset.Icc (n+1) N, tau q L j*(1+ell q L j)) →
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun w => canonicalVelocity (Ω 1 w))
    let Z := TransportedCanonicalReference.reference 1 (Ω 1)
    let core := fun k => SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (centers (μ 1 k))
    let M := 7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (fun _ z => Z z+(R L k:Plane)) w ≤ δ*R L k) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ n, CenteredChart.axesCLM (fun i => center (density (d q L k) 1 (μ 1 k i w))) ∈ SourceQuietChartClosure.sourceBox) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ n, core k w ≤ d q L k*rn) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ N, n < k → ∀ i j : Fin 4, j ≠ i → (ap/2)*d q L k ≤ ‖centers (μ 1 k) i w-centers (μ 1 k) j w‖) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ N, n < k → core k w ≤ d q L k*(ap/64)) →
    (∀ w ∈ Ioo (0:ℝ) te, (∑ i : Fin 4, variance (μ 1 n i w)) ≤ 8*CQ*(a q L n)^2) →
    (0 < te → CompactThrough q L Cgeo te (n+1) (μ 1)) →
    (0 < te → ∀ m, n+1 ≤ m → m+1 ≤ N → ThroughHorizon q L δ Cgeo K te N m (Ω 1) (μ 1)) →
    ∃ (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
      (∀ (j : Fin (n+1)) (h : Fin 2), PhaseWitnessData q L δ 0 (T/tau q L j) Cphase Cres j N (Ω h) (μ h) (Φ j h)) ∧
      (∀ j : Fin (n+1), ActualReceiverCenteredPaths.ChartRows q L T j μ (Φ j)) ∧
      GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8) M Cg τStar J CpMean Cchart Cpatch Cproj Cy CphaseLower Ccompare
        (by norm_num) (fun _=>N) strength Ω μ n G ∧
      ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
      ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G ∧
      GraphSlopeData q L T (1/4) Λ (1/2) τStar Cg Cy (fun _=>N) μ n Φ G ∧
      ActualParameterJetsData q L T n N Ω μ Φ ∧ ClosedParameterData q L T n μ Φ ∧
      PaidFullGradientCoordinateData q L T (1/4) Λ τStar Cy Cfine (fun _=>N) μ n Φ G ∧
      CurrentGradientPaidSlopeData Cs Cp Cc Ccentral Cqs Cqp Clinear Cfine Csh Cph Caction Cpatch Cy M Cg q L T (1/4) Λ τStar n N Ω μ Φ G ∧
      FineConfigurationData Cc q L T n μ Φ ∧ SelectedSharpFinePatchData q L rn T n N Ω μ ∧
      ContinuousOn (coordinateMaximum q L (1/4) Λ μ n Φ G) (Icc 0 T) ∧
      PresectionEntryDiscrepancy.size q L (1/4) Λ n μ Φ G 0=0 ∧
      PresectionEntryDiscrepancy.size q L (1/4) Λ n μ Φ G te ≤ (min entry 1)*epsilon q L n ∧
      ∀ S ≥ (0:ℝ), let f := time te (tau q L n)
        f S ≤ T →
        (∀ s ∈ Ioo (0:ℝ) S, (∑ i : Fin 4,variance (μ 1 n i (f s))) ≤ 8*CQ*(a q L n)^2) →
        (∀ s ∈ Ioo (0:ℝ) S, let D := actualDifference q L te n μ Φ s
          ‖(positionRatio q L n)⁻¹ • D.2.2‖ ≤ 1) →
        ActivatedCoverage q L δ Cgeo K te (f S) N n (Ω 1) (μ 1) →
        (∀ s ∈ Ioo (0:ℝ) S, PresectionReceiverTail.OutgoingAt q L δ Cgeo K (f s) N n (Ω 1) (μ 1)) →
        let v := components q L (1/4) Λ te S n μ Φ G (OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0))
        let e := epsilon q L n+(eta q L n)^2
        (v.action:ℝ)+v.stable ≤ CfineRow*e+tol*ReceiverFineFeedbackPayment.total v ∧
          (v.angle:ℝ) ≤ CfineRow*(e+((v.action:ℝ)+v.expanding+v.stable))+tol*ReceiverFineFeedbackPayment.total v := by
  let M := 7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨_,_,hPre⟩ := OriginalInheritedReceiverEstimate.on_stopped_charts hq hδ hδmax hrn hrnmax hap hK hGeo hCQ hf hJac
    hShape hqs hPhaseL hqp hy hStatic hM hCg hMean hSh hPh hAct hPatch hCs hCp hCc hCentral hLinear hFineC hStar
  obtain ⟨A,hA,hFine⟩ := OriginalFineWeightedFeedback.on_stopped_charts (B:=B) (Cgeo:=Cgeo) hq hδ hδmax hrn hrnmax hCQ
    hK hf hJac hqs hqp hStatic hStar hy hShape hPhaseL
  refine ⟨A,hA,?_⟩
  intro tol htol entry hEntryP Csched hSched
  have he₀ : 0 < min entry 1 := lt_min hEntryP zero_lt_one
  filter_upwards [hPre hSched he₀,hFine tol htol Csched hSched,
    SourceComparisonShortClock.eventually_finite_schedule hq hSched hStar] with L hPreL hFineL hCl
  intro Cb ε η₀ Λ Cproj Ccompare J Cchart Cphase Cres Cquad Cscaled Cevt CpatchQ N hq₀ degrees hNum p u eQ eT
    hQ hTag hMatch hStable hCap ψ n hn T te hT₀ hT hte hteT hScheduleT hScheduleE
  dsimp only
  intro hMacro hBox hCore hGap hHigh hVar hAdj hDeep
  obtain ⟨Φ,G,hPhase,hRows,hGraph,hActual,hShapeG,hGSl,hJets,hClosed,hPaid,hSlope,hConfig,hSharp,hZero,hCont⟩ :=
    SelectedPresectionOriginalRows.on_stopped_interval hn hStar.le p u eQ eT hQ hTag hMatch hCap ψ hT₀ hT
      hMacro hBox hCore hGap hHigh
  have hCoarse := (hCont (fun j=>(hCl.2.2 j n N j.isLt T hT₀.le hScheduleT).le)).1
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  have hEntry : PresectionEntryDiscrepancy.size q L (1/4) Λ n μ Φ G te ≤ min entry 1*epsilon q L n := by
    rcases hte.eq_or_lt with ht | ht
    · subst te; exact hZero.le.trans (mul_nonneg he₀.le (epsilon_pos (L_pos_of_log_eight_le hNum.1) q n).le)
    exact (hPreL (by norm_num : (0:ℝ)<1/4) degrees hNum hn hT₀ hT hte hteT hScheduleT hScheduleE
      p u eQ eT hQ hTag hMatch ψ Φ G hPhase hRows hGraph hActual hShapeG hGSl hJets hClosed hPaid hSlope hConfig
      hMacro hBox hCore hGap hHigh hVar (hAdj ht) (hDeep ht)).2.2.2.2.1
  refine ⟨Φ,G,hPhase,hRows,hGraph,hActual,hShapeG,hGSl,hJets,hClosed,hPaid,hSlope,hConfig,hSharp,hCoarse,hZero,hEntry,?_⟩
  intro S hS hEnd hVarL hXi hCover hOutgoing
  have hτ := (tau_pos q L n).le
  have hTimes (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) : time te (tau q L n) s ∈ Icc 0 T :=
    ⟨add_nonneg hte (mul_nonneg hτ hs.1.le),(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2.le hτ)).trans hEnd⟩
  have hSm : PresectionEntryDiscrepancy.size q L (1/4) Λ n μ Φ G te ≤ epsilon q L n :=
    hEntry.trans (mul_le_of_le_one_left (epsilon_pos (L_pos_of_log_eight_le hNum.1) q n).le (min_le_right _ _))
  exact hFineL degrees hNum hn hT₀ hT hte hS hEnd hScheduleT hScheduleE
    p u eQ eT hQ hTag hMatch hStable ψ Φ G hPhase (hRows (Fin.last n)) hJets hClosed hShapeG hActual
    hMacro hBox (fun s hs=>hCore _ (hTimes s hs) n le_rfl) hVarL hXi hCover hOutgoing hCoarse hSm

end EulerLean.Patch.SelectedReceiverMaterialStage

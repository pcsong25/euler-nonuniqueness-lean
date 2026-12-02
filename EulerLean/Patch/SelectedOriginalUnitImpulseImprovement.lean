import EulerLean.Patch.OriginalMaterialUnweightedComparison
import EulerLean.Patch.MaterialGrowthComparisonInputs

/-! Improve the unit impulse stop on the charts already chosen by the
original selected stopped estimate. No new history or phase is chosen. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedOriginalUnitImpulseImprovement
open Set Filter MeasureTheory Euler Vortex Scales ReceiverMaterialSupremum
open HierarchyQuietSelectedLowerCoordinateC1 WeightedWienerSpace ReceiverFineFeedbackPayment
open HierarchyQuietSelectedLowerGraphSlopeC1
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CorrectedEnergyStatic CanonicalSpatialRescaling ClusterCorrectedTransport
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedLowerShapeC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedStableRateC1 SelectedFineTriangularWeightedRemainderHelper WeightedWienerSpace
open ReceiverFineWeightedIntegral ActivatedLargerObserverTailBounds ActivatedDeepGradientTails
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

open ReceiverImpulseWeightedIntegral ReceiverMaterialSupremum
open HierarchyMatchedLowerMeanBallDerivativesC1 HierarchyMatchedLowerCenteredFieldC1
open HierarchyQuietSelectedCoarseSlopeC1 HierarchyQuietSelectedAlignedMeanC1 SelectedFineUpperOffsetAffineHelper CurrentWeightedDifferenceIntegral


open MatchedOutgoingPhysicalGradient SelectedMaterialAuxiliaryComparison PresectionReceiverTail PresectionDonorCoverage

def StoppedUnitImprovement (q L B δ rn ap K Cgeo CQ Λ J Cg τStar Cphase Cres Cy Cshape
    CphaseLower Ccompare Cproj CpMean Cchart Cpatch Cfine Cs Cp Cc Ccentral Cqs Cqp
    Clinear Csh Cph Caction bound rateBound Csched entry hStar : ℝ) (N : ℕ) {hq₀ : 1 < q}
    (p : Parameters q L B N) (u : ℝ → VortexState)
    (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)) : Prop :=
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
      (∀ S ≥ (0:ℝ), let f := time te (tau q L n)
        f S ≤ T →
        (∀ s ∈ Ioo (0:ℝ) S, (∑ i : Fin 4,variance (μ 1 n i (f s))) ≤ 8*CQ*(a q L n)^2) →
        (∀ s ∈ Ioo (0:ℝ) S, let D := actualDifference q L te n μ Φ s
          ‖(positionRatio q L n)⁻¹ • D.2.2‖ ≤ 1) →
        ActivatedCoverage q L δ Cgeo K te (f S) N n (Ω 1) (μ 1) →
        (∀ s ∈ Ioo (0:ℝ) S, PresectionReceiverTail.OutgoingAt q L δ Cgeo K (f s) N n (Ω 1) (μ 1)) →
        PrefixBound q L Λ te S bound rateBound n μ Φ G) ∧
      ∀ {ta sout Sd E rnD apD Rp CpD CgD Tplus Clocal U : ℝ},
      ∀ (uD : ℝ → VortexState) (rot : Circle),
      0 ≤ ta → 0 ≤ sout → Rp ≤ 2 → 0 ≤ Clocal → Clocal ≤ Cgeo →
      time ta (tau q L (n+1)) sout=te →
      time ta (tau q L (n+1)) sout+tau q L (n+1)*Sd ≤ T →
      PhysicalStageEstimate T q L δ Tplus Clocal rnD apD Rp CpD CgD K N n (Ω 1) (μ 1) uD ta sout Sd E rot →
      0 ≤ U → U ≤ timeRatio q L n*Sd →
      (∀ s ∈ Ioo (0:ℝ) U,(∑ i : Fin 4,variance (μ 1 n i (time te (tau q L n) s))) ≤ 8*CQ*(a q L n)^2) →
      (∀ s ∈ Ioo (0:ℝ) U,‖(positionRatio q L n)⁻¹ • (actualDifference q L te n μ Φ s).2.2‖ ≤ 1) →
      ActivatedCoverage q L δ Cgeo K te (time te (tau q L n) U) N n (Ω 1) (μ 1) →
      (∀ s ∈ Icc (0:ℝ) U,|(actualDifference q L te n μ Φ s).1.2.1| ≤ hStar) →
      ∀ s ∈ Icc (0:ℝ) U,‖(positionRatio q L n)⁻¹ • (actualDifference q L te n μ Φ s).2.2‖ ≤ 1/2

/-- One eventual scale supplier preserves the selected stopped tuple and
improves every genuine outgoing receiver prefix without new jets. -/
theorem from_stopped_estimate
    {q B δ rn ap K Cgeo CQ Cf Ccentral Cshape Cqs CphaseLower Cqp Cy Cg CpMean
      Csh Cph Caction Cpatch Cs Cp Cc Clinear Cfine τStar : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32) (hap : 0 < ap)
    (hK : 16 ≤ K) (hCQ : 1 ≤ CQ) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf)
    (hShape : 0 ≤ Cshape) (hqs : 0 ≤ Cqs) (hPhaseL : 0 ≤ CphaseLower) (hqp : 0 ≤ Cqp) (hy : 0 ≤ Cy)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) (hCg : 0 ≤ Cg)
    (hMean : 0 ≤ CpMean) (hSh : 0 ≤ Csh) (hPh : 0 ≤ Cph) (hAct : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch)
    (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc) (hCentral : 0 ≤ Ccentral) (hLinear : 0 ≤ Clinear)
    (hFineC : 0 ≤ Cfine) (hStar : 0 < τStar) :
    ∀ hStar ≥ (0:ℝ), ∀ Csched ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {ε η₀ Λ Cproj Ccompare J Cchart Cphase Cres Cb bound rateBound entry : ℝ} {N : ℕ} {hq₀ : 1 < q},
    ∀ (degrees : Finset ℕ),QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState)
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT →
    QuietStableData q L (2*CQ) Cb N (QuietHierarchyInitialCarrier.tag eQ p) →
    QuietOffsetGrowthData q L (eventConstant (2*CQ)) N (QuietHierarchyInitialCarrier.tag eQ p) →
    StoppedEstimate q L B δ rn ap K Cgeo CQ Λ J Cg τStar Cphase Cres Cy Cshape CphaseLower Ccompare Cproj CpMean Cchart Cpatch
      Cfine Cs Cp Cc Ccentral Cqs Cqp Clinear Csh Cph Caction bound rateBound Csched entry N p u eQ eT →
    StoppedUnitImprovement q L B δ rn ap K Cgeo CQ Λ J Cg τStar Cphase Cres Cy Cshape CphaseLower Ccompare Cproj CpMean Cchart Cpatch
      Cfine Cs Cp Cc Ccentral Cqs Cqp Clinear Csh Cph Caction bound rateBound Csched entry hStar N p u eQ eT := by
  obtain ⟨Ai,hAi,C,hC,Mr,hMr,hUnit⟩ := OriginalMaterialUnweightedComparison.on_original_stopped_charts (B:=B) (Cgeo:=Cgeo)
    hq hδ hδmax hrn hrnmax hap hK hCQ hf hJac hShape hqs hPhaseL hqp hy hStatic hCg hMean hSh hPh hAct hPatch
    hCs hCp hCc hCentral hLinear hFineC hStar
  intro hLimit hLimit₀ Csched hSched
  filter_upwards [hUnit hLimit hLimit₀ Csched hSched (1/2) (by norm_num)] with L hUnitL
  intro ε η₀ Λ Cproj Ccompare J Cchart Cphase Cres Cb bound rateBound entry N hq₀ degrees hNum p u eQ eT
    hQ hTag hMatch hStable hOffset hStopped
  unfold StoppedUnitImprovement
  intro ψ n hn T te hT₀ hT hte hteT hSchT hSchE
  dsimp only
  intro hMacro hBox hCore hGap hHigh hPrevVar hPrevAdj hPrevDeep
  obtain ⟨Φ,G,hPhase,hRows,hGraph,hActual,hLower,hGSl,hJets,hClosed,hPaid,hSlope,hConfig,hSharp,hCoarse,hZero,hEntry,hPrefixes⟩ :=
    hStopped ψ n hn T te hT₀ hT hte hteT hSchT hSchE hMacro hBox hCore hGap hHigh hPrevVar hPrevAdj hPrevDeep
  refine ⟨Φ,G,hPhase,hRows,hGraph,hActual,hLower,hGSl,hJets,hClosed,hPaid,hSlope,hConfig,hSharp,hCoarse,hZero,hEntry,hPrefixes,?_⟩
  intro ta sout Sd E rnD apD Rp CpD CgD Tplus Clocal U uD rot hta hsout hRp hLocal₀ hLocal hteEq hEndD hStage
    hU hUS hVar hXi hCover hUpper
  have hAd := MaterialGrowthComparisonInputs.adjacent hT hta hsout hRp hLocal₀ hLocal hEndD hStage hUS
  rw [hteEq] at hAd
  have hEndU := hAd.1.trans (by simpa only [hteEq] using hEndD)
  have hε := (epsilon_pos (L_pos_of_log_eight_le hNum.1) q n).le
  have hEntryOne := hEntry.trans (mul_le_of_le_one_left hε (min_le_right entry 1))
  have hTimes (s:ℝ)(hs:s∈Ioo (0:ℝ) U):time te (tau q L n) s∈Icc (0:ℝ) T :=
    ⟨add_nonneg hte (mul_nonneg (tau_pos q L n).le hs.1.le),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2.le (tau_pos q L n).le)).trans hEndU⟩
  obtain ⟨_,_,_,_,hNative,δ₀,hData⟩ := hUnitL degrees hNum hn hT₀ hT hte hU hEndU hSchT hSchE
    p u eQ eT hQ hTag hMatch hStable hOffset ψ Φ G hPhase hRows hGraph hActual hLower hGSl hJets hClosed hPaid hSlope
    hConfig hSharp hCoarse hMacro hBox (fun s hs=>hCore _ (hTimes s hs) n le_rfl) hVar hXi hCover
    (fun s hs=>hAd.2 s (Ioo_subset_Icc_self hs)) hUpper hEntryOne
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hX⟩ := hData
  have hC := hNative.1.continuousOn.mono Icc_subset_uIcc
  have hz : IntegrableOn (fun _ : ℝ=>(0:ℝ)) (Icc 0 U) := integrableOn_zero
  have hBound := (ReceiverMaterialSupremum.norm_le_iff hU hz hC).mp hX
  intro s hs
  simpa only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,one_mul,
    actualImpulse,actualDifference,Prod.snd_sub] using hBound s hs

end EulerLean.Patch.SelectedOriginalUnitImpulseImprovement

import EulerLean.Patch.SelectedReceiverMaterialStage
import EulerLean.Patch.OriginalCoarseWeightedFeedback
import EulerLean.Patch.ReceiverMaterialAuxiliaryAbsorption

/-! The weighted auxiliary comparison (5.24) on the original selected
quiet and triggered finite Euler histories on their common stop. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedMaterialAuxiliaryComparison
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
open HierarchyQuietSelectedScaledPhaseC1 ReceiverFineFeedbackPayment
open scoped ENNReal Topology

/-- Inequality (5.24) for the original material coordinates, including
the separately attained component suprema and their common pointwise
bound. The expanding size and effective rate are computed on this prefix. -/
def PrefixBound (q L Λ te S bound rateBound : ℝ) (n : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ) : Prop :=
  let aR := OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
  let D := actualDifference q L te n μ Φ
  let v := components q L (1/4) Λ te S n μ Φ G aR
  let E := errors (epsilon q L n) v
  let eU := (epsilon q L n+(eta q L n)^2)*(1+E.1)
  ContinuousOn aR (Icc 0 S) ∧ IntegrableOn aR (Icc 0 S) ∧
  (∀ s ∈ Icc (0:ℝ) S, lambda/2 ≤ aR s ∧ aR s ≤ rateBound) ∧
  E.2.2 ≤ bound*eU ∧ E.2.1 ≤ bound*eU ∧
  ∀ s ∈ Icc (0:ℝ) S, let w := CurrentWeightedDifferenceIntegral.weight aR s
    let x := ‖(positionRatio q L n)⁻¹ • (D s).2.2‖
    let Ec := coordinateMaximum q L (1/4) Λ μ n Φ G (time te (tau q L n) s)
    x ≤ 1 ∧ w*(‖D s‖+Ec) ≤ (1+2*bound)*eU ∧ w*x ≤ bound*eU ∧
      w*(|(D s).1.2.2|+|(D s).1.1|+|(D s).2.1|+x+Ec) ≤ 2*bound*eU

/-- All later prefixes share the charts and disk graphs chosen on the
longer physical interval. The hypotheses are geometric, variance, and
donor-history guards at the corresponding time and the unit impulse stop. -/
def StoppedEstimate (q L B δ rn ap K Cgeo CQ Λ J Cg τStar Cphase Cres Cy Cshape
    CphaseLower Ccompare Cproj CpMean Cchart Cpatch Cfine Cs Cp Cc Ccentral Cqs Cqp
    Clinear Csh Cph Caction bound rateBound Csched entry : ℝ) (N : ℕ) {hq₀ : 1 < q}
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
      ∀ S ≥ (0:ℝ), let f := time te (tau q L n)
        f S ≤ T →
        (∀ s ∈ Ioo (0:ℝ) S, (∑ i : Fin 4,variance (μ 1 n i (f s))) ≤ 8*CQ*(a q L n)^2) →
        (∀ s ∈ Ioo (0:ℝ) S, let D := actualDifference q L te n μ Φ s
          ‖(positionRatio q L n)⁻¹ • D.2.2‖ ≤ 1) →
        ActivatedCoverage q L δ Cgeo K te (f S) N n (Ω 1) (μ 1) →
        (∀ s ∈ Ioo (0:ℝ) S, PresectionReceiverTail.OutgoingAt q L δ Cgeo K (f s) N n (Ω 1) (μ 1)) →
        PrefixBound q L Λ te S bound rateBound n μ Φ G

/-- The original material equations imply the joint weighted comparison.
The absorption threshold, comparison constant and rate bound precede
the scale, finite families, stage, entry tolerance and all later stops. -/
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
    ∃ bound ≥ (1:ℝ), ∃ rateBound > 0, ∀ entry > (0:ℝ), ∀ Csched ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {Cb ε η₀ Λ Cproj Ccompare J Cchart Cphase Cres Cquad Cscaled Cevt CpatchQ : ℝ} {N : ℕ} {hq₀ : 1 < q},
    ∀ (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT →
    QuietStableData q L (2*CQ) Cb N (QuietHierarchyInitialCarrier.tag eQ p) →
    QuietOffsetGrowthData q L (eventConstant (2*CQ)) N (QuietHierarchyInitialCarrier.tag eQ p) →
    SelectedAlignedFineSharpPatchCapability Cs Cp Cc Ccentral Cqs Cqp Cfine Csh Cph Caction Cshape q L B δ rn ap
      Cy CphaseLower Ccompare Cproj CpMean Cchart Cpatch Λ Cg τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ ε N p u eQ eT →
    StoppedEstimate q L B δ rn ap K Cgeo CQ Λ J Cg τStar Cphase Cres Cy Cshape CphaseLower Ccompare
      Cproj CpMean Cchart Cpatch Cfine Cs Cp Cc Ccentral Cqs Cqp Clinear Csh Cph Caction bound rateBound
      Csched entry N p u eQ eT := by
  let M := 7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨CfRow,hF,hSel⟩ := SelectedReceiverMaterialStage.on_original_family (B:=B) hq hδ hδmax hrn hrnmax hap hK
    hGeo hCQ hf hJac hShape hqs hPhaseL hqp hy hStatic hCg hMean hSh hPh hAct hPatch hCs hCp hCc hCentral hLinear hFineC hStar
  obtain ⟨Ci,hI,Mr,hMr,hImpulse⟩ := OriginalImpulseWeightedFeedback.on_stopped_charts (B:=B) (Cgeo:=Cgeo)
    hq hδ hδmax hrn hrnmax hCQ hK hf hJac hqs hqp hStatic hStar hy hCc
  obtain ⟨Cco,hC,hCo⟩ := OriginalCoarseWeightedFeedback.on_original_histories (B:=B) (Cgeo:=Cgeo)
    hq hδ hδmax hrn hrnmax hap hCQ hK hM hCg hy hMean hSh hPh hAct hPatch hCs hCp hCc hCentral hqs hqp hLinear hFineC hStar
  obtain ⟨tol,htol,bound,hBound,hCombine⟩ := ReceiverMaterialAuxiliaryAbsorption.combine
    (zero_le_one.trans hF) (zero_le_one.trans hI) (zero_le_one.trans hC)
  refine ⟨bound,hBound,Mr,hMr,?_⟩
  intro entry hEntryP Csched hSched
  filter_upwards [hSel tol htol entry hEntryP Csched hSched,hImpulse tol htol Csched hSched,hCo tol htol Csched hSched]
    with L hSelL hImpL hCoL
  intro Cb ε η₀ Λ Cproj Ccompare J Cchart Cphase Cres Cquad Cscaled Cevt CpatchQ N hq₀ degrees hNum p u eQ eT
    hQ hTag hMatch hStable hOffset hCap ψ n hn T te hT₀ hT hte hteT hSchT hSchE
  dsimp only
  intro hMacro hBox hCore hGap hHigh hPrevVar hPrevAdj hPrevDeep
  obtain ⟨Φ,G,hPhase,hRows,hGraph,hActual,hShapeG,hGSl,hJets,hClosed,hPaid,hSlope,hConfig,hSharp,hCoarse,
    hZero,hEntry,hFine⟩ := hSelL degrees hNum p u eQ eT hQ hTag hMatch hStable hCap ψ n hn T te
      hT₀ hT hte hteT hSchT hSchE hMacro hBox hCore hGap hHigh hPrevVar hPrevAdj hPrevDeep
  refine ⟨Φ,G,hPhase,hRows,hGraph,hActual,hShapeG,hGSl,hJets,hClosed,hPaid,hSlope,hConfig,hSharp,hCoarse,hZero,hEntry,?_⟩
  intro S hS hEnd hVar hXi hCover hAdj
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let aR := OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
  let v := components q L (1/4) Λ te S n μ Φ G aR
  have hε := epsilon_pos (L_pos_of_log_eight_le hNum.1) q n
  have hSm : PresectionEntryDiscrepancy.size q L (1/4) Λ n μ Φ G te ≤ epsilon q L n :=
    hEntry.trans (mul_le_of_le_one_left hε.le (min_le_right _ _))
  have hTimes (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) : time te (tau q L n) s ∈ Icc 0 T :=
    ⟨add_nonneg hte (mul_nonneg (tau_pos q L n).le hs.1.le),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2.le (tau_pos q L n).le)).trans hEnd⟩
  obtain ⟨hFineV,hFineP⟩ := hFine S hS hEnd hVar hXi hCover hAdj
  obtain ⟨hCont,hInt,hRate,hImpulseV⟩ := hImpL degrees hNum hn hT₀ hT hte hS hEnd hSchT hSchE p u eQ eT
    hQ hTag hMatch hStable ψ Φ G hPhase (hRows (Fin.last n)) hJets hClosed hShapeG hActual hMacro hBox
    (fun s hs=>hCore _ (hTimes s hs) n le_rfl) hVar hXi hCover hAdj hGraph hConfig hSharp hCoarse hSm
  have hCoarseV := hCoL degrees hNum hn hT₀ hT hte hS hEnd hSchT hSchE p u eQ eT hQ hTag hOffset ψ Φ G
    hRows hGraph hActual hGSl hClosed hPaid hSlope hConfig hCoarse (fun t ht=>hBox t ht n le_rfl) hVar hCover hAdj hSm
  obtain ⟨hAux,hAngle⟩ := hCombine v hε hFineV hFineP hImpulseV hCoarseV
  let eU := (epsilon q L n+(eta q L n)^2)*(1+(errors (epsilon q L n) v).1)
  have hA : (errors (epsilon q L n) v).2.2 ≤ bound*eU := by simpa only [eU,mul_assoc] using hAux
  have hP : (errors (epsilon q L n) v).2.1 ≤ bound*eU := by simpa only [eU,mul_assoc] using hAngle
  have hε₁ : epsilon q L n ≤ 1 := (one_le_div₀ hε).mp
    ((Real.log_nonneg_iff (one_div_pos.mpr hε)).mp (ell_nonneg hq hNum.1 n))
  have hXi₀ := ((entry_components q L (1/4) Λ te n μ Φ G).2.2.2.2.1.trans hSm).trans hε₁
  exact ⟨hCont,hInt,hRate,hA,hP,ReceiverMaterialAuxiliaryAbsorption.material_bounds hq hNum.1 hε hte hS hEnd
    hClosed hCoarse hInt hA hP hXi₀ hXi⟩

end EulerLean.Patch.SelectedMaterialAuxiliaryComparison

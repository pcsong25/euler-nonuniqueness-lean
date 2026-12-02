import EulerLean.Patch.OriginalWeightedImpulseRows
import EulerLean.Patch.ReceiverAuxiliaryFeedbackPayment

/-! The original weighted impulse row on pp. 56–57, with its feedback
paid at a common large scale. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalImpulseWeightedFeedback
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CorrectedEnergyStatic CanonicalSpatialRescaling ClusterCorrectedTransport
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedLowerShapeC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedStableRateC1 SelectedFineTriangularWeightedRemainderHelper WeightedWienerSpace
open ReceiverFineWeightedIntegral ActivatedLargerObserverTailBounds ActivatedDeepGradientTails
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

open ReceiverImpulseWeightedIntegral ReceiverMaterialSupremum ReceiverFineFeedbackPayment
open HierarchyMatchedLowerMeanBallDerivativesC1 HierarchyMatchedLowerCenteredFieldC1
open HierarchyQuietSelectedCoarseSlopeC1 HierarchyQuietSelectedAlignedMeanC1 SelectedFineUpperOffsetAffineHelper CurrentWeightedDifferenceIntegral

/-- Pay a quadratic full-age source on the material integral. This applies
to the scaled impulse and the coarser maximum at their true entry. -/
theorem integral_payment {B W : ℝ} (hB : 0 ≤ B) (hW : 0 ≤ W) :
    ∃ C ≥ (1:ℝ), ∀ tol > (0:ℝ), ∃ d > (0:ℝ), ∀ {x entry M src e age V : ℝ},
    0 ≤ e → 0 ≤ age → age ≤ 1 → entry ≤ e → M ≤ d*V → src ≤ B*e →
    x ≤ entry+4*M/lambda+src*(1+age)^2*W → x ≤ C*e+tol*V := by
  let C := 1+4*B*W
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,hC,?_⟩
  intro tol htol
  let d := tol*lambda/4
  have hd : 0 < d := div_pos (mul_pos htol lambda_pos) (by norm_num)
  refine ⟨d,hd,?_⟩
  intro x entry M src e age V he ha₀ ha₁ hEntry hFeedback hSrc hRow
  have hExp : (1+age)^2 ≤ 4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha₁) (show 0 ≤ age+3 by linarith)]
  have hPol := mul_le_mul hSrc hExp (sq_nonneg _) (mul_nonneg hB he)
  have hPaid := mul_le_mul_of_nonneg_right hPol hW
  have hF : 4*M/lambda ≤ tol*V := by
    apply (div_le_iff₀ lambda_pos).mpr
    dsimp only [d] at hFeedback
    linarith only [hFeedback]
  dsimp only [C]; nlinarith only [hRow,hEntry,hPaid,hF]

/-- The actual scaled-impulse supremum, with the same rate and chart
components as the fine rows. The coefficient of the total weighted
error is prescribed before the single scale and all cutoffs. -/
theorem on_stopped_charts {q B δ rn CQ K Cgeo Cf Ccentral Cqs Cqp τStar Cy Cc : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32) (hCQ : 1 ≤ CQ)
    (hK : 16 ≤ K) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf) (hqs : 0 ≤ Cqs) (hqp : 0 ≤ Cqp)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) (hStar : 0 < τStar) (hy : 0 ≤ Cy) (hc : 0 ≤ Cc) :
    ∃ Ci ≥ (1:ℝ), ∃ M > 0, ∀ tol > (0:ℝ), ∀ Csched ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {ε η₀ T te S Λ Csh Cph Ccompare Cb Dphase Djet Cproj cGap σObs Rgraph Mgraph Cgraph J Cp Cchart Cpatch : ℝ} {N n : ℕ} {hq₀ : 1 < q},
    ∀ (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    n < N → 0 < T → T ≤ 1 → 0 ≤ te → 0 ≤ S → time te (tau q L n) S ≤ T →
    T ≤ Csched*(∑ j ∈ Finset.Icc n N, tau q L j*(1+ell q L j)) →
    te ≤ Csched*(∑ j ∈ Finset.Icc (n+1) N, tau q L j*(1+ell q L j)) →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT →
    QuietStableData q L (2*CQ) Cb N (QuietHierarchyInitialCarrier.tag eQ p) →
    ∀ (ψ : ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun z => canonicalVelocity (Ω 1 z))
    let Z := TransportedCanonicalReference.reference 1 (Ω 1)
    let τ := tau q L n
    let f := time te τ
    let P := fun h s => actualParameters q L (μ h) n (Φ (Fin.last n) h) (f s)
    let aR := OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
    (∀ (j : Fin (n+1)) (h : Fin 2), PhaseWitnessData q L δ 0 (T/tau q L j) Dphase Djet j N (Ω h) (μ h) (Φ j h)) →
    ActualReceiverCenteredPaths.ChartRows q L T n μ (Φ (Fin.last n)) →
    ActualParameterJetsData q L T n N Ω μ Φ → ClosedParameterData q L T n μ Φ →
    ActualLowerShapeData q L T (1/4) Λ τStar Cy Csh μ n Φ G →
    ActualCoordinateData q L T (1/4) Λ τStar Cy Cph Ccompare μ n Φ G →
    (∀ z ∈ Icc (0:ℝ) T, ∀ j ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ v => Z v+(R L j:Plane)) z ≤ δ*R L j) →
    (∀ z ∈ Icc (0:ℝ) T, ∀ j ≤ n, HierarchySourceCurrentWeightedDefectC1.axes q L j (μ 1) z ∈ SourceQuietChartClosure.sourceBox) →
    (∀ s ∈ Ioo (0:ℝ) S, SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (centers (μ 1 n)) (f s) ≤ d q L n*rn) →
    (∀ s ∈ Ioo (0:ℝ) S, (∑ i : Fin 4,variance (μ 1 n i (f s))) ≤ 8*CQ*(a q L n)^2) →
    (∀ s ∈ Ioo (0:ℝ) S, ‖(positionRatio q L n)⁻¹ • ((P 1 s).2.2-(P 0 s).2.2)‖ ≤ 1) →
    ActivatedCoverage q L δ Cgeo K te (f S) N n (Ω 1) (μ 1) →
    (∀ s ∈ Ioo (0:ℝ) S, PresectionReceiverTail.OutgoingAt q L δ Cgeo K (f s) N n (Ω 1) (μ 1)) →
    GraphComparisonData cGap q L T (1/4) Λ σObs Rgraph Mgraph Cgraph τStar J Cp Cchart Cpatch Cproj Cy Cph Ccompare
      (by norm_num) (fun _=>N) strength Ω μ n G →
    FineConfigurationData Cc q L T n μ Φ → SelectedSharpFinePatchData q L rn T n N Ω μ →
    ContinuousOn (coordinateMaximum q L (1/4) Λ μ n Φ G) (Icc 0 T) →
    PresectionEntryDiscrepancy.size q L (1/4) Λ n μ Φ G te ≤ epsilon q L n →
    let v := components q L (1/4) Λ te S n μ Φ G aR
    ContinuousOn aR (Icc 0 S) ∧ IntegrableOn aR (Icc 0 S) ∧
    (∀ s ∈ Icc (0:ℝ) S,lambda/2 ≤ aR s ∧ aR s ≤ M) ∧
    (v.impulse:ℝ) ≤ Ci*(epsilon q L n+(eta q L n)^2)+tol*ReceiverFineFeedbackPayment.total v := by
  obtain ⟨A,hA,M,hM,W,hW,hRaw⟩ := OriginalWeightedImpulseRows.on_stopped_charts (Cgeo:=Cgeo) (B:=B)
    hq hδ hδmax hrn hrnmax hCQ hK hf hJac hqs hqp hStatic hStar
  let evt := eventConstant (2*CQ)
  have hev : 0 ≤ evt := zero_le_one.trans (le_max_left _ _)
  obtain ⟨D,hD,hPrice⟩ := ReceiverAuxiliaryFeedbackPayment.impulse hq hy hev hc (zero_le_one.trans hCQ) (zero_le_one.trans hA)
  obtain ⟨Ci,hCi,hReduce⟩ := integral_payment (zero_le_one.trans hD) hW.le
  refine ⟨Ci,hCi,M,hM,?_⟩
  intro tol htol Csched hSched
  obtain ⟨d₀,hd₀,hRed⟩ := hReduce tol htol
  filter_upwards [hRaw Csched hSched,hPrice (Csched+1) (by positivity) d₀ hd₀,
    scheduled_age hq hSched] with L hInput hPF hClock
  intro ε η₀ T te S Λ Csh Cph Ccompare Cb Dphase Djet Cproj cGap σObs Rgraph Mgraph Cgraph J Cp Cchart Cpatch
    N n hq₀ degrees hNum hn hT₀ hT hte hS hEnd hScheduleT hScheduleE p u eQ eT hQ hTag hMatch hStable ψ Φ G
  dsimp only
  intro hPh hRows hJets hClosed hLower hActual hMacro hBox hCore hVar hXi hCover hAdj hGraph hFine hSharp hCoarse hEntry
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let v := components q L (1/4) Λ te S n μ Φ G (OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0))
  obtain ⟨hCont,ha,hRate,_,_,_,_,_,_,_,_,hx⟩ := hInput degrees hNum hn hT₀ hT hte hS hEnd hScheduleT
    p u eQ eT hQ hTag hMatch hStable ψ Φ G hPh hRows hJets hClosed hLower hActual hMacro hBox hCore hVar hXi hCover hAdj
    hGraph hFine hSharp hc hy zero_le_one hCoarse
  obtain ⟨hAge,hH₁⟩ := hClock n N hn.le te S T hte hS hEnd hScheduleT hScheduleE
  have ht := div_nonneg hte (tau_pos q L n).le
  obtain ⟨hM,hE⟩ := hPF n _ 1 (add_nonneg ht hS) hH₁ le_rfl v
  have he := (epsilon_pos (L_pos_of_log_eight_le hNum.1) q n).le
  have hEntry' : ‖actualImpulse q L te n μ Φ 0‖ ≤ epsilon q L n+(eta q L n)^2 :=
    ((entry_components q L (1/4) Λ te n μ Φ G).2.2.2.2.1.trans hEntry).trans (le_add_of_nonneg_right (sq_nonneg _))
  exact ⟨hCont,ha,hRate,hRed (add_nonneg he (sq_nonneg _)) ht hAge hEntry' hM hE hx⟩

end EulerLean.Patch.OriginalImpulseWeightedFeedback

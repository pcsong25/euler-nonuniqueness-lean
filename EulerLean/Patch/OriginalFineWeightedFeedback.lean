import EulerLean.Patch.ReceiverFineFeedbackPayment

/-! Printed pp. 55–57. The fine action and stable suprema have small
feedback on all components. The angular supremum retains the full
order-one dependence on the shape. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFineWeightedFeedback
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CorrectedEnergyStatic CanonicalSpatialRescaling ClusterCorrectedTransport
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedLowerShapeC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedStableRateC1 SelectedFineTriangularWeightedRemainderHelper WeightedWienerSpace
open ReceiverFineWeightedIntegral ActivatedLargerObserverTailBounds ActivatedDeepGradientTails
open QuietHierarchyEulerParameterFamily (Parameters)
open ReceiverMaterialSupremum ReceiverFineFeedbackPayment
open scoped ENNReal Topology

private theorem reduce {A W C KS KP : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hKS : 0 ≤ KS) (hKP : 0 ≤ KP) :
    ∃ B ≥ (1:ℝ), ∀ tol > (0:ℝ), ∃ d > (0:ℝ),
    ∀ (v : Components) {ε η age a₀ v₀ p₀ MS MP vQ : ℝ}, 0 ≤ ε → 0 ≤ age → age ≤ 1 →
    a₀ ≤ ε → v₀ ≤ ε → p₀ ≤ ε → vQ*C ≤ d →
    MS ≤ d*total v+KS*η^2 → MP ≤ d*total v+KP*η^2 →
    let src := A*ε*(1+age)^2*W
    (v.action:ℝ) ≤ a₀+4*MS/lambda+src →
    (v.stable:ℝ) ≤ v₀+4*(vQ*C*((v.expanding:ℝ)+v.action)+MS)/lambda+src →
    (v.angle:ℝ) ≤ p₀+4*(C*((v.action:ℝ)+v.expanding+v.stable)+MP)/lambda+src →
    (v.action:ℝ)+v.stable ≤ B*(ε+η^2)+tol*total v ∧
      (v.angle:ℝ) ≤ B*(ε+η^2+((v.action:ℝ)+v.expanding+v.stable))+tol*total v := by
  let J := 4/lambda
  have hJ : 0 < J := div_pos (by norm_num) lambda_pos
  let B := 3+8*A*W+J*(2*KS+KP+C)
  have hB : 1 ≤ B := by dsimp only [B]; nlinarith only [mul_nonneg hA hW,mul_nonneg hJ.le (show 0 ≤ 2*KS+KP+C by positivity)]
  refine ⟨B,hB,?_⟩
  intro tol htol
  let d := tol/(1+3*J)
  have hd : 0 < d := div_pos htol (by positivity)
  have hDb : d*(1+3*J)=tol := div_mul_cancel₀ _ (by positivity)
  refine ⟨d,hd,?_⟩
  intro v ε η age a₀ v₀ p₀ MS MP vQ hε ha₀ ha₁ hInitA hInitV hInitP hQ hMS hMP
  dsimp only
  intro hAct hStable hPhase
  have hX := v.impulse.coe_nonneg
  have hE := v.coarse.coe_nonneg
  have hS := v.stable.coe_nonneg
  have hP := v.angle.coe_nonneg
  have hU := v.expanding.coe_nonneg
  have hAc := v.action.coe_nonneg
  have hShape : 0 ≤ (v.action:ℝ)+v.expanding+v.stable := by positivity
  have hUA : (v.expanding:ℝ)+v.action ≤ total v := by
    dsimp only [ReceiverFineFeedbackPayment.total,ReceiverMaterialSupremum.errors]
    linarith only [hX,hE,hS,hP]
  have hT := (add_nonneg hU hAc).trans hUA
  have hCross := mul_le_mul hQ hUA (add_nonneg hU hAc) hd.le
  have hGain {x : ℝ} : 4*x/lambda=J*x := by dsimp only [J]; ring
  rw [hGain] at hAct hStable hPhase
  have hp : (1+age)^2 ≤ 4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha₁) (show 0 ≤ age+3 by linarith)]
  have hSrc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_nonneg hA hε)) hW
  have hAw := mul_nonneg hA hW
  have hK₁ := mul_nonneg hJ.le hKS
  have hK₂ := mul_nonneg hJ.le hKP
  have hJC := mul_nonneg hJ.le hC
  have hSS := mul_le_mul_of_nonneg_left hMS hJ.le
  have hVS := mul_le_mul_of_nonneg_left (add_le_add hCross hMS) hJ.le
  have h1 : 2+8*A*W ≤ B := by dsimp only [B]; linarith only [hK₁,hK₂,hJC]
  have h2 : 2*J*KS ≤ B := by dsimp only [B]; linarith only [hAw,hK₂,hJC]
  have h3 : 1+4*A*W ≤ B := by linarith only [h1,hAw]
  have h4 : J*KP ≤ B := by dsimp only [B]; linarith only [hAw,hK₁,hJC]
  have h5 : J*C ≤ B := by dsimp only [B]; linarith only [hAw,hK₁,hK₂]
  have h6 : 3*J*d ≤ tol := by nlinarith only [hDb,hd]
  have h7 : J*d ≤ tol := by nlinarith only [h6,mul_nonneg hJ.le hd.le]
  refine ⟨?_,?_⟩
  · nlinarith only [hAct,hStable,hInitA,hInitV,hSrc,hSS,hVS,
      mul_le_mul_of_nonneg_right h1 hε,mul_le_mul_of_nonneg_right h2 (sq_nonneg η),mul_le_mul_of_nonneg_right h6 hT]
  · have hPS' := mul_le_mul_of_nonneg_left (add_le_add (le_refl (C*((v.action:ℝ)+v.expanding+v.stable))) hMP) hJ.le
    nlinarith only [hPhase,hInitP,hSrc,hPS',mul_le_mul_of_nonneg_right h3 hε,
      mul_le_mul_of_nonneg_right h4 (sq_nonneg η),mul_le_mul_of_nonneg_right h5 hShape,mul_le_mul_of_nonneg_right h7 hT]

/-- The actual fine stable and action suprema now have an arbitrarily
small coefficient on all six component errors. The angular inequality
retains its order-one shape term. The physical entry estimate is the
one supplied on p. 55, on these same material charts. -/
theorem on_stopped_charts {q B δ rn CQ K Cgeo Cf Ccentral Cqs Cqp τStar Cy Csh Cph : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32) (hCQ : 1 ≤ CQ)
    (hK : 16 ≤ K) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf) (hqs : 0 ≤ Cqs) (hqp : 0 ≤ Cqp)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) (hStar : 0 < τStar)
    (hy : 0 ≤ Cy) (hSh : 0 ≤ Csh) (hPh₀ : 0 ≤ Cph) :
    ∃ Cfine ≥ (1:ℝ), ∀ tol > (0:ℝ), ∀ Csched ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {ε η₀ T te S κ Λ Ccompare Cb Dphase Djet : ℝ} {N n : ℕ} {hq₀ : 1 < q},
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
    ActualLowerShapeData q L T κ Λ τStar Cy Csh μ n Φ G →
    ActualCoordinateData q L T κ Λ τStar Cy Cph Ccompare μ n Φ G →
    (∀ z ∈ Icc (0:ℝ) T, ∀ j ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ v => Z v+(R L j:Plane)) z ≤ δ*R L j) →
    (∀ z ∈ Icc (0:ℝ) T, ∀ j ≤ n, HierarchySourceCurrentWeightedDefectC1.axes q L j (μ 1) z ∈ SourceQuietChartClosure.sourceBox) →
    (∀ s ∈ Ioo (0:ℝ) S, SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (centers (μ 1 n)) (f s) ≤ d q L n*rn) →
    (∀ s ∈ Ioo (0:ℝ) S, (∑ i : Fin 4,variance (μ 1 n i (f s))) ≤ 8*CQ*(a q L n)^2) →
    (∀ s ∈ Ioo (0:ℝ) S, ‖(positionRatio q L n)⁻¹ • ((P 1 s).2.2-(P 0 s).2.2)‖ ≤ 1) →
    ActivatedCoverage q L δ Cgeo K te (f S) N n (Ω 1) (μ 1) →
    (∀ s ∈ Ioo (0:ℝ) S, PresectionReceiverTail.OutgoingAt q L δ Cgeo K (f s) N n (Ω 1) (μ 1)) →
    ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc 0 T) →
    PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G te ≤ epsilon q L n →
    let v := components q L κ Λ te S n μ Φ G aR
    let e := epsilon q L n+(eta q L n)^2
    (v.action:ℝ)+v.stable ≤ Cfine*e+tol*ReceiverFineFeedbackPayment.total v ∧
      (v.angle:ℝ) ≤ Cfine*(e+((v.action:ℝ)+v.expanding+v.stable))+tol*ReceiverFineFeedbackPayment.total v := by
  obtain ⟨A,hA,C,hC,W,hW,hFine⟩ := OriginalWeightedFineRows.on_stopped_charts (Cgeo:=Cgeo) (B:=B)
    hq hδ hδmax hrn hrnmax hCQ hK hf hJac hqs hqp hStatic hStar
  let cpS := 8448*(Cf*‖CenteredChart.axesCLM‖)
  let cpP := 33792*‖CenteredChart.axesCLM‖
  let KS := 16*cpS*CQ
  let KP := 16*cpP*CQ
  let vCoef := |HierarchySourceStableBoundC1.stableConstant (2*CQ)|
  let evt := eventConstant (2*CQ)
  have hCQ₀ := zero_le_one.trans hCQ
  have hS₀ : 0 ≤ KS := by dsimp only [KS,cpS]; positivity
  have hP₀ : 0 ≤ KP := by dsimp only [KP,cpP]; positivity
  have hev : 0 ≤ evt := zero_le_one.trans (le_max_left _ _)
  obtain ⟨Cfine,hCf,hReduce⟩ := reduce (zero_le_one.trans hA) hW.le (zero_le_one.trans hC) hS₀ hP₀
  refine ⟨Cfine,hCf,?_⟩
  intro tol htol Csched hSched
  obtain ⟨d₀,hd₀,hRed⟩ := hReduce tol htol
  have hCoef : 0 ≤ vCoef*C := mul_nonneg (abs_nonneg _) (zero_le_one.trans hC)
  filter_upwards [hFine Csched hSched,scheduled_age hq hSched,quiet_width hq hCoef hd₀,
    ReceiverFineFeedbackPayment.price hq hqs hSh hev hy (show 0 ≤ Csched+1 by positivity) hd₀,
    ReceiverFineFeedbackPayment.price hq hqp hPh₀ hev hy (show 0 ≤ Csched+1 by positivity) hd₀] with L hRowsL hClock hQuietL hPriceS hPriceP
  intro ε η₀ T te S κ Λ Ccompare Cb Dphase Djet N n hq₀ degrees hNum hn hT₀ hT hte hS hEnd hSchedT hSchedE
    p u eQ eT hQ hTag hMatch hStable ψ Φ G
  dsimp only
  intro hPh hRows hJets hClosed hLower hActual hMacro hBox hCore hVar hXi hCover hAdj hCoarse hEntry
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let v := components q L κ Λ te S n μ Φ G (OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0))
  have hRaw := hRowsL degrees hNum hn hT₀ hT hte hS hEnd hSchedT p u eQ eT hQ hTag hMatch hStable ψ Φ G
    hPh hRows hJets hClosed hLower hActual hMacro hBox hCore hVar hXi hCover hAdj hSh hPh₀ hy zero_le_one hCoarse
  obtain ⟨hTe,hH₁⟩ := hClock n N hn.le te S T hte hS hEnd hSchedT hSchedE
  have hAge := div_nonneg hte (tau_pos q L n).le
  have hH := add_nonneg hAge hS
  have hMS := hPriceS n _ 1 hH hH₁ zero_le_one le_rfl cpS CQ v
  have hMP := hPriceP n _ 1 hH hH₁ zero_le_one le_rfl cpP CQ v
  obtain ⟨hA₀,_,hV₀,hθ₀,_,_⟩ := entry_components q L κ Λ te n μ Φ G
  have hVQ : (vCoef*ReferenceBox.width q L n)*C ≤ d₀ := by
    calc
      _ = (vCoef*C)*ReferenceBox.width q L n := by ring
      _ ≤ d₀ := hQuietL n
  exact hRed v (epsilon_pos (L_pos_of_log_eight_le hNum.1) q n).le hAge hTe
    (hA₀.trans hEntry) (hV₀.trans hEntry) (hθ₀.trans hEntry) hVQ hMS hMP hRaw.1 hRaw.2.1 hRaw.2.2

end EulerLean.Patch.OriginalFineWeightedFeedback

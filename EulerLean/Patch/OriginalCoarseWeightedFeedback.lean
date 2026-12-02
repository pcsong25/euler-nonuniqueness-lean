import EulerLean.Patch.OriginalCoarseLaterRows
import EulerLean.Patch.OriginalImpulseWeightedFeedback
import EulerLean.Patch.ReceiverCoarseWeightedIntegral

/-! The later coarser comparison on the original finite Euler families,
with the quadratic source derived from the outgoing donors on this prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalCoarseWeightedFeedback
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CorrectedEnergyStatic CanonicalSpatialRescaling ClusterCorrectedTransport
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedLowerShapeC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedStableRateC1 HierarchyQuietSelectedCoarseSlopeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open SelectedFineTriangularWeightedRemainderHelper WeightedWienerSpace HierarchyQuietSelectedAlignedMeanC1
open ReceiverFineWeightedIntegral ActivatedLargerObserverTailBounds ActivatedDeepGradientTails ReceiverImpulseWeightedIntegral
open QuietHierarchyEulerParameterFamily (Parameters)
open ReceiverMaterialSupremum ReceiverFineFeedbackPayment ReceiverCoarseWeightedIntegral
open scoped ENNReal Topology

/-- The genuine material coarser supremum with arbitrarily small feedback.
The empty coarser index set and genuine inherited section value are both
included. All coefficients precede the single scale and finite cutoff. -/
theorem on_original_histories {q B δ rn ap CQ K Cgeo M Cg Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc
    Ccentral Cqs Cqp Clinear Cfine τStar : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32)
    (hap : 0 < ap) (hCQ : 1 ≤ CQ) (hK : 16 ≤ K) (hM : 0 ≤ M) (hCg : 0 ≤ Cg) (hy : 0 ≤ Cy)
    (hMean : 0 ≤ CpMean) (hSh : 0 ≤ Csh) (hPh : 0 ≤ Cph) (hAct : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch)
    (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc) (hCent : 0 ≤ Ccentral) (hqs : 0 ≤ Cqs) (hqp : 0 ≤ Cqp)
    (hLinear : 0 ≤ Clinear) (hFineC : 0 ≤ Cfine) (hStar : 0 < τStar) :
    ∃ Ccoarse ≥ (1:ℝ), ∀ tol > (0:ℝ), ∀ Csched ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {ε η₀ T te S Λ Cproj Ccompare CphaseLower Cchart J : ℝ} {N n : ℕ} {hq₀ : 1 < q},
    ∀ (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    n < N → 0 < T → T ≤ 1 → 0 ≤ te → 0 ≤ S → time te (tau q L n) S ≤ T →
    T ≤ Csched*(∑ j ∈ Finset.Icc n N,tau q L j*(1+ell q L j)) →
    te ≤ Csched*(∑ j ∈ Finset.Icc (n+1) N,tau q L j*(1+ell q L j)) →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    QuietOffsetGrowthData q L (eventConstant (2*CQ)) N (QuietHierarchyInitialCarrier.tag eQ p) →
    ∀ (ψ : ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let f := time te (tau q L n)
    (∀ j : Fin (n+1), ActualReceiverCenteredPaths.ChartRows q L T j μ (Φ j)) →
    GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8) M Cg τStar J CpMean Cchart Cpatch Cproj Cy CphaseLower Ccompare
      (by norm_num) (fun _=>N) strength Ω μ n G →
    ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G →
    GraphSlopeData q L T (1/4) Λ (1/2) τStar Cg Cy (fun _=>N) μ n Φ G →
    ClosedParameterData q L T n μ Φ →
    PaidFullGradientCoordinateData q L T (1/4) Λ τStar Cy Cfine (fun _=>N) μ n Φ G →
    CurrentGradientPaidSlopeData Cs Cp Cc Ccentral Cqs Cqp Clinear Cfine Csh Cph Caction Cpatch Cy M Cg q L T (1/4) Λ τStar n N Ω μ Φ G →
    FineConfigurationData Cc q L T n μ Φ →
    ContinuousOn (coordinateMaximum q L (1/4) Λ μ n Φ G) (Icc 0 T) →
    (∀ t ∈ Icc (0:ℝ) T, HierarchySourceCurrentWeightedDefectC1.axes q L n (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ s ∈ Ioo (0:ℝ) S, (∑ i : Fin 4,variance (μ 1 n i (f s))) ≤ 8*CQ*(a q L n)^2) →
    ActivatedCoverage q L δ Cgeo K te (f S) N n (Ω 1) (μ 1) →
    (∀ s ∈ Ioo (0:ℝ) S, PresectionReceiverTail.OutgoingAt q L δ Cgeo K (f s) N n (Ω 1) (μ 1)) →
    PresectionEntryDiscrepancy.size q L (1/4) Λ n μ Φ G te ≤ epsilon q L n →
    let v := components q L (1/4) Λ te S n μ Φ G (OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0))
    (v.coarse:ℝ) ≤ Ccoarse*(epsilon q L n+(eta q L n)^2)+tol*ReceiverFineFeedbackPayment.total v := by
  obtain ⟨A,hA,hRaw⟩ := OriginalCoarseLaterRows.on_original_histories (Cgeo:=Cgeo)
    hq hδ hδmax hrn hrnmax hap hCQ hK hM hCg hy hMean hSh hPh hAct hPatch hCs hCp hCc hCent hqs hqp hLinear hFineC hStar
  obtain ⟨W,hW,hGreen⟩ := ReceiverCoarseWeightedIntegral.weighted_from_caps lambda_pos 2
  obtain ⟨_,_,hRate⟩ := OriginalReceiverWeight.on_charts
  let gap := HierarchyCentroidAverage.hessianConstant (ap/2)/4+12/(ap/2)^3
  let evt := eventConstant (2*CQ)
  let Kb := feedbackCoefficient M Cg Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral Cqs Cqp Clinear Cg (1/2)
  let Kf := fineCoefficient Cg Cfine Cc evt Cs Cp Caction Cpatch Cg
  let Kv := varianceCoefficient Cg gap CQ Cs Cp Caction Cpatch Cg
  let Kt := tailCoefficient Cg Cs Cp Caction Cpatch Cg
  have hEvt : 0 ≤ evt := zero_le_one.trans (le_max_left _ _)
  have hGap : 0 ≤ gap := by dsimp only [gap,HierarchyCentroidAverage.hessianConstant]; positivity
  have hKb : 0 ≤ Kb := by
    dsimp only [Kb,feedbackCoefficient,ActualCoarseAlignedCenterPreliminaryPayment.feedback,ActualCoarseCombinedPayment.rowFeedback,
      ActualCoarseGraphPayment.feedback,ActualCoarsePatchFeedback.feedbackCoefficient]
    have hAbs : 0 ≤ ActualCoarsePatchFeedback.absoluteConstant := by
      unfold ActualCoarsePatchFeedback.absoluteConstant HierarchyCentroidAverage.hessianConstant
      positivity
    positivity
  have hKf : 0 ≤ Kf := by dsimp only [Kf,fineCoefficient]; positivity
  have hKv : 0 ≤ Kv := by dsimp only [Kv,varianceCoefficient]; positivity
  have hKt : 0 ≤ Kt := by dsimp only [Kt,tailCoefficient]; positivity
  let Ks := Kv+Kt*A
  have hKs : 0 ≤ Ks := add_nonneg hKv (mul_nonneg hKt (zero_le_one.trans hA))
  obtain ⟨Ccoarse,hCo,hRed⟩ := OriginalImpulseWeightedFeedback.integral_payment hKs hW.le
  refine ⟨Ccoarse,hCo,?_⟩
  intro tol htol Csched hSched
  obtain ⟨d₀,hd₀,hPay⟩ := hRed tol htol
  filter_upwards [hRaw Csched hSched,hRate hq B CQ 0 le_rfl,scheduled_age hq hSched,
    ReceiverAuxiliaryFeedbackPayment.coarse hq hKb hKf hd₀] with L hR hWgt hClock hFB
  intro ε η₀ T te S Λ Cproj Ccompare CphaseLower Cchart J N n hq₀ degrees hNum hn hT₀ hT hte hS hEnd hSchT hSchE
    p u eQ eT hQ hTag hOffset ψ Φ G
  dsimp only
  intro hRows hGraph hActData hGSl hClosed hPaid hSlope hFine hCoarse hBox hVar hCover hAdj hEntry
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let τ := tau q L n
  let α := positionRatio q L n
  let aR := OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
  let v := components q L (1/4) Λ te S n μ Φ G aR
  let e := epsilon q L n
  let uη := (eta q L n)^2
  let tail := fun s => A*e*(1+te/τ+s)^2
  have hα : 0 ≤ α := (positionRatio_pos q L n).le
  have he : 0 ≤ e := (epsilon_pos (L_pos_of_log_eight_le hNum.1) q n).le
  have hη : 0 ≤ uη := sq_nonneg _
  obtain ⟨hE,_,hPI,_,hI⟩ := hR degrees hNum hn hT₀ hT hte hS hEnd hSchT p u eQ eT hQ hTag hOffset ψ Φ G
    hRows hGraph hActData hGSl hClosed hPaid hSlope hFine hCoarse hVar hCover hAdj
  obtain ⟨_,_,ha,hBounds,_⟩ := hWgt (Cb:=0) hn.le hT hte hS hEnd eQ p (μ 1) Φ hQ hBox hClosed
  have hLower : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo (0:ℝ) S)),lambda/2 ≤ aR s :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>(hBounds s (Ioo_subset_Icc_self hs)).1)
  have hCaps := component_bounds hte hS hEnd hClosed hCoarse ha
  have hGreenRow := hGreen (Cgap:=gap) (Cevt:=evt) (κ:=1/4) (Λ:=Λ) (σ:=1/2) (e:=A*e) (Tail:=tail)
    hM hCg hy hMean hSh hPh hAct hPatch hCs hCp hCc hCent hqs hqp hLinear hFineC (zero_le_one.trans hCQ)
    hEvt hCg (by norm_num) hGap hte hS (mul_nonneg (zero_le_one.trans hA) he)
    μ Φ G hPI (fun s hs=>(hI 0 ⟨le_rfl,hS⟩ s hs).2) ha hLower v.coarse (v.chart α) v.impulse
    (by
      intro s hs
      obtain ⟨_,_,_,_,hi,hc,hf⟩ := hCaps s (Ioo_subset_Icc_self hs)
      exact ⟨hc,by simpa [Components.chart,v,α,aR,μ,Real.coe_toNNReal _ (positionRatio_pos q L n).le] using hf,
        hi,mul_nonneg (mul_nonneg (zero_le_one.trans hA) he) (sq_nonneg _)⟩)
    (fun _ _=>le_rfl)
  obtain ⟨ht₁,_⟩ := hClock n N hn.le te S T hte hS hEnd hSchT hSchE
  have ht₀ := div_nonneg hte (tau_pos q L n).le
  have hZero (hn₀ : n=0) : v.coarse=0 := by
    subst n
    exact ReceiverAuxiliaryFeedbackPayment.empty_coarse _ _ _ _ _ _ _ _ _ _ hS
  have hF := hFB n v hZero
  have hEE : actualMaximum q L (1/4) Λ te n μ Φ G 0 ≤ e+uη := by
    simp only [actualMaximum,time,mul_zero,add_zero]
    exact ((entry_components q L (1/4) Λ te n μ Φ G).2.2.2.2.2.trans hEntry).trans (le_add_of_nonneg_right hη)
  have hSrc : Kv*uη+Kt*(A*e) ≤ Ks*(e+uη) := by
    dsimp only [Ks]; nlinarith only [mul_nonneg hKv he,mul_nonneg (mul_nonneg hKt (zero_le_one.trans hA)) hη]
  apply (norm_le_iff hS ha hE).2
  intro s hs
  have hE₀ : 0 ≤ actualMaximum q L (1/4) Λ te n μ Φ G s := NNReal.coe_nonneg _
  have h := hPay (add_nonneg he hη) ht₀ ht₁ hEE hF hSrc (hGreenRow s hs)
  change CurrentWeightedDifferenceIntegral.weight aR s*‖actualMaximum q L (1/4) Λ te n μ Φ G s‖ ≤ _
  rwa [Real.norm_eq_abs,abs_of_nonneg hE₀]

end EulerLean.Patch.OriginalCoarseWeightedFeedback

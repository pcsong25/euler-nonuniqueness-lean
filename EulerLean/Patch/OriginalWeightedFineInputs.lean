import EulerLean.Patch.OriginalOutgoingUpperColumns
import EulerLean.Patch.OriginalReceiverWeight
import EulerLean.Patch.ReceiverFineWeightedIntegral
import EulerLean.Patch.PresectionOriginalFineJets

/-! Printed pp. 55–57. The actual effective weight, material upper
columns and all fine integral rows on one later receiver prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalWeightedFineInputs
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CorrectedEnergyStatic CanonicalSpatialRescaling ClusterCorrectedTransport
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedLowerShapeC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedStableRateC1 SelectedFineTriangularWeightedRemainderHelper WeightedWienerSpace
open ReceiverFineWeightedIntegral ActivatedLargerObserverTailBounds ActivatedDeepGradientTails
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- In the positive-age comparison use the actual physical tags,
the lifts fixed on the original stopped interval, and the already
outgoing donors through the current prefix only. The source coefficient
and spectral upper bound precede every cutoff and every graph. -/
theorem on_stopped_charts {q B δ rn CQ K Cgeo Cf Ccentral Cqs Cqp τStar : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32) (hCQ : 1 ≤ CQ)
    (hK : 16 ≤ K) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf) (hqs : 0 ≤ Cqs) (hqp : 0 ≤ Cqp)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) (hStar : 0 < τStar) :
    ∃ A ≥ (1:ℝ), ∃ M > 0, ∀ c ≥ (0:ℝ), ∀ Csched ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {ε η₀ T te S κ Λ Cy Csh Cph Ccompare X Cb Dphase Djet : ℝ} {N n : ℕ} {hq₀ : 1 < q},
    ∀ (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    n < N → 0 < T → T ≤ 1 → 0 ≤ te → 0 ≤ S → time te (tau q L n) S ≤ T →
    T ≤ Csched*(∑ j ∈ Finset.Icc n N, tau q L j*(1+ell q L j)) →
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
    let H := te/τ+S
    let Cevt := eventConstant (2*CQ)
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
    (∀ s ∈ Ioo (0:ℝ) S, ‖(positionRatio q L n)⁻¹ • ((P 1 s).2.2-(P 0 s).2.2)‖ ≤ X) →
    ActivatedCoverage q L δ Cgeo K te (f S) N n (Ω 1) (μ 1) →
    (∀ s ∈ Ioo (0:ℝ) S, PresectionReceiverTail.OutgoingAt q L δ Cgeo K (f s) N n (Ω 1) (μ 1)) →
    ContinuousOn aR (Icc 0 S) ∧ IntegrableOn aR (Icc 0 S) ∧
    (∀ s ∈ Icc (0:ℝ) S, lambda/2 ≤ aR s ∧ aR s ≤ M ∧
      |(P 0 s).1.2.2| ≤ |HierarchySourceStableBoundC1.stableConstant (2*CQ)| * ReferenceBox.width q L n ∧
      c*|(P 0 s).1.2.2| ≤ 1/16) ∧
    IntegralData q L te S n N Ω μ Φ ∧
    ∀ s ∈ Ioo (0:ℝ) S, ForcePrices Cf Cqs Csh Cqp Cph Cevt Cy q L κ Λ te H X CQ n N Ω μ Φ G aR s ∧
      let Y := (A*epsilon q L n)*(1+te/τ+s)^2
      tailWeight q L (f s) N n (μ 0)+tailWeight q L (f s) N n (μ 1) ≤ Y ∧
      ‖(ReceiverFineResidualPrice.shapeTerms q L (f s) n N Ω μ Φ).2‖+
        |(ReceiverFineResidualPrice.phaseTerms q L (f s) n N Ω μ Φ).2| ≤ Y := by
  obtain ⟨A,hA,hUpper⟩ := OriginalOutgoingUpperColumns.on_original_history (Cgeo:=Cgeo) hK
  obtain ⟨M,hM,hRate⟩ := OriginalReceiverWeight.on_charts
  obtain ⟨_,_,_,_,hQuietFields⟩ := from_original_quiet_data
  obtain ⟨Cscaled,_,hScaled⟩ := OriginalScaledQueryAgreement.from_original
  have hr : 0 < 2*rn := by positivity
  have hr₁ : 2*rn ≤ 1/16 := by linarith only [hrnmax]
  obtain ⟨Lmin,_,hPatch⟩ := OriginalFamilyFinePatchSizeHelper.exists_threshold hq hδ hδmax hr hr₁ (Real.log 8)
  let Cevt := eventConstant (2*CQ)
  have hEvt : 0 ≤ Cevt := zero_le_one.trans (le_max_left _ _)
  refine ⟨A,hA,M,hM,?_⟩
  intro c hc Csched hSched
  filter_upwards [hRate hq B CQ c hc,SourceComparisonShortClock.eventually_finite_schedule hq hSched hStar,
    eventually_ge_atTop Lmin,eventually_ge_atTop (Real.log Cevt/(beta q+2))] with L hW hCl hMin hExtra
  intro ε η₀ T te S κ Λ Cy Csh Cph Ccompare X Cb Dphase Djet N n hq₀ degrees hNum hn hT₀ hT hte hS hEnd hSchedT
    p u eQ eT hQ hTag hMatch hStable ψ Φ G
  dsimp only
  intro hPh hRows hJets hClosed hLower hActual hMacro hBox hCore hVar hXi hCover hAdj
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let τ := tau q L n
  let f := time te τ
  let Z := TransportedCanonicalReference.reference 1 (Ω 1)
  let aR := OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
  have hτ := tau_pos q L n
  have hTimes (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : f s ∈ Icc (0:ℝ) T :=
    ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have hInner (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) : f s ∈ Ioo (0:ℝ) T :=
    ⟨add_pos_of_nonneg_of_pos hte (mul_pos hτ hs.1),
      (add_lt_add_of_le_of_lt (le_refl te) (mul_lt_mul_of_pos_left hs.2 hτ)).trans_le hEnd⟩
  have ht₁ (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) : f s ∈ Ioo (0:ℝ) 1 := ⟨(hInner s hs).1,(hInner s hs).2.trans_le hT⟩
  have hN := hNum
  obtain ⟨hL,hSc,_,_,hMargin,_,_,_,_,hWidth,hOuter,_⟩ := hN
  have hSize : 2*d q L n ≤ δ*R L n := by nlinarith only [hOuter n,(a_pos q L n).le,mul_pos hδ (R_pos L n)]
  obtain ⟨hNeutral,_⟩ := hQuietFields hq hδ hδmax hrn (hrnmax.trans (by norm_num)) degrees hNum hQ
  obtain ⟨_,_,hSq⟩ := hScaled hq hL hSc hδ hδmax hrn (hrnmax.trans (by norm_num)) hMargin hWidth hCQ hExtra
    hn hT₀ hT p u eQ eT hQ hTag hMatch ψ hBox Φ hPh
  have hFull : 0+τ*(T/τ) ≤ T := by rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hOffset := hSq (Fin.last n) 0 (T/τ) le_rfl (div_nonneg hT₀.le hτ.le) hFull
  have hQ₂ := OriginalReceiverStoppedHistory.quiet_radius_mono (show rn ≤ 2*rn by linarith only [hrn]) hQ
  have hCarrier := OriginalReceiverStoppedHistory.triggered_carrier hδ.le hT p (u 0) hTag ψ hMacro
  have hPatchAt (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) := (hPatch L hMin).2 n hn.le p (u 0) eQ eT hQ₂ hTag ψ (ht₁ s hs) (Z (f s))
    (hCarrier _ (hTimes s (Ioo_subset_Icc_self hs))) (hBox _ (hTimes s (Ioo_subset_Icc_self hs)) n le_rfl)
    (by simpa [Ω,μ,f,show 2*rn/2=rn by ring] using hCore s hs)
  have hClock (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) (j : Fin n) : f s/tau q L j ≤ τStar :=
    (div_le_div_of_nonneg_right (hInner s hs).2.le (tau_pos q L j).le).trans
      (hCl.2.2 j n N j.isLt T hT₀.le hSchedT).le
  have hBothVar (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) (h : Fin 2) :
      (∑ i : Fin 4,variance (μ h n i (f s))) ≤ 8*CQ*(a q L n)^2 := by
    fin_cases h
    · exact (hQ.2.2.2.2.2.2.2.2.2.2 (f s) (Ioo_subset_Icc_self (ht₁ s hs)) ⟨n,by omega⟩).2.2.2.le
    · exact hVar s hs
  have hAge (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) : f s/τ ≤ te/τ+S := by
    change (te+τ*s)/τ ≤ te/τ+S
    rw [add_div,show τ*s/τ=s from (div_eq_iff hτ.ne').2 (mul_comm τ s)]
    exact add_le_add le_rfl hs.2.le
  obtain ⟨_,hCont,hInt,hAB,hV⟩ := hW (Cb:=Cb) hn.le hT hte hS hEnd eQ p (μ 1) Φ hQ
    (fun t ht=>hBox t ht n le_rfl) hClosed
  have hLowerA : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo (0:ℝ) S)), lambda/2 ≤ aR s :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>(hAB s (Ioo_subset_Icc_self hs)).1)
  obtain ⟨hMaterial,hForces⟩ := actual_integrals hf hJac hqs hqp (L_pos_of_log_eight_le hL).le hEvt (zero_le_one.trans hCQ)
    hStatic hn.le Ω μ Φ G hClosed hJets hOffset hLower hActual hte hS hEnd hPatchAt hClock
    (fun s hs h=>(hRows (f s) (hTimes s hs) h).2) lambda_pos hInt hLowerA hAge hBothVar hXi
  refine ⟨hCont,hInt,(fun s hs=>⟨(hAB s hs).1,(hAB s hs).2,hV hStable s hs⟩),hMaterial,?_⟩
  intro s hs
  have htEnd : f s ≤ f S := add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2.le hτ.le)
  have h := hUpper hq hL hδ hδmax hn hSize hte hT hEnd hs.1.le (hInner s hs) htEnd p u eQ eT hQ hTag ψ
    hNeutral (hCarrier _ (hTimes s (Ioo_subset_Icc_self hs))) hCover (hAdj s hs) Φ G hRows (hVar s hs)
    hf hJac hqs hqp hStatic hJets hOffset hLower hActual (hPatchAt s hs) (hClock s hs)
  exact ⟨hForces s hs,h.2⟩

end EulerLean.Patch.OriginalWeightedFineInputs

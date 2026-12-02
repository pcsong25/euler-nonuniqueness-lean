import EulerLean.Patch.OriginalWeightedFineInputs
import EulerLean.Patch.ReceiverFineUnweightedIntegral
import EulerLean.Patch.ReceiverMaterialSupremum

/-! Printed pp. 55–57. The actual unit-weight fine comparison and material upper
columns on the original histories on one later receiver prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalUnweightedFineRows
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CorrectedEnergyStatic CanonicalSpatialRescaling ClusterCorrectedTransport
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedLowerShapeC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedStableRateC1 SelectedFineTriangularWeightedRemainderHelper WeightedWienerSpace
open ReceiverFineWeightedIntegral ActivatedLargerObserverTailBounds ActivatedDeepGradientTails
open QuietHierarchyEulerParameterFamily (Parameters)
open ReceiverMaterialSupremum
open SelectedFineTriangularComparisonHelper SelectedFinePhaseComparisonHelper
open ReceiverFineUnweightedIntegralHelper
open scoped ENNReal Topology

/-- Genuine original-history unit-weight fine rows and actual closed maxima.
The stable source has degree two; neutral sources have degree three. -/
theorem on_stopped_charts {q B δ rn CQ K Cgeo Cf Ccentral Cqs Cqp τStar : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32) (hCQ : 1 ≤ CQ)
    (hK : 16 ≤ K) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf) (hqs : 0 ≤ Cqs) (hqp : 0 ≤ Cqp)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) (hStar : 0 < τStar) :
    ∃ A ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∃ M > 0, ∀ Csched ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {ε η₀ T te S κ Λ Cy Csh Cph Ccompare Cb Dphase Djet : ℝ} {N n : ℕ} {hq₀ : 1 < q},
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
    (∀ s ∈ Ioo (0:ℝ) S, ‖(positionRatio q L n)⁻¹ • ((P 1 s).2.2-(P 0 s).2.2)‖ ≤ 1) →
    ActivatedCoverage q L δ Cgeo K te (f S) N n (Ω 1) (μ 1) →
    (∀ s ∈ Ioo (0:ℝ) S, PresectionReceiverTail.OutgoingAt q L δ Cgeo K (f s) N n (Ω 1) (μ 1)) →
    0 ≤ Csh → 0 ≤ Cph → 0 ≤ Cy →
    ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc 0 T) →
    let D := actualDifference q L te n μ Φ
    let v := components q L κ Λ te S n μ Φ G (fun _=>0)
    let Y := v.action+v.stable+v.coarse
    let Fcap := (v.expanding:ℝ)+Y+v.angle+positionRatio q L n*v.impulse
    let price := fun cq cl cp => feedbackPrice cq cl cp CQ (positionRatio q L n)
      (τ*h L^beta q) (eta q L n) Cevt Cy H 1 v.impulse Fcap Y
    let MS := price Cqs Csh (8448*(Cf*‖CenteredChart.axesCLM‖))
    let MP := price Cqp Cph (33792*‖CenteredChart.axesCLM‖)
    let vQ := |HierarchySourceStableBoundC1.stableConstant (2*CQ)| * ReferenceBox.width q L n
    let e := A*epsilon q L n
    ContinuousOn aR (Icc 0 S) ∧ IntegrableOn aR (Icc 0 S) ∧
    (∀ s ∈ Icc (0:ℝ) S, lambda/2 ≤ aR s ∧ aR s ≤ M ∧
      |(P 0 s).1.2.2| ≤ vQ ∧ C*|(P 0 s).1.2.2| ≤ 1/16) ∧
    IntegralData q L te S n N Ω μ Φ ∧
    (∀ s ∈ Ioo (0:ℝ) S,
      ‖(ReceiverFineResidualPrice.shapeTerms q L (f s) n N Ω μ Φ).2‖+
        |(ReceiverFineResidualPrice.phaseTerms q L (f s) n N Ω μ Φ).2| ≤ e*(1+te/τ+s)^2) ∧
    (∀ s ∈ Icc (0:ℝ) S,
      |(D s).1.1| ≤ |(D 0).1.1|+s*MS+e*s*(1+te/τ+s)^2 ∧
      |(D s).1.2.2| ≤ Real.exp (-(lambda/2)*s)*|(D 0).1.2.2|+
        (MS+vQ*C*((v.expanding:ℝ)+Y)+e*(1+te/τ+s)^2)/(lambda/2) ∧
      |(D s).2.1| ≤ |(D 0).2.1|+s*(C*((v.expanding:ℝ)+Y)+MP)+e*s*(1+te/τ+s)^2) ∧
    ((v.action:ℝ) ≤ |(D 0).1.1|+S*MS+e*(1+te/τ)^2*(1+S)^3 ∧
      (v.stable:ℝ) ≤ |(D 0).1.2.2|+
        (MS+vQ*C*((v.expanding:ℝ)+Y)+e*(1+te/τ)^2*(1+S)^2)/(lambda/2) ∧
      (v.angle:ℝ) ≤ |(D 0).2.1|+S*(C*((v.expanding:ℝ)+Y)+MP)+e*(1+te/τ)^2*(1+S)^3) := by
  obtain ⟨C,hC,hFine⟩ := ReceiverFineUnweightedIntegralHelper.from_actual_packets
  obtain ⟨A,hA,M,hM,hInput⟩ := OriginalWeightedFineInputs.on_stopped_charts (Cgeo:=Cgeo) (B:=B)
    hq hδ hδmax hrn hrnmax hCQ hK hf hJac hqs hqp hStatic hStar
  obtain ⟨Cscaled,_,hScaled⟩ := OriginalScaledQueryAgreement.from_original
  have hr : 0 < 2*rn := by positivity
  have hr₁ : 2*rn ≤ 1/16 := by linarith only [hrnmax]
  obtain ⟨Lmin,_,hPatch⟩ := OriginalFamilyFinePatchSizeHelper.exists_threshold hq hδ hδmax hr hr₁ (Real.log 8)
  let Cevt := eventConstant (2*CQ)
  refine ⟨A,hA,C,hC,M,hM,?_⟩
  intro Csched hSched
  filter_upwards [hInput C (zero_le_one.trans hC) Csched hSched,
    SourceComparisonShortClock.eventually_finite_schedule hq hSched hStar,
    eventually_ge_atTop Lmin,eventually_ge_atTop (Real.log Cevt/(beta q+2))] with L hFamily hClockAll hMin hExtra
  intro ε η₀ T te S κ Λ Cy Csh Cph Ccompare Cb Dphase Djet N n hq₀ degrees hNum hn hT₀ hT hte hS hEnd hSchedT
    p u eQ eT hQ hTag hMatch hStable ψ Φ G
  dsimp only
  intro hPh hRows hJets hClosed hLower hActual hMacro hBox hCore hVar hXi hCover hAdj hSh hPh₀ hy hCoarse
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let τ := tau q L n
  let f := time te τ
  let Z := TransportedCanonicalReference.reference 1 (Ω 1)
  let D := actualDifference q L te n μ Φ
  let v := components q L κ Λ te S n μ Φ G (fun _=>0)
  let Y := v.action+v.stable+v.coarse
  let α := positionRatio q L n
  let vQ := |HierarchySourceStableBoundC1.stableConstant (2*CQ)| * ReferenceBox.width q L n
  let e := A*epsilon q L n
  have hτ := tau_pos q L n
  have hEvt : 0 ≤ Cevt := zero_le_one.trans (le_max_left _ _)
  have hvQ : 0 ≤ vQ := mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _))
  have he : 0 ≤ e := mul_nonneg (zero_le_one.trans hA) (epsilon_pos (L_pos_of_log_eight_le hNum.1) q n).le
  obtain ⟨haC,haI,hBounds,hIntegral,hForce⟩ := hFamily degrees hNum hn hT₀ hT hte hS hEnd hSchedT
    p u eQ eT hQ hTag hMatch hStable ψ Φ G hPh hRows hJets hClosed hLower hActual hMacro hBox hCore hVar hXi hCover hAdj
  have hTimes (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : f s ∈ Icc (0:ℝ) T :=
    ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have hInner (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) : f s ∈ Ioo (0:ℝ) T :=
    ⟨add_pos_of_nonneg_of_pos hte (mul_pos hτ hs.1),
      (add_lt_add_of_le_of_lt (le_refl te) (mul_lt_mul_of_pos_left hs.2 hτ)).trans_le hEnd⟩
  have hN := hNum
  obtain ⟨hL,hSc,_,_,hMargin,_,_,_,_,hWidth,_⟩ := hN
  obtain ⟨_,_,hSq⟩ := hScaled hq hL hSc hδ hδmax hrn (hrnmax.trans (by norm_num)) hMargin hWidth hCQ hExtra
    hn hT₀ hT p u eQ eT hQ hTag hMatch ψ hBox Φ hPh
  have hFull : 0+τ*(T/τ) ≤ T := by rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hOffset := hSq (Fin.last n) 0 (T/τ) le_rfl (div_nonneg hT₀.le hτ.le) hFull
  have hQ₂ := OriginalReceiverStoppedHistory.quiet_radius_mono (show rn ≤ 2*rn by linarith only [hrn]) hQ
  have hCarrier := OriginalReceiverStoppedHistory.triggered_carrier hδ.le hT p (u 0) hTag ψ hMacro
  have hPatchAt (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) := (hPatch L hMin).2 n hn.le p (u 0) eQ eT hQ₂ hTag ψ
    (show f s ∈ Ioo (0:ℝ) 1 from ⟨(hInner s hs).1,(hInner s hs).2.trans_le hT⟩) (Z (f s))
    (hCarrier _ (hTimes s (Ioo_subset_Icc_self hs))) (hBox _ (hTimes s (Ioo_subset_Icc_self hs)) n le_rfl)
    (by simpa [Ω,μ,f,show 2*rn/2=rn by ring] using hCore s hs)
  have hClock (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) (j : Fin n) : f s/tau q L j ≤ τStar :=
    (div_le_div_of_nonneg_right (hInner s hs).2.le (tau_pos q L j).le).trans
      (hClockAll.2.2 j n N j.isLt T hT₀.le hSchedT).le
  have hBothVar (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) (h : Fin 2) :
      (∑ i : Fin 4,variance (μ h n i (f s))) ≤ 8*CQ*(a q L n)^2 := by
    fin_cases h
    · exact (hQ.2.2.2.2.2.2.2.2.2.2 (f s) ⟨(hInner s hs).1.le,(hInner s hs).2.le.trans hT⟩ ⟨n,by omega⟩).2.2.2.le
    · exact hVar s hs
  have hRate : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo (0:ℝ) S)),
      lambda/2 ≤ OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0) s :=
    (ae_restrict_mem measurableSet_Ioo).mono
    (fun s hs=>(hBounds s (Ioo_subset_Icc_self hs)).1)
  have hAge (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) : f s/τ ≤ te/τ+S := by
    change (te+τ*s)/τ ≤ te/τ+S
    rw [add_div,show τ*s/τ=s from (div_eq_iff hτ.ne').2 (mul_comm τ s)]
    exact add_le_add le_rfl hs.2.le
  have hPackets (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) := by
    have hAt := ReceiverFineResidualPrice.at_query hf hJac hqs hqp (L_pos_of_log_eight_le hL).le hEvt
      (zero_le_one.trans hCQ) hStatic hn.le Ω μ Φ G hJets hOffset hLower hActual (hPatchAt s hs)
      (hInner s hs) (rfl : time te τ s=f s) (hClock s hs)
      (fun h=>(hRows (f s) (hTimes s (Ioo_subset_Icc_self hs)) h).2)
      hS lambda_pos (Ioo_subset_Icc_self hs) haI hRate (hAge s hs) (hBothVar s hs) (hXi s hs)
    exact And.intro hAt.2.2.2.2.2.2.1 (And.intro hAt.2.2.2.2.2.2.2.1
      (And.intro hAt.2.2.2.2.2.2.2.2.1 hAt.2.2.2.2.2.2.2.2.2.1))
  have hZeroI : IntegrableOn (fun _:ℝ=>(0:ℝ)) (Icc (0:ℝ) S) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp intervalIntegrable_const
  have hCaps := component_bounds hte hS hEnd hClosed hCoarse hZeroI
  have hCaps0 (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) := hCaps s hs
  simp only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,one_mul] at hCaps0
  have hUnit := hFine 2 hf.le hqs hSh hqp hPh₀ hEvt hy (zero_le_one.trans hCQ) hS hte he he
    Ω μ Φ G hIntegral hPackets
    (fun s hs h=>(hRows (f s) (hTimes s hs) h).2.1)
    (fun s hs=>(hBounds s (Ioo_subset_Icc_self hs)).2.2.2) hBothVar hXi
    v.impulse v.expanding Y v.angle vQ.toNNReal
    (by
      intro s hs
      obtain ⟨hA,hU,hV,hP,hI,hE,_⟩ := hCaps0 s hs
      refine ⟨hI,hU,?_,hP,(hBounds s hs).2.2.1.trans (Real.le_coe_toNNReal _)⟩
      dsimp only [Y]
      exact add_le_add (add_le_add hA hV) hE)
    (by
      intro s hs
      have h := (hForce s hs).2.2
      exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h,(le_add_of_nonneg_left (norm_nonneg _)).trans h⟩)
  let Fcap := (v.expanding:ℝ)+Y+v.angle+α*v.impulse
  let MS := feedbackPrice Cqs Csh (8448*(Cf*‖CenteredChart.axesCLM‖)) CQ α
    (τ*h L^beta q) (eta q L n) Cevt Cy (te/τ+S) 1 v.impulse Fcap Y
  let MP := feedbackPrice Cqp Cph (33792*‖CenteredChart.axesCLM‖) CQ α
    (τ*h L^beta q) (eta q L n) Cevt Cy (te/τ+S) 1 v.impulse Fcap Y
  have hα : 0 ≤ α := (positionRatio_pos q L n).le
  have hH : 0 ≤ te/τ+S := add_nonneg (div_nonneg hte hτ.le) hS
  have hCQ₀ : 0 ≤ CQ := zero_le_one.trans hCQ
  have hAcoeff : 0 ≤ τ*h L^beta q := mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)
  have hMS : 0 ≤ MS := by dsimp only [MS,Fcap,feedbackPrice];positivity
  have hMP : 0 ≤ MP := by dsimp only [MP,Fcap,feedbackPrice];positivity
  have hUnitRows : ∀ s ∈ Icc (0:ℝ) S,
      |(D s).1.1| ≤ |(D 0).1.1|+s*MS+e*s*(1+te/τ+s)^2 ∧
      |(D s).1.2.2| ≤ Real.exp (-(lambda/2)*s)*|(D 0).1.2.2|+
        (MS+vQ*C*((v.expanding:ℝ)+Y)+e*(1+te/τ+s)^2)/(lambda/2) ∧
      |(D s).2.1| ≤ |(D 0).2.1|+s*(C*((v.expanding:ℝ)+Y)+MP)+e*s*(1+te/τ+s)^2 := by
    simpa only [Real.coe_toNNReal _ hvQ] using hUnit.2
  obtain ⟨ta,hta,tv,htv,tp,htp,hMax,hAM,hVM,hPM⟩ := supremum_rows 2 hS hte hMS hMP
    (zero_le_one.trans hC) (by positivity : 0 ≤ (v.expanding:ℝ)+Y) hvQ he he Ω μ Φ hIntegral hUnitRows
  obtain ⟨hD,_⟩ := continuous_paths hte hEnd hClosed hCoarse
  refine ⟨haC,haI,hBounds,hIntegral,(fun s hs=>(hForce s hs).2.2),hUnitRows,?_,?_,?_⟩
  · apply (norm_le_iff hS hZeroI hD.fst.fst).2
    intro s hs
    simpa [CurrentWeightedDifferenceIntegral.weight,Real.norm_eq_abs,v,D,μ,MS,MP,Fcap,Y,α,τ,e,Cevt,vQ] using ((hMax s hs).1.trans hAM)
  · apply (norm_le_iff hS hZeroI hD.fst.snd.snd).2
    intro s hs
    simpa [CurrentWeightedDifferenceIntegral.weight,Real.norm_eq_abs,v,D,μ,MS,MP,Fcap,Y,α,τ,e,Cevt,vQ] using ((hMax s hs).2.1.trans hVM)
  · apply (norm_le_iff hS hZeroI hD.snd.fst).2
    intro s hs
    simpa [CurrentWeightedDifferenceIntegral.weight,Real.norm_eq_abs,v,D,μ,MS,MP,Fcap,Y,α,τ,e,Cevt,vQ] using ((hMax s hs).2.2.trans hPM)

end EulerLean.Patch.OriginalUnweightedFineRows

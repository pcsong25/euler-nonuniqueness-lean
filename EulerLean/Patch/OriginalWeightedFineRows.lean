import EulerLean.Patch.OriginalWeightedFineInputs
import EulerLean.Patch.ReceiverMaterialSupremum

/-! Printed pp. 55–57. The actual effective weight, material upper
columns and all fine integral rows on one later receiver prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalWeightedFineRows
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CorrectedEnergyStatic CanonicalSpatialRescaling ClusterCorrectedTransport
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedLowerShapeC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedStableRateC1 SelectedFineTriangularWeightedRemainderHelper WeightedWienerSpace
open ReceiverFineWeightedIntegral ActivatedLargerObserverTailBounds ActivatedDeepGradientTails
open QuietHierarchyEulerParameterFamily (Parameters)
open ReceiverMaterialSupremum
open scoped ENNReal Topology

/-- The three closed weighted suprema follow from the original material
paths and their actual upper fields on a common later prefix. All three
coefficients precede the schedule, scale, cutoff and phase. -/
theorem on_stopped_charts {q B δ rn CQ K Cgeo Cf Ccentral Cqs Cqp τStar : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32) (hCQ : 1 ≤ CQ)
    (hK : 16 ≤ K) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf) (hqs : 0 ≤ Cqs) (hqp : 0 ≤ Cqp)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) (hStar : 0 < τStar) :
    ∃ A ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∃ W > 0, ∀ Csched ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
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
    0 ≤ Csh → 0 ≤ Cph → 0 ≤ Cy → 0 ≤ X →
    ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc 0 T) →
    let D := actualDifference q L te n μ Φ
    let v := components q L κ Λ te S n μ Φ G aR
    let price := fun cq cl cp => feedbackPrice cq cl cp CQ (positionRatio q L n)
      (τ*h L^beta q) (eta q L n) Cevt Cy H X v.impulse (v.chart (positionRatio q L n)) v.coarse
    let MS := price Cqs Csh (8448*(Cf*‖CenteredChart.axesCLM‖))
    let MP := price Cqp Cph (33792*‖CenteredChart.axesCLM‖)
    let vQ := |HierarchySourceStableBoundC1.stableConstant (2*CQ)| * ReferenceBox.width q L n
    let src := A*epsilon q L n*(1+te/τ)^2*W
    (v.action:ℝ) ≤ |(D 0).1.1|+4*MS/lambda+src ∧
    (v.stable:ℝ) ≤ |(D 0).1.2.2|+4*(vQ*C*((v.expanding:ℝ)+v.action)+MS)/lambda+src ∧
    (v.angle:ℝ) ≤ |(D 0).2.1|+4*(C*((v.action:ℝ)+v.expanding+v.stable)+MP)/lambda+src := by
  obtain ⟨C,hC,W,hW,hGreen⟩ := weighted_from_caps lambda_pos 2
  obtain ⟨A,hA,_,_,hInput⟩ := OriginalWeightedFineInputs.on_stopped_charts (Cgeo:=Cgeo) (B:=B)
    hq hδ hδmax hrn hrnmax hCQ hK hf hJac hqs hqp hStatic hStar
  refine ⟨A,hA,C,hC,W,hW,?_⟩
  intro Csched hSched
  filter_upwards [hInput C (zero_le_one.trans hC) Csched hSched] with L hFamily
  intro ε η₀ T te S κ Λ Cy Csh Cph Ccompare X Cb Dphase Djet N n hq₀ degrees hNum hn hT₀ hT hte hS hEnd hSchedT
    p u eQ eT hQ hTag hMatch hStable ψ Φ G
  dsimp only
  intro hPh hRows hJets hClosed hLower hActual hMacro hBox hCore hVar hXi hCover hAdj hSh hPh₀ hy hX hCoarse
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let τ := tau q L n
  let aR := OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
  let v := components q L κ Λ te S n μ Φ G aR
  let α := positionRatio q L n
  let vQ := |HierarchySourceStableBoundC1.stableConstant (2*CQ)| * ReferenceBox.width q L n
  have hα : 0 ≤ α := (positionRatio_pos q L n).le
  have hτ := (tau_pos q L n).le
  have hvQ : 0 ≤ vQ := mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg hτ (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _))
  have he := (epsilon_pos (L_pos_of_log_eight_le hNum.1) q n).le
  have hSrc := mul_nonneg (zero_le_one.trans hA) he
  obtain ⟨_,ha,hBounds,hIntegral,hForce⟩ := hFamily degrees hNum hn hT₀ hT hte hS hEnd hSchedT
    p u eQ eT hQ hTag hMatch hStable ψ Φ G hPh hRows hJets hClosed hLower hActual hMacro hBox hCore hVar hXi hCover hAdj
  have hRate : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo (0:ℝ) S)),lambda/2 ≤ aR s :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>(hBounds s (Ioo_subset_Icc_self hs)).1)
  have hCaps := component_bounds hte hS hEnd hClosed hCoarse ha
  have hH := add_nonneg (div_nonneg hte hτ) hS
  have hEvt : 0 ≤ eventConstant (2*CQ) := zero_le_one.trans (le_max_left _ _)
  have hRowsW := hGreen hf.le hqs hSh hqp hPh₀ hEvt hy (zero_le_one.trans hCQ) hH hX hS hte hSrc hSrc
    Ω μ Φ G hIntegral (fun s hs=>(hForce s hs).1) ha hRate
    v.impulse (v.chart α) v.coarse v.action v.expanding v.stable vQ.toNNReal
    (by
      intro s hs
      obtain ⟨hA,hU,hV,_,hI,hE,hF⟩ := hCaps s (Ioo_subset_Icc_self hs)
      exact ⟨hI,by simpa [Components.chart,v,α,aR,μ,Real.coe_toNNReal _ (positionRatio_pos q L n).le] using hF,
        hE,hA,hU,hV,(hBounds s (Ioo_subset_Icc_self hs)).2.2.1.trans (Real.le_coe_toNNReal _)⟩)
    (fun s hs h=>(hRows _ ⟨add_nonneg hte (mul_nonneg hτ hs.1),
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ)).trans hEnd⟩ h).2.1)
    (fun s hs=>(hBounds s (Ioo_subset_Icc_self hs)).2.2.2)
    (by
      intro s hs
      have h := (hForce s hs).2.2
      exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h,(le_add_of_nonneg_left (norm_nonneg _)).trans h⟩)
  obtain ⟨hD,_⟩ := continuous_paths hte hEnd hClosed hCoarse
  refine ⟨(norm_le_iff hS ha hD.fst.fst).2 ?_,(norm_le_iff hS ha hD.fst.snd.snd).2 ?_,
    (norm_le_iff hS ha hD.snd.fst).2 ?_⟩
  · intro s hs
    simpa [Real.norm_eq_abs,v,α,aR,μ] using (hRowsW s hs).1
  · intro s hs
    simpa [Real.norm_eq_abs,v,α,aR,μ,Real.coe_toNNReal _ hvQ,vQ] using (hRowsW s hs).2.1
  · intro s hs
    simpa [Real.norm_eq_abs,v,α,aR,μ] using (hRowsW s hs).2.2

end EulerLean.Patch.OriginalWeightedFineRows

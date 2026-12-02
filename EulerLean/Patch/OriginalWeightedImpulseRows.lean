import EulerLean.Patch.OriginalWeightedFineInputs
import EulerLean.Patch.OriginalOutgoingUpperColumns
import EulerLean.Patch.OriginalReceiverWeight
import EulerLean.Patch.ReceiverFineWeightedIntegral
import EulerLean.Patch.PresectionOriginalFineJets
import EulerLean.Patch.OriginalReceiverUpperTaylor
import EulerLean.Patch.ReceiverImpulseWeightedIntegral
import EulerLean.Patch.ReceiverMaterialSupremum

/-! Printed pp. 55–57. The actual original-history scaled impulse,
its physical/native prices, and its closed weighted supremum row. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalWeightedImpulseRows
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

/-- The literal scaled offset difference at original physical time. -/
def physicalImpulse (q L : ℝ) (n : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (t : ℝ) : Plane :=
  (positionRatio q L n)⁻¹ •
    ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t).2.2-
      (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t).2.2)

private theorem physical_scale {q L T te s : ℝ} {n N : ℕ}
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    (hJets : ActualParameterJetsData q L T n N Ω μ Φ)
    (ht : time te (tau q L n) s ∈ Ioo (0:ℝ) T) :
    HasDerivAt (physicalImpulse q L n μ Φ) (deriv (physicalImpulse q L n μ Φ) (time te (tau q L n) s))
      (time te (tau q L n) s) ∧
    deriv (actualImpulse q L te n μ Φ) s=
      tau q L n • deriv (physicalImpulse q L n μ Φ) (time te (tau q L n) s) := by
  have hP := ActualCoarseParameterDifferenceIntegral.physical_jet hJets (Fin.last n) ht
  have hx := HasDerivAt.const_smul ((positionRatio q L n)⁻¹) hP.snd.snd
  have hPhysical : HasDerivAt (physicalImpulse q L n μ Φ)
      (deriv (physicalImpulse q L n μ Φ) (time te (tau q L n) s)) (time te (tau q L n) s) :=
    hx.differentiableAt.hasDerivAt
  have hClock : HasDerivAt (fun z => time te (tau q L n) z) (tau q L n) s := by
    simpa only [time,mul_one,id_eq] using ((hasDerivAt_id s).const_mul (tau q L n)).const_add te
  exact ⟨hPhysical,(hPhysical.scomp s hClock).deriv⟩

private theorem price_factor {q L te S κ Λ Cy Cevt Cc Cv : ℝ} {n : ℕ}
    {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ} {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    {G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ} (aR P : ℝ → ℝ) (s : ℝ) :
    numericalPrice q L te S κ Λ Cy Cevt Cc Cv n μ Φ G aR P s=
      CurrentWeightedDifferenceIntegral.weight aR s *
        numericalPrice q L te S κ Λ Cy Cevt Cc Cv n μ Φ G (fun _=>0) P s := by
  simp only [numericalPrice,CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,
    neg_zero,Real.exp_zero,one_mul]
  ring

/-! Same original histories and graph outputs, with the actual effective rate. -/
theorem on_stopped_charts {q B δ rn CQ K Cgeo Cf Ccentral Cqs Cqp τStar : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32) (hCQ : 1 ≤ CQ)
    (hK : 16 ≤ K) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf) (hqs : 0 ≤ Cqs) (hqp : 0 ≤ Cqp)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) (hStar : 0 < τStar) :
    ∃ A ≥ (1:ℝ), ∃ M > 0, ∃ W > 0, ∀ Csched ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {ε η₀ T te S Λ Cy Csh Cph Ccompare X Cb Dphase Djet Cc Cproj cGap σObs Rgraph Mgraph Cgraph J Cp Cchart Cpatch : ℝ} {N n : ℕ} {hq₀ : 1 < q},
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
    ActualLowerShapeData q L T (1/4) Λ τStar Cy Csh μ n Φ G →
    ActualCoordinateData q L T (1/4) Λ τStar Cy Cph Ccompare μ n Φ G →
    (∀ z ∈ Icc (0:ℝ) T, ∀ j ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ v => Z v+(R L j:Plane)) z ≤ δ*R L j) →
    (∀ z ∈ Icc (0:ℝ) T, ∀ j ≤ n, HierarchySourceCurrentWeightedDefectC1.axes q L j (μ 1) z ∈ SourceQuietChartClosure.sourceBox) →
    (∀ s ∈ Ioo (0:ℝ) S, SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (centers (μ 1 n)) (f s) ≤ d q L n*rn) →
    (∀ s ∈ Ioo (0:ℝ) S, (∑ i : Fin 4,variance (μ 1 n i (f s))) ≤ 8*CQ*(a q L n)^2) →
    (∀ s ∈ Ioo (0:ℝ) S, ‖(positionRatio q L n)⁻¹ • ((P 1 s).2.2-(P 0 s).2.2)‖ ≤ X) →
    ActivatedCoverage q L δ Cgeo K te (f S) N n (Ω 1) (μ 1) →
    (∀ s ∈ Ioo (0:ℝ) S, PresectionReceiverTail.OutgoingAt q L δ Cgeo K (f s) N n (Ω 1) (μ 1)) →
    GraphComparisonData cGap q L T (1/4) Λ σObs Rgraph Mgraph Cgraph τStar J Cp Cchart Cpatch Cproj Cy Cph Ccompare
      (by norm_num) (fun _=>N) strength Ω μ n G →
    FineConfigurationData Cc q L T n μ Φ → SelectedSharpFinePatchData q L rn T n N Ω μ →
    0 ≤ Cc → 0 ≤ Cy → 0 ≤ X →
    ContinuousOn (coordinateMaximum q L (1/4) Λ μ n Φ G) (Icc 0 T) →
    let ξ := actualImpulse q L te n μ Φ
    let Ptail := fun s => (A*epsilon q L n)*(1+te/τ+s)^2
    let Qprice := numericalPrice q L te S (1/4) Λ Cy Cevt Cc CQ n μ Φ G (fun _=>0) Ptail
    let v := components q L (1/4) Λ te S n μ Φ G aR
    let Mprice := impulseFeedback (τ*h L^beta q) (positionRatio q L n) Cy Cevt Cc H
      v.impulse (v.chart (positionRatio q L n)) v.coarse
    let Eprice := impulseSource (positionRatio q L n) Cevt CQ H (eta q L n) X (A*epsilon q L n)
    ContinuousOn aR (Icc 0 S) ∧ IntegrableOn aR (Icc 0 S) ∧
    (∀ s ∈ Icc (0:ℝ) S,lambda/2 ≤ aR s ∧ aR s ≤ M) ∧
    AbsolutelyContinuousOnInterval ξ 0 S ∧ IntegrableOn (deriv ξ) (Icc 0 S) ∧
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt ξ (deriv ξ s) s) ∧
    (∀ s ∈ Icc (0:ℝ) S, ξ s=ξ 0+∫ z in 0..s,deriv ξ z ∧
      ‖ξ s‖ ≤ ‖ξ 0‖+∫ z in 0..s,‖deriv ξ z‖) ∧
    (∀ s ∈ Ioo (0:ℝ) S,
      HasDerivAt (physicalImpulse q L n μ Φ) (deriv (physicalImpulse q L n μ Φ) (f s)) (f s) ∧
      deriv ξ s=τ • deriv (physicalImpulse q L n μ Φ) (f s) ∧
      τ*‖deriv (physicalImpulse q L n μ Φ) (f s)‖ ≤
        numericalPrice q L te S (1/4) Λ Cy Cevt Cc CQ n μ Φ G (fun _=>0) Ptail s ∧
      ‖deriv ξ s‖ ≤ numericalPrice q L te S (1/4) Λ Cy Cevt Cc CQ n μ Φ G (fun _=>0) Ptail s ∧
      CurrentWeightedDifferenceIntegral.weight aR s*‖deriv ξ s‖ ≤
        numericalPrice q L te S (1/4) Λ Cy Cevt Cc CQ n μ Φ G aR Ptail s) ∧
    ContinuousOn Qprice (Icc 0 S) ∧ IntegrableOn Qprice (Icc 0 S) ∧
    (∀ s ∈ Icc (0:ℝ) S,‖ξ s‖ ≤ ‖ξ 0‖+∫ z in 0..s,Qprice z) ∧
    (v.impulse:ℝ) ≤ ‖ξ 0‖+4*Mprice/lambda+Eprice*(1+te/τ)^2*W := by
  obtain ⟨W,hW,hGreen⟩ := ReceiverImpulseWeightedIntegral.weighted_from_caps lambda_pos 2
  obtain ⟨A,hA,M,hM,hInput⟩ := OriginalWeightedFineInputs.on_stopped_charts (Cgeo:=Cgeo) (B:=B)
    hq hδ hδmax hrn hrnmax hCQ hK hf hJac hqs hqp hStatic hStar
  obtain ⟨Cscaled,_,hScaled⟩ := OriginalScaledQueryAgreement.from_original
  let Cevt := eventConstant (2*CQ)
  refine ⟨A,hA,M,hM,W,hW,?_⟩
  intro Csched hSched
  filter_upwards [hInput 0 le_rfl Csched hSched,
    SourceComparisonShortClock.eventually_finite_schedule hq hSched hStar,
    eventually_ge_atTop (Real.log Cevt/(beta q+2))] with L hFamily hCl hExtra
  intro ε η₀ T te S Λ Cy Csh Cph Ccompare X Cb Dphase Djet Cc Cproj cGap σObs Rgraph Mgraph Cgraph J Cp Cchart Cpatch
    N n hq₀ degrees hNum hn hT₀ hT hte hS hEnd hSchedT p u eQ eT hQ hTag hMatch hStable ψ Φ G
  dsimp only
  intro hPh hRows hJets hClosed hLower hActual hMacro hBox hCore hVar hXi hCover hAdj
    hGraph hFine hSharp hc hy hX hCoarse
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let τ := tau q L n
  let f := time te τ
  let aR := OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
  let ξ := actualImpulse q L te n μ Φ
  let Ptail := fun s => (A*epsilon q L n)*(1+te/τ+s)^2
  let v := components q L (1/4) Λ te S n μ Φ G aR
  have hτ := tau_pos q L n
  have hTimes (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : f s ∈ Icc (0:ℝ) T :=
    ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have hInner (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) : f s ∈ Ioo (0:ℝ) T :=
    ⟨add_pos_of_nonneg_of_pos hte (mul_pos hτ hs.1),
      (add_lt_add_of_le_of_lt (le_refl te) (mul_lt_mul_of_pos_left hs.2 hτ)).trans_le hEnd⟩
  obtain ⟨haC,ha,hAB,_,hForce⟩ := hFamily degrees hNum hn hT₀ hT hte hS hEnd hSchedT
    p u eQ eT hQ hTag hMatch hStable ψ Φ G hPh hRows hJets hClosed hLower hActual hMacro hBox hCore hVar hXi hCover hAdj
  have hN := hNum
  obtain ⟨hL,hSc,_,_,hMargin,_,_,_,_,hWidth,hOuter,_⟩ := hN
  have hSize : 2*d q L n ≤ δ*R L n := by nlinarith only [hOuter n,(a_pos q L n).le,mul_pos hδ (R_pos L n)]
  obtain ⟨_,_,hSq⟩ := hScaled hq hL hSc hδ hδmax hrn (hrnmax.trans (by norm_num)) hMargin hWidth hCQ hExtra
    hn hT₀ hT p u eQ eT hQ hTag hMatch ψ hBox Φ hPh
  have hFull : 0+τ*(T/τ) ≤ T := by rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hOffset := hSq (Fin.last n) 0 (T/τ) le_rfl (div_nonneg hT₀.le hτ.le) hFull
  have hCarrier := OriginalReceiverStoppedHistory.triggered_carrier hδ.le hT p (u 0) hTag ψ hMacro
  have hUpper (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) :=
    OriginalReceiverUpperTaylor.at_time hL hδ.le hδmax hn.le hSize hT
      (hTimes s (Ioo_subset_Icc_self hs)) p (u 0) eQ eT hQ hTag ψ (Φ (Fin.last n))
      (hCarrier _ (hTimes s (Ioo_subset_Icc_self hs))) hRows
  have hClock (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) (j : Fin n) : f s/tau q L j ≤ τStar :=
    (div_le_div_of_nonneg_right (hInner s hs).2.le (tau_pos q L j).le).trans
      (hCl.2.2 j n N j.isLt T hT₀.le hSchedT).le
  have hBothVar (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) (h : Fin 2) :
      (∑ i : Fin 4,variance (μ h n i (f s))) ≤ 8*CQ*(a q L n)^2 := by
    fin_cases h
    · exact (hQ.2.2.2.2.2.2.2.2.2.2 (f s) (Ioo_subset_Icc_self ⟨(hInner s hs).1,(hInner s hs).2.trans_le hT⟩) ⟨n,by omega⟩).2.2.2.le
    · exact hVar s hs
  have hRaw := hGraph.1.1
  have hMean : MeanBallDerivativeData q L T (1/4) Λ τStar strength μ n G := hRaw.2.2.2.2.2.2.2.2.2.2.1
  have hCentered : CenteredLowerFieldData q L T (1/4) Λ τStar Cproj strength μ n G := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTail (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) := (hForce s hs).2.1
  have hEvt : 0 ≤ Cevt := zero_le_one.trans (le_max_left _ _)
  obtain ⟨hAC,hI,hD,hFTC,hPrice⟩ := integrals_from_query (aRate:=aR) (P:=Ptail) hq hL hSc hy hEvt (zero_le_one.trans hCQ)
    Ω μ Φ G hClosed hJets hMean hCentered hActual hFine hRows hOffset hSharp hte hS hEnd hClock
    (fun s hs=>⟨_,hUpper s hs⟩) hBothVar hTail
  have hUn (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) :
      ‖deriv ξ s‖ ≤ numericalPrice q L te S (1/4) Λ Cy Cevt Cc CQ n μ Φ G (fun _=>0) Ptail s := by
    apply (mul_le_mul_iff_right₀ (show 0 < CurrentWeightedDifferenceIntegral.weight aR s from Real.exp_pos _)).mp
    exact (hPrice s hs).trans_eq (price_factor aR Ptail s)
  obtain ⟨hDC,hEC⟩ := continuous_paths hte hEnd hClosed hCoarse
  have hξC : ContinuousOn ξ (Icc 0 S) := (continuousOn_const (c:=(positionRatio q L n)⁻¹)).smul hDC.snd.snd
  let Qprice := numericalPrice q L te S (1/4) Λ Cy Cevt Cc CQ n μ Φ G (fun _=>0) Ptail
  have hPC : ContinuousOn Ptail (Icc 0 S) := by fun_prop
  have hPriceC : ContinuousOn Qprice (Icc 0 S) := by
    have hCalc : ContinuousOn (fun s =>
      (32*(τ*h L^beta q)+Ptail s)*‖ξ s‖+
      (135168*(τ*h L^beta q)*(5+4*Cy)*Cevt*(positionRatio q L n)^2*(te/τ+S)+
        (368640+12288*Cy)*(τ*h L^beta q))*coordinateMaximum q L (1/4) Λ μ n Φ G (f s)+
      2048*Cc*(τ*h L^beta q)*‖actualDifference q L te n μ Φ s‖+
      Ptail s*(Cevt*(positionRatio q L n)^2*(te/τ+S)+64)+2048*CQ*(positionRatio q L n)^2*(eta q L n)^2) (Icc 0 S) := by fun_prop
    change ContinuousOn (fun s=>numericalPrice q L te S (1/4) Λ Cy Cevt Cc CQ n μ Φ G (fun _=>0) Ptail s) (Icc 0 S)
    simpa only [numericalPrice,CurrentWeightedDifferenceIntegral.weight,
      intervalIntegral.integral_zero,neg_zero,Real.exp_zero,one_mul] using hCalc
  have hPriceI : IntegrableOn Qprice (Icc 0 S) := hPriceC.integrableOn_compact isCompact_Icc
  have hUnAE : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Icc 0 S)),‖deriv ξ s‖ ≤ Qprice s := by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>hUn s hs)
  have hPriceIntegral (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : ‖ξ s‖ ≤ ‖ξ 0‖+∫ z in 0..s,Qprice z := by
    have hSub : Icc (0:ℝ) s ⊆ Icc 0 S := Icc_subset_Icc le_rfl hs.2
    have hNormI : IntegrableOn (fun z=>‖deriv ξ z‖) (Icc 0 S) := hI.norm
    have hDerivI : IntervalIntegrable (fun z=>‖deriv ξ z‖) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hNormI.mono_set hSub)
    have hPI : IntervalIntegrable Qprice volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hPriceI.mono_set hSub)
    have hComp := intervalIntegral.integral_mono_ae_restrict hs.1 hDerivI hPI
      (hUnAE.filter_mono (ae_mono (Measure.restrict_mono hSub le_rfl)))
    exact (hFTC s hs).2.trans (add_le_add le_rfl hComp)
  have hRate : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo (0:ℝ) S)),lambda/2 ≤ aR s :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>(hAB s (Ioo_subset_Icc_self hs)).1)
  have hCaps := component_bounds hte hS hEnd hClosed hCoarse ha
  have hε := (epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have hRow := hGreen hy hEvt hc (zero_le_one.trans hCQ) hte hS (mul_nonneg (zero_le_one.trans hA) hε) hX
    μ Φ G hAC hI hD hPrice ha hRate v.impulse (v.chart (positionRatio q L n)) v.coarse
    (by
      intro s hs
      obtain ⟨_,_,_,_,hImp,hE,hF⟩ := hCaps s (Ioo_subset_Icc_self hs)
      exact ⟨by simpa [actualImpulse,actualDifference,ξ,μ,aR,v] using hImp,
        by simpa [Components.chart,v,μ,aR,Real.coe_toNNReal _ (positionRatio_pos q L n).le] using hF,
        hE,hXi s hs⟩)
    (fun _ _=>le_rfl)
  refine ⟨haC,ha,(fun s hs=>⟨(hAB s hs).1,(hAB s hs).2.1⟩),hAC,hI,hD,hFTC,?_,hPriceC,hPriceI,hPriceIntegral,?_⟩
  · intro s hs
    obtain ⟨hPhys,hEq⟩ := physical_scale hJets (hInner s hs)
    refine ⟨hPhys,hEq,?_,hUn s hs,hPrice s hs⟩
    have hE : deriv ξ s=τ • deriv (physicalImpulse q L n μ Φ) (f s) := hEq
    simpa only [hE,norm_smul,Real.norm_of_nonneg (show 0 ≤ τ from hτ.le)] using hUn s hs
  · exact (norm_le_iff hS ha hξC).2 hRow

end EulerLean.Patch.OriginalWeightedImpulseRows

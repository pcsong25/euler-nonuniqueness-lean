import EulerLean.Patch.OriginalUnweightedReceiverAbsorption
import EulerLean.Patch.ReceiverSharpImpulseUnitIntegral
import EulerLean.Patch.OriginalUnweightedFineFeedback
import EulerLean.Patch.OriginalCoarseUnweightedCaps
import EulerLean.Patch.ReceiverFineSharpImpulse

/-! Original entry and age prices for the actual unit-weight assembly.
The sharp point budget is imported as a dependency; its scheduled unit
supremum is supplied separately, without changing the physical origin. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalMaterialUnweightedComparison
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


/-- The constant depends on the fixed construction coefficients only. -/
private def coarseSourceConstant (Cv Ct Atail : ℝ) : ℝ := 1+Cv+4*Ct*Atail

/-- The actual inherited coarser value and full-age source are paid by
one fixed coefficient, before choosing a receiver index or a later prefix. -/
private theorem coarse_source_at_entry {q L κ Λ te S Cv Ct Atail : ℝ} {n : ℕ}
    (hL : 0 < L) (hte : 0 ≤ te) (hS : 0 ≤ S) (hv : 0 ≤ Cv) (ht : 0 ≤ Ct) (hAt : 0 ≤ Atail)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (hEntry : PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G te ≤ epsilon q L n)
    (hAge : te/tau q L n ≤ 1) :
    1 ≤ coarseSourceConstant Cv Ct Atail ∧
    coordinateMaximum q L κ Λ μ n Φ G te+
      (Cv*(eta q L n)^2+Ct*(Atail*epsilon q L n)*(1+te/tau q L n)^2)*(1+S)^3 ≤
      coarseSourceConstant Cv Ct Atail*(epsilon q L n+(eta q L n)^2)*(1+S)^3 := by
  have hC : 1 ≤ coarseSourceConstant Cv Ct Atail := by
    dsimp only [coarseSourceConstant]
    nlinarith only [hv,mul_nonneg ht hAt]
  have hε := (epsilon_pos hL q n).le
  have hAge0 := div_nonneg hte (tau_pos q L n).le
  have hSquare : (1+te/tau q L n)^2 ≤ 4 := by
    have h := pow_le_pow_left₀ (by linarith only [hAge0] : 0 ≤ 1+te/tau q L n)
      (by linarith only [hAge] : 1+te/tau q L n ≤ 2) 2
    norm_num at h ⊢
    exact h
  have hInitial := (entry_components q L κ Λ te n μ Φ G).2.2.2.2.2.trans hEntry
  have hTime : 1 ≤ (1+S)^3 := by
    simpa only [pow_zero] using pow_le_pow_right₀ (by linarith only [hS] : 1 ≤ 1+S) (show 0 ≤ 3 by decide)
  have hV := mul_le_mul_of_nonneg_left (show (eta q L n)^2 ≤ epsilon q L n+(eta q L n)^2 from le_add_of_nonneg_left hε) hv
  have hTail := mul_le_mul_of_nonneg_left hSquare (mul_nonneg ht (mul_nonneg hAt hε))
  have hEntrySource := mul_le_mul_of_nonneg_left hTime hε
  have hE : epsilon q L n ≤ epsilon q L n+(eta q L n)^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hTailSource := mul_le_mul_of_nonneg_left (show epsilon q L n ≤ epsilon q L n+(eta q L n)^2 from hE)
    (show 0 ≤ 4*Ct*Atail by positivity)
  have hSource : Cv*(eta q L n)^2+Ct*(Atail*epsilon q L n)*(1+te/tau q L n)^2 ≤
      (Cv+4*Ct*Atail)*(epsilon q L n+(eta q L n)^2) := by
    nlinarith only [hV,hTail,hTailSource]
  have hPay := mul_le_mul_of_nonneg_right hSource (by positivity : 0 ≤ (1+S)^3)
  have hVariance := mul_nonneg (sq_nonneg (eta q L n)) (show 0 ≤ (1+S)^3 by positivity)
  refine ⟨hC,?_⟩
  dsimp only [coarseSourceConstant]
  nlinarith only [hInitial,hEntrySource,hPay,hVariance]

/-- The outermost coarser set is empty; positive receivers keep the
literal preceding clock ratio. This coefficient is used only with291's
actual zero_coarse branch, not to discard a nonzero first-index price. -/
private def coarseDelta (q L B C : ℝ) (n : ℕ) (S : ℝ) : ℝ :=
  if n=0 then 0 else (1+S)*(B*(tau q L n/tau q L (n-1)+tau q L n*h L^beta q)+
    C*(positionRatio q L n)^3+8*(positionRatio q L n)^2)

/-- The actual fine/coarse coefficient formulas have one common
polynomial margin before every index/cutoff. The phase CT coupling is
not part of this small coefficient. -/
private theorem fine_coarse_margin {q Df B C Cs tol : ℝ} (hq : 3 ≤ q)
    (hDf : 0 < Df) (hB : 0 ≤ B) (hC : 0 ≤ C) (hCs : 0 ≤ Cs) (htol : 0 < tol) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ∀ S : ℝ, 0 ≤ S → S ≤ Cs*(1+ell q L n) →
      0 ≤ OriginalUnweightedFineFeedback.deltaFine Df q L n S+coarseDelta q L B C n S ∧
      (1+S)^m*(OriginalUnweightedFineFeedback.deltaFine Df q L n S+coarseDelta q L B C n S) ≤ tol := by
  let K := Df*(1+Cs)^(m+2)
  have hK : 0 < K := by dsimp only [K];positivity
  filter_upwards [ReceiverComparisonMargins.comparison hq (div_pos (half_pos htol) hK) (m+2),
    OriginalCoarseUnweightedCaps.coefficient_margin hq hB hC hCs (half_pos htol) (m+1),
    eventually_ge_atTop (Real.log 8)] with L hFine hCoarse hL
  intro n S hS hClock
  let T := 1+S
  let W := ReferenceBox.width q L n+(positionRatio q L n)^2
  have hT : 0 ≤ T := by dsimp only [T];linarith only [hS]
  have hEll := ell_nonneg hq hL n
  have hA : 0 ≤ tau q L n*h L^beta q :=
    mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)
  have hW : 0 ≤ W := by dsimp only [W,ReferenceBox.width];positivity
  have hVar : 0 ≤ (eta q L n)^2/epsilon q L n :=
    div_nonneg (sq_nonneg _) (epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have hPay : (1+ell q L n)^(m+2)*W ≤ (tol/2)/K := by
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hVar)
      (pow_nonneg (by linarith only [hEll]) (m+2))).trans (hFine n)
  have hPow : T^(m+2) ≤ (1+Cs)^(m+2)*(1+ell q L n)^(m+2) := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ hT (by dsimp only [T];nlinarith only [hClock,hCs,hEll]) (m+2)
  have hF0 : 0 ≤ OriginalUnweightedFineFeedback.deltaFine Df q L n S := by
    unfold OriginalUnweightedFineFeedback.deltaFine
    exact mul_nonneg (mul_nonneg hDf.le (sq_nonneg _)) hW
  have hFineBound : T^m*OriginalUnweightedFineFeedback.deltaFine Df q L n S ≤ tol/2 := by
    have h₁ := mul_le_mul_of_nonneg_right hPow (mul_nonneg hDf.le hW)
    have h₂ := (le_div_iff₀ hK).mp hPay
    change (1+ell q L n)^(m+2)*W*K ≤ tol/2 at h₂
    dsimp only [K] at h₂
    unfold OriginalUnweightedFineFeedback.deltaFine
    change T^m*(Df*T^2*W) ≤ tol/2
    rw [show T^m*(Df*T^2*W)=Df*T^(m+2)*W by rw [pow_add];ring]
    nlinarith only [h₁,h₂]
  have hC0 : 0 ≤ coarseDelta q L B C n S := by
    have hr := div_nonneg (tau_pos q L n).le (tau_pos q L (n-1)).le
    have hp := (positionRatio_pos q L n).le
    unfold coarseDelta
    split_ifs
    · exact le_rfl
    · positivity
  have hCoarseBound : T^m*coarseDelta q L B C n S ≤ tol/2 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp only [coarseDelta,hn,ite_true,mul_zero]
      exact (half_pos htol).le
    · have h := hCoarse n hn S hS hClock
      simp only [coarseDelta,ne_of_gt hn,ite_false]
      change T^m*(T*_) ≤ tol/2
      simpa only [T,pow_succ,mul_assoc] using h
  exact ⟨add_nonneg hF0 hC0,by rw [mul_add];linarith only [hFineBound,hCoarseBound]⟩

/-- The sharp unit impulse row derived on the original SAME histories;
Pmax is proved internally from their actual outgoing donors. -/
private theorem sharp_on_original_histories {q B δ rn CQ K Cgeo Cf Ccentral Cqs Cqp τStar : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32) (hCQ : 1 ≤ CQ)
    (hK : 16 ≤ K) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf) (hqs : 0 ≤ Cqs) (hqp : 0 ≤ Cqp)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) (hStar : 0 < τStar) :
    ∃ A ≥ (1:ℝ), ∃ M > 0, ∀ Csched ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {ε η₀ T te S Λ Cy Csh Cph Ccompare Cb Dphase Djet Cc Cproj cGap σObs Rgraph Mgraph Cgraph J Cp Cchart Cpatch : ℝ} {N n : ℕ} {hq₀ : 1 < q},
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
    (∀ s ∈ Ioo (0:ℝ) S, ‖(positionRatio q L n)⁻¹ • ((P 1 s).2.2-(P 0 s).2.2)‖ ≤ 1) →
    ActivatedCoverage q L δ Cgeo K te (f S) N n (Ω 1) (μ 1) →
    (∀ s ∈ Ioo (0:ℝ) S, PresectionReceiverTail.OutgoingAt q L δ Cgeo K (f s) N n (Ω 1) (μ 1)) →
    GraphComparisonData cGap q L T (1/4) Λ σObs Rgraph Mgraph Cgraph τStar J Cp Cchart Cpatch Cproj Cy Cph Ccompare
      (by norm_num) (fun _=>N) strength Ω μ n G →
    FineConfigurationData Cc q L T n μ Φ → SelectedSharpFinePatchData q L rn T n N Ω μ →
    0 ≤ Cc → 0 ≤ Cy →
    ContinuousOn (coordinateMaximum q L (1/4) Λ μ n Φ G) (Icc 0 T) →
    let ξ := actualImpulse q L te n μ Φ
    let Pmax := (A*epsilon q L n)*(1+H)^2
    let Qprice := ReceiverSharpImpulseUnitIntegral.numericalPrice q L te S (1/4) Λ Cy Cevt Cc CQ n μ Φ G Pmax
    let v := components q L (1/4) Λ te S n μ Φ G (fun _=>0)
    ContinuousOn aR (Icc 0 S) ∧ IntegrableOn aR (Icc 0 S) ∧
    (∀ s ∈ Icc (0:ℝ) S,lambda/2 ≤ aR s ∧ aR s ≤ M) ∧
    IntegralData q L te S n N Ω μ Φ ∧
    (AbsolutelyContinuousOnInterval ξ 0 S ∧ IntegrableOn (deriv ξ) (Icc 0 S) ∧
      (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt ξ (deriv ξ s) s) ∧
      (∀ s ∈ Icc (0:ℝ) S, ξ s=ξ 0+∫ z in 0..s,deriv ξ z ∧
        ‖ξ s‖ ≤ ‖ξ 0‖+∫ z in 0..s,‖deriv ξ z‖) ∧
      ContinuousOn Qprice (Icc 0 S) ∧ IntegrableOn Qprice (Icc 0 S) ∧
      ∀ s ∈ Ioo (0:ℝ) S,‖deriv ξ s‖ ≤ Qprice s) ∧
    (v.impulse:ℝ) ≤ ‖ξ 0‖+S*ReceiverSharpImpulseUnitIntegral.capPrice q L te S Cy Cevt Cc CQ Pmax n v := by
  obtain ⟨A,hA,M,hM,hInput⟩ := OriginalWeightedFineInputs.on_stopped_charts (Cgeo:=Cgeo) (B:=B)
    hq hδ hδmax hrn hrnmax hCQ hK hf hJac hqs hqp hStatic hStar
  obtain ⟨Cscaled,_,hScaled⟩ := OriginalScaledQueryAgreement.from_original
  let Cevt := eventConstant (2*CQ)
  refine ⟨A,hA,M,hM,?_⟩
  intro Csched hSched
  filter_upwards [hInput 0 le_rfl Csched hSched,
    SourceComparisonShortClock.eventually_finite_schedule hq hSched hStar,
    eventually_ge_atTop (Real.log Cevt/(beta q+2))] with L hFamily hCl hExtra
  intro ε η₀ T te S Λ Cy Csh Cph Ccompare Cb Dphase Djet Cc Cproj cGap σObs Rgraph Mgraph Cgraph J Cp Cchart Cpatch
    N n hq₀ degrees hNum hn hT₀ hT hte hS hEnd hSchedT p u eQ eT hQ hTag hMatch hStable ψ Φ G
  dsimp only
  intro hPh hRows hJets hClosed hLower hActual hMacro hBox hCore hVar hXi hCover hAdj
    hGraph hFine hSharp hc hy hCoarse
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
  obtain ⟨haC,ha,hAB,hMaterial,hForce⟩ := hFamily degrees hNum hn hT₀ hT hte hS hEnd hSchedT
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
  let Pmax := (A*epsilon q L n)*(1+te/τ+S)^2
  have hε := (epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have hAε : 0 ≤ A*epsilon q L n := mul_nonneg (zero_le_one.trans hA) hε
  have hPM : 0 ≤ Pmax := mul_nonneg hAε (sq_nonneg _)
  have hTailMax (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) :
      tailWeight q L (f s) N n (μ 0)+tailWeight q L (f s) N n (μ 1) ≤ Pmax := by
    have hPow := pow_le_pow_left₀
      (by linarith only [div_nonneg hte hτ.le,hs.1] : 0 ≤ 1+te/τ+s)
      (by linarith only [hs.2] : 1+te/τ+s ≤ 1+te/τ+S) 2
    exact (hTail s hs).trans (mul_le_mul_of_nonneg_left hPow hAε)
  have hEvt : 1 ≤ Cevt := le_max_left _ _
  obtain ⟨hData,hSup⟩ := ReceiverSharpImpulseUnitIntegral.supremum_rows
    hq hL hT hy hEvt hc (zero_le_one.trans hCQ) hPM Ω μ Φ G
    hClosed hJets hMean hCentered hActual hFine hRows hOffset hSharp hte hS hEnd hCoarse hClock
    (fun s hs=>⟨_,hUpper s hs⟩) hBothVar hTailMax
  refine ⟨haC,ha,(fun s hs=>⟨(hAB s hs).1,(hAB s hs).2.1⟩),hMaterial,?_,?_⟩
  · simpa only [μ,τ,Cevt,Pmax,add_assoc] using hData
  · simpa only [μ,τ,Cevt,Pmax,add_assoc] using hSup

/-- Fold the genuine sharp unit row without weakening its B_n coupling.
Only the impulse's self coefficient keeps the larger A_n. -/
private theorem sharp_payment {Cy Cc Cv Atail : ℝ}
    (hy : 0 ≤ Cy) (hc : 0 ≤ Cc) (hv : 0 ≤ Cv) (ha : 0 ≤ Atail) :
    ∃ Ci ≥ (1:ℝ), ∀ (v : Components) {ε η age S p A Cevt Pmax x₀ hStar : ℝ},
    0 ≤ ε → 0 ≤ age → age ≤ 1 → 0 ≤ S → 0 ≤ p → p ≤ 1 → 0 ≤ A → 0 ≤ Cevt →
    0 ≤ Pmax → Pmax ≤ 4*Atail*ε*(1+S)^2 → x₀ ≤ ε → 0 ≤ hStar → (v.expanding:ℝ) ≤ hStar →
    Cevt*p^2*(1+S) ≤ 1 →
    (v.impulse:ℝ) ≤ x₀+S*((32*A+Pmax)*v.impulse+
      (1044480+552960*Cy)*(Cevt*p^2)*v.coarse+2048*Cc*(Cevt*p^2)*(v.chart p:ℝ)+
      Pmax*(Cevt*p^2*(age+S)+64)+2048*Cv*p^2*η^2) →
    (v.impulse:ℝ) ≤ Ci*(ε+η^2)*(1+S)^5+
      Ci*(Cevt*p^2)*(1+S)*(hStar+(OriginalUnweightedFineFeedback.auxiliary v:ℝ)+v.angle)+
      ((1+S)*(32*A+4*Atail*ε*(1+S)^2+2048*Cc*(Cevt*p^2)))*v.impulse := by
  let K₀ := 1044480+552960*Cy
  let Ks := 260*Atail+2048*Cv
  let Kf := K₀+2048*Cc
  let Ci := 1+Ks+Kf
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀];positivity
  have hKs : 0 ≤ Ks := by dsimp only [Ks];positivity
  have hKf : 0 ≤ Kf := add_nonneg hK₀ (by positivity)
  have hCi : 1 ≤ Ci := by dsimp only [Ci];linarith only [hKs,hKf]
  refine ⟨Ci,hCi,?_⟩
  intro v ε η age S p A Cevt Pmax x₀ hStar hε hAge0 hAge hS hp hp1 hA hEvt hPM hPmax hEntry hh hU hBT hRaw
  let T := 1+S
  let e := ε+η^2
  let B := Cevt*p^2
  let Q := hStar+(OriginalUnweightedFineFeedback.auxiliary v:ℝ)+v.angle
  let Kx := 32*A+4*Atail*ε*T^2+2048*Cc*B
  have hT : 1 ≤ T := by dsimp only [T];linarith only [hS]
  have hT0 := zero_le_one.trans hT
  have he : 0 ≤ e := add_nonneg hε (sq_nonneg _)
  have hB : 0 ≤ B := mul_nonneg hEvt (sq_nonneg _)
  have hQ : 0 ≤ Q := by dsimp only [Q];positivity
  have hKx : 0 ≤ Kx := by dsimp only [Kx];positivity
  have hX := v.impulse.coe_nonneg
  have hεe : ε ≤ e := le_add_of_nonneg_right (sq_nonneg _)
  have hηe : η^2 ≤ e := le_add_of_nonneg_left hε
  have hT4 : 1 ≤ T^4 := by simpa only [pow_zero] using pow_le_pow_right₀ hT (show 0 ≤ 4 by decide)
  have hT5 : 1 ≤ T^5 := by simpa only [pow_zero] using pow_le_pow_right₀ hT (show 0 ≤ 5 by decide)
  have hT24 : T^2 ≤ T^4 := pow_le_pow_right₀ hT (by norm_num)
  have hp2 : p^2 ≤ 1 := pow_le_one₀ hp hp1 (n:=2)
  have hChart : (v.chart p:ℝ) ≤ Q+p*v.impulse := by
    simp only [Components.chart,NNReal.coe_add,NNReal.coe_mul,Real.coe_toNNReal _ hp]
    dsimp only [Q,OriginalUnweightedFineFeedback.auxiliary]
    simp only [NNReal.coe_add]
    linarith only [hU,v.coarse.coe_nonneg]
  have hCoarse : (v.coarse:ℝ) ≤ Q := by
    dsimp only [Q,OriginalUnweightedFineFeedback.auxiliary]
    simp only [NNReal.coe_add]
    linarith only [hh,v.action.coe_nonneg,v.stable.coe_nonneg,v.angle.coe_nonneg]
  have hPself := mul_le_mul_of_nonneg_right hPmax hX
  have hF := mul_le_mul_of_nonneg_left hChart (show 0 ≤ 2048*Cc*B by positivity)
  have hFp := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hX hp1)
    (show 0 ≤ 2048*Cc*B by positivity)
  have hEc := mul_le_mul_of_nonneg_left hCoarse (mul_nonneg hK₀ hB)
  have hBH : B*(age+S) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (show age+S ≤ T by dsimp only [T];linarith only [hAge]) hB).trans hBT
  have hPweight := mul_le_mul_of_nonneg_left (show B*(age+S)+64 ≤ 65 by linarith only [hBH]) hPM
  have hP65 := mul_le_mul_of_nonneg_left hPmax (by norm_num : (0:ℝ) ≤ 65)
  have hε4 : ε*T^2 ≤ e*T^4 :=
    (mul_le_mul_of_nonneg_right hεe (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hT24 he)
  have hP4 := mul_le_mul_of_nonneg_left hε4 (show 0 ≤ 260*Atail by positivity)
  have hPsource : Pmax*(B*(age+S)+64) ≤ 260*Atail*e*T^4 := by
    nlinarith only [hPweight,hP65,hP4]
  have hη4 : p^2*η^2 ≤ e*T^4 :=
    ((mul_le_of_le_one_left (sq_nonneg η) hp2).trans hηe).trans (le_mul_of_one_le_right he hT4)
  have hVsource := mul_le_mul_of_nonneg_left hη4 (show 0 ≤ 2048*Cv by positivity)
  have hMajor : (32*A+Pmax)*(v.impulse:ℝ)+K₀*B*v.coarse+2048*Cc*B*(v.chart p:ℝ)+
      Pmax*(B*(age+S)+64)+2048*Cv*p^2*η^2 ≤ Kx*v.impulse+Kf*B*Q+Ks*e*T^4 := by
    dsimp only [Kx,Kf,Ks]
    nlinarith only [hPself,hF,hFp,hEc,hPsource,hVsource]
  have hMajorS := mul_le_mul_of_nonneg_left hMajor hS
  have hClock := mul_le_mul_of_nonneg_right (show S ≤ T by dsimp only [T];linarith only [])
    (show 0 ≤ Kx*(v.impulse:ℝ)+Kf*B*Q+Ks*e*T^4 by positivity)
  have hEntry5 : x₀ ≤ e*T^5 := hEntry.trans (hεe.trans (le_mul_of_one_le_right he hT5))
  have hCsource : 1+Ks ≤ Ci := by dsimp only [Ci];linarith only [hKf]
  have hCfine : Kf ≤ Ci := by dsimp only [Ci];linarith only [hKs]
  have hPaidSource := mul_le_mul_of_nonneg_right hCsource (mul_nonneg he (pow_nonneg hT0 5))
  have hPaidFine := mul_le_mul_of_nonneg_right hCfine (mul_nonneg (mul_nonneg hB hT0) hQ)
  change (v.impulse:ℝ) ≤ x₀+S*((32*A+Pmax)*v.impulse+K₀*B*v.coarse+
    2048*Cc*B*(v.chart p:ℝ)+Pmax*(B*(age+S)+64)+2048*Cv*p^2*η^2) at hRaw
  change (v.impulse:ℝ) ≤ Ci*e*T^5+Ci*B*T*Q+(T*Kx)*v.impulse
  nlinarith only [hRaw,hMajorS,hClock,hEntry5,hPaidSource,hPaidFine]

private def impulseDelta (q L Atail Cc Cevt : ℝ) (n : ℕ) (S : ℝ) : ℝ :=
  (1+S)*(32*(tau q L n*h L^beta q)+4*Atail*epsilon q L n*(1+S)^2+
    2048*Cc*Cevt*(positionRatio q L n)^2)

/-- Pay the larger self price by actual scale margins, retaining its
full cubic horizon loss; no A_n to B_n comparison is used. -/
private theorem impulse_delta_margin {q Atail Cc Cevt Cs tol : ℝ} (hq : 3 ≤ q)
    (ha : 0 ≤ Atail) (hc : 0 ≤ Cc) (hev : 0 ≤ Cevt) (hCs : 0 ≤ Cs) (htol : 0 < tol) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ∀ S : ℝ, 0 ≤ S → S ≤ Cs*(1+ell q L n) →
      0 ≤ impulseDelta q L Atail Cc Cevt n S ∧ (1+S)^m*impulseDelta q L Atail Cc Cevt n S ≤ tol := by
  let K := 32+4*Atail+2048*Cc*Cevt
  have hK : 0 < K := by dsimp only [K];positivity
  let F := K*(1+Cs)^(m+3)
  have hF : 0 < F := by dsimp only [F];positivity
  filter_upwards [ReceiverSharpImpulseUnitIntegral.eventually_unit_cost hq (div_pos htol hF) (m+3),
    eventually_ge_atTop (Real.log 8)] with L hPay hL
  intro n S hS hClock
  let T := 1+S
  let A := tau q L n*h L^beta q
  let V := A+(positionRatio q L n)^2+(eta q L n)^2+epsilon q L n
  have hT : 1 ≤ T := by dsimp only [T];linarith only [hS]
  have hT0 := zero_le_one.trans hT
  have hT2 : 1 ≤ T^2 := by nlinarith only [hT]
  have hA : 0 ≤ A := mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)
  have hε := (epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have hV : 0 ≤ V := by dsimp only [V];positivity
  have hAT : A ≤ T^2*V := (show A ≤ V by
    dsimp only [V];linarith only [sq_nonneg (positionRatio q L n),sq_nonneg (eta q L n),hε]).trans
    (by simpa only [mul_comm] using le_mul_of_one_le_left hV hT2)
  have hpT : (positionRatio q L n)^2 ≤ T^2*V :=
    (show (positionRatio q L n)^2 ≤ V by dsimp only [V];linarith only [hA,hε,sq_nonneg (eta q L n)]).trans
      (by simpa only [mul_comm] using le_mul_of_one_le_left hV hT2)
  have hεT : epsilon q L n*T^2 ≤ T^2*V := by
    have h := mul_le_mul_of_nonneg_right (show epsilon q L n ≤ V by dsimp only [V];linarith only [hA,sq_nonneg (positionRatio q L n),sq_nonneg (eta q L n)]) (sq_nonneg T)
    simpa only [mul_comm] using h
  have hBracket : 32*A+4*Atail*epsilon q L n*T^2+2048*Cc*Cevt*(positionRatio q L n)^2 ≤ K*T^2*V := by
    have h₁ := mul_le_mul_of_nonneg_left hAT (by norm_num : (0:ℝ) ≤ 32)
    have h₂ := mul_le_mul_of_nonneg_left hεT (show 0 ≤ 4*Atail by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hpT (show 0 ≤ 2048*Cc*Cevt by positivity)
    dsimp only [K];nlinarith only [h₁,h₂,h₃]
  have hDelta : T^m*impulseDelta q L Atail Cc Cevt n S ≤ K*T^(m+3)*V := by
    unfold impulseDelta
    change T^m*(T*_) ≤ _
    calc
      _ = (T^m*T)*(32*A+4*Atail*epsilon q L n*T^2+2048*Cc*Cevt*(positionRatio q L n)^2) := by ring
      _ ≤ (T^m*T)*(K*T^2*V) := mul_le_mul_of_nonneg_left hBracket (mul_nonneg (pow_nonneg hT0 m) hT0)
      _ = K*T^(m+3)*V := by rw [pow_add];ring
  have hEll := ell_nonneg hq hL n
  have hPow : T^(m+3) ≤ (1+Cs)^(m+3)*(1+ell q L n)^(m+3) := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ hT0 (by dsimp only [T];nlinarith only [hClock,hCs,hEll]) (m+3)
  have hMajor := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow hV) hK.le
  have hPaid := (le_div_iff₀ hF).mp (hPay n)
  have hFinal : K*T^(m+3)*V ≤ tol := by
    dsimp only [F] at hPaid
    change (1+ell q L n)^(m+3)*V*(K*(1+Cs)^(m+3)) ≤ tol at hPaid
    nlinarith only [hMajor,hPaid]
  refine ⟨?_,hDelta.trans hFinal⟩
  unfold impulseDelta
  change 0 ≤ T*(32*A+4*Atail*epsilon q L n*T^2+2048*Cc*Cevt*(positionRatio q L n)^2)
  positivity

/-- All quantities in the conclusion are genuine unit-weight material
suprema. This predicate is an OUTPUT, never an ordinary Euler premise. -/
def UnitComparisonData (q L Λ te S C δ uCap tol Cevt : ℝ) (n : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ) : Prop :=
  let v := components q L (1/4) Λ te S n μ Φ G (fun _=>0)
  let Y : NNReal := OriginalUnweightedFineFeedback.sourceY q L (1/4) Λ te S n μ Φ G
  let T := 1+S
  let e := epsilon q L n+(eta q L n)^2
  let B := Cevt*(positionRatio q L n)^2
  (∃ s ∈ Icc (0:ℝ) S,(Y:ℝ)=|(actualDifference q L te n μ Φ s).1.2.2|+
    |(actualDifference q L te n μ Φ s).1.1|+coordinateMaximum q L (1/4) Λ μ n Φ G (time te (tau q L n) s)) ∧
  (Y:ℝ) ≤ OriginalUnweightedFineFeedback.auxiliary v ∧
  (OriginalUnweightedFineFeedback.auxiliary v:ℝ) ≤ 3*Y ∧
  0 ≤ δ ∧ δ ≤ tol ∧ δ*(2+C*T) ≤ 1/4 ∧ 16*C^2*B*T^2 ≤ 1 ∧
  (Y:ℝ) ≤ C*e*T^5+δ*(uCap+Y+v.angle+v.impulse) ∧
  (v.angle:ℝ) ≤ C*T*(uCap+Y)+C*e*T^5+δ*(Y+v.angle+v.impulse) ∧
  (v.impulse:ℝ) ≤ C*e*T^5+C*B*T*(uCap+Y+v.angle)+δ*v.impulse ∧
  (v.impulse:ℝ) ≤ 16*C^2*(e*T^5+B*T^4*uCap) ∧ (v.impulse:ℝ) ≤ tol

/-- The actual three unit-weight rows on the SAME original histories.
All nonhomogeneous prices and inherited values are derived internally. -/
theorem on_original_stopped_charts
    {q B δ rn ap K Cgeo CQ Cf Ccentral Cshape Cqs CphaseLower Cqp Cy Cg CpMean
      Csh Cph Caction Cpatch Cs Cp Cc Clinear Cfine τStar : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32) (hap : 0 < ap)
    (hK : 16 ≤ K) (hCQ : 1 ≤ CQ) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf)
    (hShape : 0 ≤ Cshape) (hqs : 0 ≤ Cqs) (hPhaseL : 0 ≤ CphaseLower) (hqp : 0 ≤ Cqp) (hy : 0 ≤ Cy)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) (hCg : 0 ≤ Cg)
    (hMean : 0 ≤ CpMean) (hSh : 0 ≤ Csh) (hPh : 0 ≤ Cph) (hAct : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch)
    (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc) (hCentral : 0 ≤ Ccentral) (hLinear : 0 ≤ Clinear)
    (hFineC : 0 ≤ Cfine) (hStar : 0 < τStar) :
    ∃ Aimp ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∃ rateBound > 0,
    ∀ uCap ≥ (0:ℝ), ∀ Csched ≥ (0:ℝ), ∀ tol > (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {ε η₀ T te S Λ Cproj Ccompare J Cchart Dphase Djet Cb : ℝ} {N n : ℕ} {hq₀ : 1 < q},
    ∀ (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    n < N → 0 < T → T ≤ 1 → 0 ≤ te → 0 ≤ S → time te (tau q L n) S ≤ T →
    T ≤ Csched*(∑ j ∈ Finset.Icc n N,tau q L j*(1+ell q L j)) →
    te ≤ Csched*(∑ j ∈ Finset.Icc (n+1) N,tau q L j*(1+ell q L j)) →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState)
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT →
    QuietStableData q L (2*CQ) Cb N (QuietHierarchyInitialCarrier.tag eQ p) →
    QuietOffsetGrowthData q L (eventConstant (2*CQ)) N (QuietHierarchyInitialCarrier.tag eQ p) →
    ∀ (ψ : ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun z=>canonicalVelocity (Ω 1 z))
    let Z := TransportedCanonicalReference.reference 1 (Ω 1)
    let f := time te (tau q L n)
    let M := 7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))
    (∀ (j : Fin (n+1)) (h : Fin 2),PhaseWitnessData q L δ 0 (T/tau q L j) Dphase Djet j N (Ω h) (μ h) (Φ j h)) →
    (∀ j : Fin (n+1),ActualReceiverCenteredPaths.ChartRows q L T j μ (Φ j)) →
    GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8) M Cg τStar J CpMean Cchart Cpatch Cproj Cy CphaseLower Ccompare
      (by norm_num) (fun _=>N) strength Ω μ n G →
    ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G →
    ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G →
    GraphSlopeData q L T (1/4) Λ (1/2) τStar Cg Cy (fun _=>N) μ n Φ G →
    ActualParameterJetsData q L T n N Ω μ Φ → ClosedParameterData q L T n μ Φ →
    PaidFullGradientCoordinateData q L T (1/4) Λ τStar Cy Cfine (fun _=>N) μ n Φ G →
    CurrentGradientPaidSlopeData Cs Cp Cc Ccentral Cqs Cqp Clinear Cfine Csh Cph Caction Cpatch Cy M Cg q L T (1/4) Λ τStar n N Ω μ Φ G →
    FineConfigurationData Cc q L T n μ Φ → SelectedSharpFinePatchData q L rn T n N Ω μ →
    ContinuousOn (coordinateMaximum q L (1/4) Λ μ n Φ G) (Icc 0 T) →
    (∀ z ∈ Icc (0:ℝ) T,∀ j ≤ N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ v=>Z v+(R L j:Plane)) z ≤ δ*R L j) →
    (∀ z ∈ Icc (0:ℝ) T,∀ j ≤ n,HierarchySourceCurrentWeightedDefectC1.axes q L j (μ 1) z ∈ SourceQuietChartClosure.sourceBox) →
    (∀ s ∈ Ioo (0:ℝ) S,SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (centers (μ 1 n)) (f s) ≤ d q L n*rn) →
    (∀ s ∈ Ioo (0:ℝ) S,(∑ i : Fin 4,variance (μ 1 n i (f s))) ≤ 8*CQ*(a q L n)^2) →
    (∀ s ∈ Ioo (0:ℝ) S,‖(positionRatio q L n)⁻¹ • (actualDifference q L te n μ Φ s).2.2‖ ≤ 1) →
    ActivatedCoverage q L δ Cgeo K te (f S) N n (Ω 1) (μ 1) →
    (∀ s ∈ Ioo (0:ℝ) S,PresectionReceiverTail.OutgoingAt q L δ Cgeo K (f s) N n (Ω 1) (μ 1)) →
    (∀ s ∈ Icc (0:ℝ) S,|(actualDifference q L te n μ Φ s).1.2.1| ≤ uCap) →
    PresectionEntryDiscrepancy.size q L (1/4) Λ n μ Φ G te ≤ epsilon q L n →
    let aR := OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
    let ξ := actualImpulse q L te n μ Φ
    let Pmax := (Aimp*epsilon q L n)*(1+(te/tau q L n+S))^2
    let Qprice := ReceiverSharpImpulseUnitIntegral.numericalPrice q L te S (1/4) Λ Cy (eventConstant (2*CQ)) Cc CQ n μ Φ G Pmax
    ContinuousOn aR (Icc 0 S) ∧ IntegrableOn aR (Icc 0 S) ∧
    (∀ s ∈ Icc (0:ℝ) S,lambda/2 ≤ aR s ∧ aR s ≤ rateBound) ∧
    IntegralData q L te S n N Ω μ Φ ∧
    (AbsolutelyContinuousOnInterval ξ 0 S ∧ IntegrableOn (deriv ξ) (Icc 0 S) ∧
      (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt ξ (deriv ξ s) s) ∧
      (∀ s ∈ Icc (0:ℝ) S,ξ s=ξ 0+∫ z in 0..s,deriv ξ z ∧ ‖ξ s‖ ≤ ‖ξ 0‖+∫ z in 0..s,‖deriv ξ z‖) ∧
      ContinuousOn Qprice (Icc 0 S) ∧ IntegrableOn Qprice (Icc 0 S) ∧ ∀ s ∈ Ioo (0:ℝ) S,‖deriv ξ s‖ ≤ Qprice s) ∧
    ∃ δ₀ : ℝ,UnitComparisonData q L Λ te S C δ₀ uCap tol (eventConstant (2*CQ)) n μ Φ G := by
  let M := 7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))
  have hM : 0 ≤ M := by dsimp only [M];positivity
  let evt := eventConstant (2*CQ)
  have hev : 0 ≤ evt := zero_le_one.trans (le_max_left _ _)
  obtain ⟨CfRow,hCf,Df,hDf,hFine⟩ := OriginalUnweightedFineFeedback.on_original_stopped_charts (B:=B) (Cgeo:=Cgeo)
    hq hδ hδmax hrn hrnmax hCQ hK hf hJac hqs hqp hStatic hStar hy hShape hPhaseL
  obtain ⟨Aco,hAco,hCoarse⟩ := OriginalCoarseUnweightedCaps.on_original_histories (Cgeo:=Cgeo)
    hq hδ hδmax hrn hrnmax hap hCQ hK hM hCg hy hMean hSh hPh hAct hPatch hCs hCp hCc hCentral hqs hqp hLinear hFineC hStar
  obtain ⟨Ai,hAi,Mr,hMr,hImpulse⟩ := sharp_on_original_histories (B:=B) (Cgeo:=Cgeo)
    hq hδ hδmax hrn hrnmax hCQ hK hf hJac hqs hqp hStatic hStar
  let gap := HierarchyCentroidAverage.hessianConstant (ap/2)/4+12/(ap/2)^3
  let bf := ActualCoarsePreliminaryMaximum.feedback M Cg Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral Cqs Cqp Clinear Cg (1/2)
  let cf := ActualCoarseUnweightedPrefix.configurationCoefficient Cg Cfine Cc evt Cs Cp Caction Cpatch Cg
  let cv := ActualCoarseUnweightedPrefix.varianceCoefficient Cg gap Cs Cp Caction Cpatch Cg*CQ
  let ct := ActualCoarseUnweightedPrefix.tailCoefficient Cg Cs Cp Caction Cpatch Cg
  have hbf : 0 ≤ bf := by
    dsimp only [bf,ActualCoarsePreliminaryMaximum.feedback,ActualCoarseAlignedCenterPreliminaryPayment.feedback,
      ActualCoarseCombinedPayment.rowFeedback,ActualCoarsePatchFeedback.feedbackCoefficient,ActualCoarseGraphPayment.feedback]
    have hAbs : 0 ≤ ActualCoarsePatchFeedback.absoluteConstant := by
      unfold ActualCoarsePatchFeedback.absoluteConstant HierarchyCentroidAverage.hessianConstant;positivity
    positivity
  have hcf : 0 ≤ cf := by dsimp only [cf,ActualCoarseUnweightedPrefix.configurationCoefficient];positivity
  have hcv : 0 ≤ cv := by dsimp only [cv,gap,ActualCoarseUnweightedPrefix.varianceCoefficient,HierarchyCentroidAverage.hessianConstant];positivity
  have hct : 0 ≤ ct := by dsimp only [ct,ActualCoarseUnweightedPrefix.tailCoefficient];positivity
  let Cco := coarseSourceConstant cv ct Aco
  have hCco : 1 ≤ Cco := by dsimp only [Cco,coarseSourceConstant];nlinarith only [hcv,mul_nonneg hct (zero_le_one.trans hAco)]
  obtain ⟨Ci,hCi,hSharpPay⟩ := sharp_payment hy hCc (zero_le_one.trans hCQ) (zero_le_one.trans hAi)
  let Cmain := 1+CfRow+Cco+Ci
  have hCmain : 1 ≤ Cmain := by dsimp only [Cmain];linarith only [hCf,hCco,hCi]
  have hCfMain : CfRow ≤ Cmain := by dsimp only [Cmain];linarith only [hCco,hCi]
  have hCoMain : Cco ≤ Cmain := by dsimp only [Cmain];linarith only [hCf,hCi]
  have hCiMain : Ci ≤ Cmain := by dsimp only [Cmain];linarith only [hCf,hCco]
  have hCout : 1 ≤ 4*Cmain := by linarith only [hCmain]
  refine ⟨Ai,hAi,4*Cmain,hCout,Mr,hMr,?_⟩
  intro uCap hu Csched hSched tol htol
  let d := min (1/(48*(4*Cmain+1))) (tol/3)
  have hd : 0 < d := lt_min (by positivity) (div_pos htol (by norm_num))
  filter_upwards [hFine uCap hu Csched hSched 0 1 zero_lt_one,hCoarse Csched hSched,hImpulse Csched hSched,
    scheduled_age hq hSched,
    fine_coarse_margin hq hDf hbf hcf (by positivity : 0 ≤ Csched+1) (half_pos hd) 1,
    impulse_delta_margin hq (zero_le_one.trans hAi) hCc hev (by positivity : 0 ≤ Csched+1) (half_pos hd) 1,
    OriginalUnweightedReceiverAbsorption.uniform_source hq (by positivity : 0 ≤ Csched+1) hev hCmain hu htol]
    with L hFineL hCoL hImpL hClock hFC hDX hSource
  intro ε η₀ T te S Λ Cproj Ccompare J Cchart Dphase Djet Cb N n hq₀ degrees hNum hn hT₀ hT hte hS hEnd hSchT hSchE
    p u eQ eT hQ hTag hMatch hStable hOffset ψ Φ G
  dsimp only
  intro hPhi hRows hGraph hActual hLower hGSl hJets hClosed hPaid hSlope hConfig hSharp hCoarseC
    hMacro hBox hCore hVar hXi hCover hAdj hU hEntry
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let v := components q L (1/4) Λ te S n μ Φ G (fun _=>0)
  let Y : NNReal := OriginalUnweightedFineFeedback.sourceY q L (1/4) Λ te S n μ Φ G
  let e := epsilon q L n+(eta q L n)^2
  let Tc := 1+S
  let Bn := evt*(positionRatio q L n)^2
  let df := OriginalUnweightedFineFeedback.deltaFine Df q L n S
  let dc := coarseDelta q L bf cf n S
  let dx := impulseDelta q L Ai Cc evt n S
  let δ₀ := 3*(df+dc+dx)
  have hTc : 1 ≤ Tc := by dsimp only [Tc];linarith only [hS]
  have hTc0 := zero_le_one.trans hTc
  have heps := (epsilon_pos (L_pos_of_log_eight_le hNum.1) q n).le
  have he : 0 ≤ e := add_nonneg heps (sq_nonneg _)
  have hBn : 0 ≤ Bn := mul_nonneg hev (sq_nonneg _)
  obtain ⟨hAge,hHorizon⟩ := hClock n N hn.le te S T hte hS hEnd hSchT hSchE
  have hAge0 := div_nonneg hte (tau_pos q L n).le
  have hSClock : S ≤ (Csched+1)*(1+ell q L n) := by linarith only [hAge0,hHorizon]
  obtain ⟨hMat,hRateC,hRateI,hAtt,hYlo,hYhi,hdf0,_,hF,hP⟩ :=
    hFineL degrees hNum hn hT₀ hT hte hS hEnd hSchT hSchE p u eQ eT hQ hTag hMatch hStable ψ Φ G
      hPhi (hRows (Fin.last n)) hJets hClosed hLower hActual hMacro hBox hCore hVar hXi hCover hAdj hCoarseC hU hEntry
  obtain ⟨hOld,hCoRaw,hCoWork,hEmpty⟩ := hCoL degrees hNum hn hT₀ hT hte hS hEnd hSchT p u eQ eT hQ hTag hOffset ψ Φ G
    hRows hGraph hActual hGSl hClosed hPaid hSlope hConfig hCoarseC hVar hCover hAdj
  obtain ⟨hRC,hRI,hRate,hMatI,hNative,hISup⟩ := hImpL degrees hNum hn hT₀ hT hte hS hEnd hSchT
    p u eQ eT hQ hTag hMatch hStable ψ Φ G hPhi (hRows (Fin.last n)) hJets hClosed hLower hActual
    hMacro hBox hCore hVar hXi hCover hAdj hGraph hConfig hSharp hCc hy hCoarseC
  have hZero : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Icc 0 S) := integrableOn_zero
  have hDC := (continuous_paths hte hEnd hClosed hCoarseC).1
  have hUmax : (v.expanding:ℝ) ≤ uCap := by
    change (weightedNorm (fun _=>0) S (fun s=>(actualDifference q L te n μ Φ s).1.2.1):ℝ) ≤ uCap
    apply (norm_le_iff hS hZero hDC.fst.snd.fst).mpr
    intro s hs
    simpa only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,
      one_mul,Real.norm_eq_abs] using hU s hs
  have hCoSource := (coarse_source_at_entry (κ:=1/4) (Λ:=Λ) (L_pos_of_log_eight_le hNum.1) hte hS hcv hct
    (zero_le_one.trans hAco) μ Φ G hEntry hAge).2
  have hdc0 : 0 ≤ dc := by
    have hr := div_nonneg (tau_pos q L n).le (tau_pos q L (n-1)).le
    have hA := mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le (beta q))
    have hp := (positionRatio_pos q L n).le
    dsimp only [dc,coarseDelta]
    split_ifs <;> positivity
  have hCoBound : (v.coarse:ℝ) ≤ Cmain*e*Tc^3+dc*(uCap+(OriginalUnweightedFineFeedback.auxiliary v:ℝ)+v.angle+v.impulse) := by
    by_cases hz : n=0
    · rw [hEmpty hz]
      simp only [dc,coarseDelta,hz,ite_true,zero_mul,add_zero]
      positivity
    · have h := hCoWork uCap hu hUmax
      have hPay := mul_le_mul_of_nonneg_right hCoMain (mul_nonneg he (pow_nonneg hTc0 3))
      dsimp only [dc,coarseDelta]
      rw [if_neg hz]
      change (v.coarse:ℝ) ≤ coordinateMaximum q L (1/4) Λ μ n Φ G te+
        Tc*(bf*(tau q L n/tau q L (n-1)+tau q L n*Scales.h L^beta q)+cf*(positionRatio q L n)^3+
          8*(positionRatio q L n)^2)*(uCap+(OriginalUnweightedFineFeedback.auxiliary v:ℝ)+v.angle+v.impulse)+
        (cv*(eta q L n)^2+ct*(Aco*epsilon q L n)*(1+te/tau q L n)^2)*Tc^3 at h
      change coordinateMaximum q L (1/4) Λ μ n Φ G te+_ ≤ Cco*e*Tc^3 at hCoSource
      nlinarith only [h,hCoSource,hPay]
  have hFCn := hFC n S hS hSClock
  have hDXn := hDX n S hS hSClock
  simp only [pow_one] at hFCn hDXn
  have hdx0 : 0 ≤ dx := hDXn.1
  have hSum : Tc*(df+dc+dx) ≤ d := by linarith only [hFCn.2,hDXn.2]
  have hδ0 : 0 ≤ δ₀ := by dsimp only [δ₀];positivity
  have hδtol : δ₀ ≤ tol := by
    have h := le_mul_of_one_le_left (show 0 ≤ df+dc+dx by positivity) hTc
    have hd₁ := min_le_right (1/(48*(4*Cmain+1))) (tol/3)
    dsimp only [δ₀,d] at *
    nlinarith only [hSum,h,hd₁]
  have hFeedback : δ₀*(2+(4*Cmain)*Tc) ≤ 1/4 := by
    apply ReceiverTriangularAbsorption.unweighted_feedback_of_cap (by positivity) hTc hδ0
    have hDen : 0 < 48*(4*Cmain+1) := by positivity
    have hSmall := hSum.trans (min_le_left (1/(48*(4*Cmain+1))) (tol/3))
    have h := (le_div_iff₀ hDen).mp hSmall
    dsimp only [δ₀]
    nlinarith only [h]
  obtain ⟨hBThreshold,hSourcePaid⟩ := hSource n S hS hSClock
  have hBT : Bn*Tc ≤ 1 := by
    have hT2 : Tc ≤ Tc^2 := by nlinarith only [hTc]
    have hFac : 1 ≤ 16*(4*Cmain)^2 := by nlinarith only [hCmain]
    have h₁ := mul_le_mul_of_nonneg_left hT2 hBn
    have h₂ := le_mul_of_one_le_left (mul_nonneg hBn (sq_nonneg Tc)) hFac
    nlinarith only [hBThreshold,h₁,h₂]
  let Pmax := (Ai*epsilon q L n)*(1+(te/tau q L n+S))^2
  have hPM0 : 0 ≤ Pmax := by dsimp only [Pmax];positivity
  have hPM : Pmax ≤ 4*Ai*epsilon q L n*Tc^2 := by
    have hPow := pow_le_pow_left₀ (by linarith only [hAge0,hS] : 0 ≤ 1+(te/tau q L n+S))
      (by dsimp only [Tc];linarith only [hAge,hS] : 1+(te/tau q L n+S) ≤ 2*Tc) 2
    have h := mul_le_mul_of_nonneg_left hPow (mul_nonneg (zero_le_one.trans hAi) heps)
    dsimp only [Pmax]
    nlinarith only [h]
  have hXiEntry : ‖actualImpulse q L te n μ Φ 0‖ ≤ epsilon q L n :=
    (entry_components q L (1/4) Λ te n μ Φ G).2.2.2.2.1.trans hEntry
  have hImpBound := hSharpPay v heps hAge0 hAge hS (positionRatio_pos q L n).le
    ((positionRatio_le_one_eighth hq hNum.1 n).trans (by norm_num))
    (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le (beta q))) hev hPM0 hPM hXiEntry hu hUmax hBT
    (by simpa only [ReceiverSharpImpulseUnitIntegral.capPrice] using hISup)
  have hBase3 : 0 ≤ e*Tc^3 := mul_nonneg he (pow_nonneg hTc0 3)
  have hBase5 : 0 ≤ e*Tc^5 := mul_nonneg he (pow_nonneg hTc0 5)
  have hShape : 0 ≤ Tc*(uCap+(OriginalUnweightedFineFeedback.auxiliary v:ℝ)) := by positivity
  have hBnShape : 0 ≤ Bn*Tc*(uCap+(OriginalUnweightedFineFeedback.auxiliary v:ℝ)+v.angle) := by positivity
  have hFineMain : (v.action:ℝ)+v.stable ≤ Cmain*e*Tc^3+df*(uCap+(OriginalUnweightedFineFeedback.auxiliary v:ℝ)+v.angle+v.impulse) := by
    nlinarith only [hF,mul_le_mul_of_nonneg_right hCfMain hBase3]
  have hPhaseMain : (v.angle:ℝ) ≤ Cmain*Tc*(uCap+(OriginalUnweightedFineFeedback.auxiliary v:ℝ))+Cmain*e*Tc^3+
      df*((OriginalUnweightedFineFeedback.auxiliary v:ℝ)+v.angle+v.impulse) := by
    nlinarith only [hP,mul_le_mul_of_nonneg_right hCfMain hBase3,mul_le_mul_of_nonneg_right hCfMain hShape]
  have hImpulseMain : (v.impulse:ℝ) ≤ Cmain*e*Tc^5+Cmain*Bn*Tc*(uCap+(OriginalUnweightedFineFeedback.auxiliary v:ℝ)+v.angle)+dx*v.impulse := by
    have hLocal : (v.impulse:ℝ) ≤ Ci*e*Tc^5+Ci*Bn*Tc*(uCap+(OriginalUnweightedFineFeedback.auxiliary v:ℝ)+v.angle)+dx*v.impulse := by
      simpa only [dx,impulseDelta,e,Tc,Bn,mul_assoc] using hImpBound
    nlinarith only [hLocal,mul_le_mul_of_nonneg_right hCiMain hBase5,mul_le_mul_of_nonneg_right hCiMain hBnShape]
  obtain ⟨hRowY,hRowP,hRowX,hXbound⟩ := OriginalUnweightedReceiverAbsorption.from_rows v hCmain hTc he hBn
    hdf0 hdc0 hdx0 hu Y.coe_nonneg hYlo hYhi hFineMain hCoBound hPhaseMain hImpulseMain hFeedback hBThreshold
  refine ⟨hRC,hRI,hRate,hMat,hNative,δ₀,?_⟩
  exact ⟨hAtt,hYlo,hYhi,hδ0,hδtol,hFeedback,hBThreshold,hRowY,hRowP,hRowX,hXbound,hXbound.trans hSourcePaid⟩

end EulerLean.Patch.OriginalMaterialUnweightedComparison

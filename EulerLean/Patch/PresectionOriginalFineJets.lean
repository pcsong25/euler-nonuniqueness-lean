import EulerLean.Patch.PresectionOriginalFineRate
import EulerLean.Patch.PresectionImpulseRate
import EulerLean.Patch.OriginalScaledQueryAgreement
import EulerLean.Patch.OriginalReceiverStoppedHistory

/-! Both fine derivatives on the same original stopped histories,
before the section of the adjacent donor. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PresectionOriginalFineJets
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CanonicalSpatialRescaling CorrectedEnergyStatic ClusterCorrectedTransport
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedLowerShapeC1
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedNeutralUpperC1 ActivatedLargerObserverTailBounds HierarchyQuietSelectedCoarseSlopeC1
open SelectedFineUpperOffsetAffineHelper PresectionReceiverTail PresectionDonorCoverage
open SelectedFineTriangularWeightedRemainderHelper
open PresectionComparisonClock WeightedWienerSpace
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- The two fine jets and their joint numerical price. All core
guards here use the original radius of the graph comparison. The
quiet estimates, scaled impulse, fine reconstruction and sharp patch
estimate are obtained on these very disk histories. -/
theorem on_stopped_charts {q δ rn ap K Cgeo CQ Cf Ccentral Cs Cqs Cph Cqp Cy : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32)
    (hK : 16 ≤ K) (hGeo : 0 ≤ Cgeo) (hCQ : 1 ≤ CQ) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf)
    (hs : 0 ≤ Cs) (hqs : 0 ≤ Cqs) (hph : 0 ≤ Cph) (hqp : 0 ≤ Cqp) (hy : 0 ≤ Cy)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) :
    ∃ C ≥ (1:ℝ), ∀ᶠ L : ℝ in atTop, ∀ {B ε η₀ T te s κ Λ τStar Cproj Ccompare Dphase Djet
      cg σObs Rc M Cg J Cp Cchart Cpatch : ℝ} {n N : ℕ} {hq₀ : 1 < q},
    ∀ (hκ : 0 < κ) (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    n+1 ≤ N → te ≤ T → T ≤ 1 → s ≤ 1 →
    let τ := tau q L n
    let t := τ*s
    t ∈ Ioo (0:ℝ) T → t ≤ te →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT →
    ∀ (ψ : ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun w => canonicalVelocity (Ω 1 w))
    let Z := fun h => TransportedCanonicalReference.reference 1 (Ω h)
    let core := fun k => SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (centers (μ 1 k))
    let P := fun h z => actualParameters q L (μ h) n (Φ (Fin.last n) h) (τ*z)
    let X := fun z => (positionRatio q L n)⁻¹ • ((P 1 z).2.2-(P 0 z).2.2)
    (∀ (j : Fin (n+1)) (h : Fin 2), PhaseWitnessData q L δ 0 (T/tau q L j) Dphase Djet j N (Ω h) (μ h) (Φ j h)) →
    ActualParameterJetsData q L T n N Ω μ Φ → ActualReceiverCenteredPaths.ChartRows q L T n μ (Φ (Fin.last n)) →
    GraphComparisonData cg q L T κ Λ σObs Rc M Cg τStar J Cp Cchart Cpatch Cproj Cy Cph Ccompare
      hκ (fun _ => N) strength Ω μ n G →
    ActualLowerShapeData q L T κ Λ τStar Cy Cs μ n Φ G →
    ActualCoordinateData q L T κ Λ τStar Cy Cph Ccompare μ n Φ G →
    (∀ j : Fin n, t/tau q L j ≤ τStar) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ k) F
      (fun _ z => Z 1 z+(R L k:Plane)) w ≤ δ*R L k) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ n, CenteredChart.axesCLM
      (fun i => center (density (d q L k) 1 (μ 1 k i w))) ∈ SourceQuietChartClosure.sourceBox) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ n, core k w ≤ d q L k*rn) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ N, n < k → ∀ i j : Fin 4, j ≠ i →
      (ap/2)*d q L k ≤ ‖centers (μ 1 k) i w-centers (μ 1 k) j w‖) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ N, n < k → core k w ≤ d q L k*(ap/64)) →
    (∑ i : Fin 4, variance (μ 1 n i t)) ≤ 8*CQ*(a q L n)^2 →
    CompactThrough q L Cgeo te (n+1) (μ 1) →
    (∀ m, n+1 ≤ m → m+1 ≤ N → ThroughHorizon q L δ Cgeo K te N m (Ω 1) (μ 1)) →
    FineUpperOffsetData q L δ n (fun _=>N) μ t (fun h => Z h t) (Φ (Fin.last n)) ∧
    tailWeight q L t N n (μ 0)+tailWeight q L t N n (μ 1) ≤ C*(epsilon q L n*source q L n s) ∧
    ∃ (w : FullChartSmooth.Parameters) (v : Plane), HasDerivAt (fun z => P 1 z-P 0 z) w s ∧ HasDerivAt X v s ∧
      ‖w‖+‖v‖ ≤ C*(PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G t+epsilon q L n*source q L n s+(eta q L n)^2) := by
  let Cevt := eventConstant (2*CQ)
  have hevt : 0 ≤ Cevt := zero_le_one.trans (le_max_left _ _)
  have hCQ₀ := zero_le_one.trans hCQ
  have hrn' : 0 < 2*rn := by positivity
  have hrn'm : 2*rn ≤ 1/16 := by linarith only [hrnmax]
  obtain ⟨A,hA,hRates⟩ := PresectionOriginalFineRate.on_hierarchy (Cevt:=Cevt) hq hδ hδmax hrn' hrn'm
    hK hGeo hCQ₀ hf hJac hs hqs hph hqp hy hStatic
  obtain ⟨Cc,hCc,hConfig⟩ := fine_configuration_of_charts
  obtain ⟨B₁,hB,hImpulse⟩ := PresectionImpulseRate.from_query (zero_le_one.trans hA) hy hevt (zero_le_one.trans hCc) hCQ₀
  obtain ⟨_,_,_,_,hQuietFields⟩ := from_original_quiet_data
  obtain ⟨Cscaled,_,hScaled⟩ := OriginalScaledQueryAgreement.from_original
  have hAB : A ≤ A+2*B₁ := by linarith
  refine ⟨A+2*B₁,hA.trans hAB,?_⟩
  filter_upwards [hRates,eventually_ge_atTop (Real.log Cevt/(beta q+2))] with L hRatesL hExtra
  intro B ε η₀ T te s κ Λ τStar Cproj Ccompare Dphase Djet cg σObs Rc M Cg J Cp Cchart Cpatch n N hq₀ hκ degrees hNum
    hn hEnd hT hs1
  dsimp only
  intro ht hte p u eQ eT hQuiet hTag hMatch ψ Φ G
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let Z := fun h => TransportedCanonicalReference.reference 1 (Ω h)
  let τ := tau q L n
  let t := τ*s
  let nf : Fin (N+1) := ⟨n,by omega⟩
  have hT₀ : 0 < T := ht.1.trans ht.2
  have htT : t ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self ht
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le.trans hT⟩
  have hNat : n < N := by omega
  intro hPhi hJets hRows hGraph hLower hActual hClock hMacro hBox hCore hGap hUpperCore hVar hAdj hDeep
  have hN := hNum
  obtain ⟨hL,hSc,_,_,hMargin,_,_,_,_,hWidth,_⟩ := hN
  obtain ⟨hNeutral,hUpper⟩ := hQuietFields hq hδ hδmax hrn (hrnmax.trans (by norm_num)) degrees hNum hQuiet
  obtain ⟨_,_,hScale⟩ := hScaled hq hL hSc hδ hδmax hrn (hrnmax.trans (by norm_num)) hMargin hWidth hCQ hExtra
    hNat hT₀ hT p u eQ eT hQuiet hTag hMatch ψ hBox Φ hPhi
  have hEndClock : 0+tau q L nf*(T/tau q L nf) ≤ T := by rw [zero_add,mul_div_cancel₀ _ (tau_pos q L nf).ne']
  have hSq := hScale (Fin.last n) 0 (T/τ) le_rfl (div_nonneg hT₀.le (tau_pos q L n).le) hEndClock
  have hFD := hConfig q L T n μ Φ hRows
  have hQ₂ := OriginalReceiverStoppedHistory.quiet_radius_mono (show rn ≤ 2*rn by linarith only [hrn]) hQuiet
  have hCarrier := OriginalReceiverStoppedHistory.triggered_carrier hδ.le hT p (u 0) hTag ψ hMacro
  have hCoreFine := hCore t htT n le_rfl
  rw [show rn=(2*rn)/2 by ring] at hCoreFine
  obtain ⟨hTaylor,hTail,hRate⟩ := hRatesL hn hEnd hT hs1 ht hte p u eQ eT hQ₂ hTag ψ Φ G
    hJets hSq hLower hActual hRows hClock (hBox t htT n le_rfl) hCoreFine hVar hNeutral hUpper
    (fun w hw => hCarrier w ⟨hw.1,hw.2.trans hEnd⟩) hAdj hDeep
  have hSharp := ReceiverActualImpulseRow.sharp_patch_from_original (ap:=ap) hq hδ hδmax hrn degrees hNum hQuiet hTag
    ψ nf hNat T hT₀ hT hMacro hBox hCore hGap hUpperCore
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hMean,_,_,_,_,_,_,_,_,hCentered,_⟩ := hGraph.1.1
  have hVars (h : Fin 2) : (∑ i : Fin 4,variance (μ h n i t)) ≤ 8*CQ*(a q L n)^2 := by
    fin_cases h
    · exact (hQuiet.2.2.2.2.2.2.2.2.2.2 t ht1 nf).2.2.2.le
    · exact hVar
  obtain ⟨v,hv,hvB⟩ := hImpulse hq hL hSc hs1 ht Ω μ Φ G hJets hMean hCentered hActual hFD hRows
    hClock hSq (fun h => Z h t) hTaylor hSharp hVars hTail
  obtain ⟨w,hw,hwB⟩ := hRate v hv
  have hp := (positionRatio_le_one_eighth hq hL n).trans (by norm_num : (1/8:ℝ) ≤ 1)
  have hSrc : 0 ≤ epsilon q L n*source q L n s := mul_nonneg (epsilon_pos (L_pos_of_log_eight_le hL) q n).le
    (add_nonneg (timeRatio_pos q L n).le (mul_nonneg (deep_nonneg ..)
      (add_nonneg zero_le_one (nonneg_of_mul_nonneg_right ht.1.le (tau_pos q L n)))))
  refine ⟨hTaylor,hTail.trans (mul_le_mul_of_nonneg_right hAB hSrc),w,v,hw,hv,?_⟩
  nlinarith only [hwB,hvB,mul_le_of_le_one_left (norm_nonneg v) hp]

end EulerLean.Patch.PresectionOriginalFineJets

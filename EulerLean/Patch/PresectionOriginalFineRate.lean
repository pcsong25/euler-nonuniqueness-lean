import EulerLean.Patch.PresectionFineChartRate
import EulerLean.Patch.PresectionFineSpatialResidual
import EulerLean.Patch.PresectionFineUpperColumns
import EulerLean.Patch.PresectionEntryDiscrepancy
import EulerLean.Patch.OriginalFamilyFinePatchSize

/-! The complete fine-chart derivative on the preliminary physical
interval. Its independently scaled impulse is retained at its actual
position-ratio coefficient. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PresectionOriginalFineRate
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CanonicalSpatialRescaling CorrectedEnergyStatic
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedLowerShapeC1
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedNeutralUpperC1 ActivatedLargerObserverTailBounds
open SelectedFineTriangularWeightedRemainderHelper SelectedFinePhaseComparisonHelper
open SelectedFineUpperOffsetAffineHelper PresectionReceiverTail PresectionDonorCoverage
open PresectionComparisonClock WeightedWienerSpace ClusterCorrectedTransport
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- From the actual stopped charts, lower comparison and original
donor histories, derive the full fine vector jet before the section.
One scale supplies both required spatial margins for all cutoffs. -/
theorem on_hierarchy {q δ rn K Cgeo CQ Cf Ccentral Cs Cqs Cph Cqp Cy Cevt : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/16)
    (hK : 16 ≤ K) (hGeo : 0 ≤ Cgeo) (hCQ : 0 ≤ CQ) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf)
    (hs : 0 ≤ Cs) (hqs : 0 ≤ Cqs) (hph : 0 ≤ Cph) (hqp : 0 ≤ Cqp) (hy : 0 ≤ Cy)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) :
    ∃ C ≥ (1:ℝ), ∀ᶠ L : ℝ in atTop, ∀ {B T te s κ Λ τStar Cscaled Ccompare CU CP : ℝ} {n N : ℕ} {hq₀ : 1 < q},
    n+1 ≤ N → te ≤ T → T ≤ 1 → s ≤ 1 →
    let τ := tau q L n
    let t := τ*s
    t ∈ Ioo (0:ℝ) T → t ≤ te →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    ∀ (ψ : ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let Z := fun h => TransportedCanonicalReference.reference 1 (Ω h)
    let P := fun h z => actualParameters q L (μ h) n (Φ (Fin.last n) h) (τ*z)
    let α := positionRatio q L n
    let X := fun z => α⁻¹ • ((P 1 z).2.2-(P 0 z).2.2)
    ActualParameterJetsData q L T n N Ω μ Φ →
    ScaledQueryData q L 0 (T/τ) Cscaled Cevt n μ (Φ (Fin.last n)) →
    ActualLowerShapeData q L T κ Λ τStar Cy Cs μ n Φ G →
    ActualCoordinateData q L T κ Λ τStar Cy Cph Ccompare μ n Φ G →
    ActualReceiverCenteredPaths.ChartRows q L T n μ (Φ (Fin.last n)) →
    (∀ j : Fin n, t/tau q L j ≤ τStar) →
    CenteredChart.axesCLM (fun i => center (density (d q L n) 1 (μ 1 n i t))) ∈ SourceQuietChartClosure.sourceBox →
    SourceSupportRadiusContinuity.rawRadius (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ n)
      (IntervalContinuousFlow.forward 1 (fun w => canonicalVelocity (Ω 1 w))) (centers (μ 1 n)) t ≤ d q L n*(rn/2) →
    (∑ i : Fin 4, variance (μ 1 n i t)) ≤ 8*CQ*(a q L n)^2 →
    NeutralData q L N (μ 0) → UpperData q L δ CU CP N (μ 0) →
    (∀ w ∈ Icc (0:ℝ) te, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z 1 w+(R L j:Plane)) (δ*R L j) → μ 1 j i w x=0) →
    CompactThrough q L Cgeo te (n+1) (μ 1) →
    (∀ m, n+1 ≤ m → m+1 ≤ N → ThroughHorizon q L δ Cgeo K te N m (Ω 1) (μ 1)) →
    FineUpperOffsetData q L δ n (fun _ => N) μ t (fun h => Z h t) (Φ (Fin.last n)) ∧
    tailWeight q L t N n (μ 0)+tailWeight q L t N n (μ 1) ≤ C*(epsilon q L n*source q L n s) ∧
    ∀ v : Plane, HasDerivAt X v s → ∃ w : FullChartSmooth.Parameters, HasDerivAt (fun z => P 1 z-P 0 z) w s ∧
      ‖w‖ ≤ C*(PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G t+epsilon q L n*source q L n s+(eta q L n)^2)+α*‖v‖ := by
  obtain ⟨J,hJ,hChart⟩ := PresectionFineChartRate.exists_bound
  obtain ⟨M,hM,hResidual⟩ := PresectionFineSpatialResidual.exists_bound hf.le hs hqs hph hqp hy hCQ hStatic
  obtain ⟨A,hA,hUpper⟩ := PresectionFineUpperColumns.exists_bound hK hGeo
  let C := J+M+A
  have hCA : A ≤ C := by dsimp only [C]; linarith
  refine ⟨C,hA.trans hCA,?_⟩
  obtain ⟨Lmin,_,hPatch⟩ := OriginalFamilyFinePatchSizeHelper.exists_threshold hq hδ hδmax hrn hrnmax (Real.log 8)
  have hShrink : ∀ᶠ L : ℝ in atTop, 2*h L < δ := by
    have hLim : Tendsto (fun L : ℝ => 2*h L) atTop (𝓝 0) := by
      simpa only [Scales.h,mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2
    exact hLim.eventually (gt_mem_nhds hδ)
  filter_upwards [eventually_ge_atTop Lmin,hShrink,eventually_ge_atTop (Real.log 2/(3*alpha q))] with L hLm hSh hSc
  intro B T te s κ Λ τStar Cscaled Ccompare CU CP n N hq₀ hn hEnd hT hs1
  dsimp only
  intro ht hte p u eQ eT hQuiet hTag ψ Φ G
  let τ := tau q L n
  let t := τ*s
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let Z := fun h => TransportedCanonicalReference.reference 1 (Ω h)
  let P := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h)
  let nf : Fin (N+1) := ⟨n,Nat.lt_succ_of_le ((Nat.le_succ n).trans hn)⟩
  intro hJets hScaled hLower hActual hRows hClock hBox hCore hVar hN hU hMacro hAdj hDeep
  obtain ⟨hL,hPatchL⟩ := hPatch L hLm
  have hL₀ := (L_pos_of_log_eight_le hL).le
  have hsc : Real.log 2 ≤ 3*alpha q*L := by
    simpa only [mul_comm L] using (div_le_iff₀ (show 0 < 3*alpha q by have := alpha_pos hq; positivity)).mp hSc
  have hSize : 2*d q L n ≤ δ*R L n := by
    have h := NonselfCentroidBallSpatial.d_le_h_mul_radius hq hL₀ n
    nlinarith only [h,mul_le_mul_of_nonneg_right hSh.le (R_pos L n).le]
  have htT : t ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self ht
  have htE : t ∈ Icc (0:ℝ) te := ⟨ht.1.le,hte⟩
  have ht1 : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans_le hT⟩
  have hNat : n ≤ N := (Nat.le_succ n).trans hn
  have hTime : time 0 τ s=t := zero_add _
  have hAge : t/τ=s := mul_div_cancel_left₀ s (tau_pos q L n).ne'
  have hPar (h : Fin 2) := (hRows t htT h).2
  have hFinePatch := hPatchL n hNat p (u 0) eQ eT hQuiet hTag ψ ht1 (Z 1 t) (hMacro t htE) hBox hCore
  obtain ⟨_,_,_,_,_,hTri,hShp⟩ := weighted_remainder_at hf hJac hqs hL₀ hStatic hNat Ω μ Φ G
    hJets hScaled hLower hFinePatch ht hTime hClock hPar
  obtain ⟨_,_,_,_,_,hJet,hPh⟩ := fine_phase_comparison_at hqp hL₀ hStatic hNat Ω μ Φ G
    hJets hScaled hLower hActual hFinePatch ht hTime hClock hPar
  obtain ⟨hTaylor,hTails,hCols⟩ := hUpper hq hL hsc hδ hδmax hn hSize hEnd hT htE (hAge.trans_le hs1) p u eQ eT
    hQuiet hTag ψ hN hU hMacro hAdj hDeep Φ G hRows hVar hf.le hShp hPh
  have hVars (h : Fin 2) : (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*CQ*(a q L n)^2 := by
    fin_cases h
    · exact (hQuiet.2.2.2.2.2.2.2.2.2.2 t (Ioo_subset_Icc_self ht1) nf).2.2.2.le
    · exact hVar
  have hp' (h : Fin 2) : (P h t).1 ∈ smallSaddleBox ∧ ‖(P h t).2.2‖ ≤ 1/16 := ⟨(hPar h).1,(hPar h).2.1⟩
  have hR := hResidual hq hL₀ Ω μ Φ G hp' hVars hShp hPh
  have hNorm := hChart q L T 0 s n N Ω μ Φ
  simp only [time,zero_add] at hNorm
  let F := ‖P 1 t-P 0 t‖
  let X := ‖(positionRatio q L n)⁻¹ • ((P 1 t).2.2-(P 0 t).2.2)‖
  let D := coordinateMaximum q L κ Λ μ n Φ G t
  let e := epsilon q L n*source q L n s
  let η := eta q L n
  let W := PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G t
  have hW : W=F+X+D := rfl
  have hF : 0 ≤ F := norm_nonneg _
  have hX : 0 ≤ X := norm_nonneg _
  have hD : 0 ≤ D := by dsimp only [D,coordinateMaximum]; positivity
  have he : 0 ≤ e := mul_nonneg (epsilon_pos (L_pos_of_log_eight_le hL) q n).le
    (add_nonneg (timeRatio_pos q L n).le (mul_nonneg (deep_nonneg q L n)
      (add_nonneg zero_le_one (hAge ▸ div_nonneg htE.1 (tau_pos q L n).le))))
  have hCost : A*epsilon q L n*source q L n (t/τ)=A*e := by rw [hAge,mul_assoc]
  refine ⟨hTaylor,hTails.trans (hCost.le.trans (mul_le_mul_of_nonneg_right hCA he)),?_⟩
  intro v hV
  obtain ⟨w,hw,hb,_⟩ := hNorm (fun h => (hPar h).1) hTri hJet v hV
  refine ⟨w,hw,?_⟩
  let RS := ReceiverFineResidualPrice.shapeTerms q L t n N Ω μ Φ
  let RP := ReceiverFineResidualPrice.phaseTerms q L t n N Ω μ Φ
  change ‖w‖ ≤ J*F+‖RS.1‖+|RP.1|+positionRatio q L n*‖v‖ at hb
  change ‖RS.1‖+|RP.1| ≤ M*(F+D+η^2)+‖RS.2‖+|RP.2| at hR
  have hCol : ‖RS.2‖+|RP.2| ≤ A*e := hCols.trans_eq hCost
  have hF' : F ≤ W+e+η^2 := by rw [hW]; linarith only [hX,hD,he,sq_nonneg η]
  have hFE : F+D+η^2 ≤ W+e+η^2 := by rw [hW]; linarith only [hX,he]
  have he' : e ≤ W+e+η^2 := by rw [hW]; linarith only [hF,hX,hD,sq_nonneg η]
  change ‖w‖ ≤ (J+M+A)*(W+e+η^2)+positionRatio q L n*‖v‖
  nlinarith only [hb,hR,hCol,mul_le_mul_of_nonneg_left hF' (zero_le_one.trans hJ),
    mul_le_mul_of_nonneg_left hFE (zero_le_one.trans hM),mul_le_mul_of_nonneg_left he' (zero_le_one.trans hA)]

end EulerLean.Patch.PresectionOriginalFineRate

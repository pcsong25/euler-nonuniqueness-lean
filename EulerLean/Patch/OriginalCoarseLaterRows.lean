import EulerLean.Patch.ActualCoarseUnweightedPrefix
import EulerLean.Patch.SelectedPresectionOriginalRows
import EulerLean.Patch.OriginalOutgoingUpperColumns
import EulerLean.Patch.ReceiverImpulseWeightedIntegral

/-! The later coarser comparison on the original finite Euler families,
with the quadratic source derived from the outgoing donors on this prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalCoarseLaterRows
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CorrectedEnergyStatic CanonicalSpatialRescaling ClusterCorrectedTransport
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedLowerShapeC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedStableRateC1 HierarchyQuietSelectedCoarseSlopeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open SelectedFineTriangularWeightedRemainderHelper WeightedWienerSpace HierarchyQuietSelectedAlignedMeanC1
open ReceiverFineWeightedIntegral ActivatedLargerObserverTailBounds ActivatedDeepGradientTails ReceiverImpulseWeightedIntegral
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- The current variance and outgoing tails are used only after the
section. The native inequality is valid on every closed subinterval,
including those starting at the genuine inherited endpoint. -/
theorem on_original_histories {q δ rn ap CQ K Cgeo M Cg Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc
    Ccentral Cqs Cqp Clinear Cfine τStar : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32)
    (hap : 0 < ap) (hCQ : 1 ≤ CQ) (hK : 16 ≤ K) (hM : 0 ≤ M) (hCg : 0 ≤ Cg) (hy : 0 ≤ Cy)
    (hMean : 0 ≤ CpMean) (hSh : 0 ≤ Csh) (hPh : 0 ≤ Cph) (hAct : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch)
    (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc) (hCent : 0 ≤ Ccentral) (hqs : 0 ≤ Cqs) (hqp : 0 ≤ Cqp)
    (hLinear : 0 ≤ Clinear) (hFineC : 0 ≤ Cfine) (hStar : 0 < τStar) :
    ∃ A ≥ (1:ℝ), ∀ Csched ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {B ε η₀ T te S Λ Cproj Ccompare CphaseLower Cchart J : ℝ} {N n : ℕ} {hq₀ : 1 < q},
    ∀ (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    n < N → 0 < T → T ≤ 1 → 0 ≤ te → 0 ≤ S → time te (tau q L n) S ≤ T →
    T ≤ Csched*(∑ j ∈ Finset.Icc n N,tau q L j*(1+ell q L j)) →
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
    (∀ s ∈ Ioo (0:ℝ) S, (∑ i : Fin 4,variance (μ 1 n i (f s))) ≤ 8*CQ*(a q L n)^2) →
    ActivatedCoverage q L δ Cgeo K te (f S) N n (Ω 1) (μ 1) →
    (∀ s ∈ Ioo (0:ℝ) S, PresectionReceiverTail.OutgoingAt q L δ Cgeo K (f s) N n (Ω 1) (μ 1)) →
    let gap := HierarchyCentroidAverage.hessianConstant (ap/2)/4+12/(ap/2)^3
    let E := fun s => coordinateMaximum q L (1/4) Λ μ n Φ G (f s)
    let tail := fun s => A*epsilon q L n*(1+te/tau q L n+s)^2
    let P := fun s => ActualCoarseLateMaximum.price q L M Cg Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral Cqs Cqp Clinear
      Cfine CQ (eventConstant (2*CQ)) Cg (1/2) gap n (E s) ‖actualDifference q L te n μ Φ s‖ ‖actualImpulse q L te n μ Φ s‖ (tail s)
    ContinuousOn E (Icc 0 S) ∧ ContinuousOn P (Icc 0 S) ∧ IntegrableOn P (Icc 0 S) ∧
    (∀ s ∈ Ioo (0:ℝ) S,∀ ε > 0, ∀ᶠ v : ℝ in 𝓝[>] 0,(E (s+v)-E s)/v ≤ P s+ε) ∧
    ∀ a ∈ Icc (0:ℝ) S, ∀ b ∈ Icc a S, IntervalIntegrable P volume a b ∧ E b ≤ E a+∫ z in a..b,P z := by
  obtain ⟨A,hA,hForce⟩ := OriginalOutgoingUpperColumns.forcing_polynomial Cgeo K hK
  obtain ⟨_,_,_,_,hQuietFields⟩ := from_original_quiet_data
  refine ⟨A,hA,?_⟩
  intro Csched hSched
  filter_upwards [SourceComparisonShortClock.eventually_finite_schedule hq hSched hStar] with L hCl
  intro B ε η₀ T te S Λ Cproj Ccompare CphaseLower Cchart J N n hq₀ degrees hNum hn hT₀ hT hte hS hEnd hSchedT
    p u eQ eT hQ hTag hOffset ψ Φ G
  dsimp only
  intro hRows hGr hActual hGSl hClosed hPaid hSlope hFine hCoarse hVar hCover hAdj
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let τ := tau q L n
  let f := time te τ
  let tail := fun s => A*epsilon q L n*(1+te/τ+s)^2
  have hτ := tau_pos q L n
  have hTimes (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : f s ∈ Icc (0:ℝ) T := ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  obtain ⟨hNeutral,_⟩ := hQuietFields hq hδ hδmax hrn (hrnmax.trans (by norm_num)) degrees hNum hQ
  have he := (epsilon_pos (L_pos_of_log_eight_le hNum.1) q n).le
  have hTail (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) :
      ActualCoarseAlignedCenterPreliminaryPayment.tail q L (f s) (fun _=>N) n μ 16 96 ≤ tail s := by
    have ht : f s ∈ Icc te (f S) := ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hs.1.le),add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2.le hτ.le)⟩
    have h := ReceiverImpulseNumericalPrice.original_tail_all hq hNum.1 hK hn hte (hEnd.trans hT) ht p (u 0) eQ hTag ψ hNeutral hCover (hAdj s hs)
    have hAge : f s/τ=te/τ+s := by
      change (te+τ*s)/τ=_
      rw [add_div,show τ*s/τ=s from (div_eq_iff hτ.ne').2 (mul_comm τ s)]
    have hf := hForce (f s/τ) (div_nonneg (hTimes s (Ioo_subset_Icc_self hs)).1 hτ.le)
    rw [hAge] at hf
    have hPaid := mul_le_mul_of_nonneg_left hf he
    rw [hAge] at h
    calc
      _ ≤ epsilon q L n*ActualCoarseUpperPhaseIntegral.forcing Cgeo K (te/τ+s) := by
        simpa [ActualCoarseAlignedCenterPreliminaryPayment.tail,μ,Fin.sum_univ_two,tailWeight] using h
      _ ≤ tail s := by dsimp only [tail]; nlinarith only [hPaid,show 1+(te/τ+s)=1+te/τ+s by ring]
  have hBoth (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) (h : Fin 2) :
      (∑ i : Fin 4,variance (μ h n i (f s))) ≤ 8*CQ*(a q L n)^2 := by
    have hz := hTimes s (Ioo_subset_Icc_self hs)
    fin_cases h
    · exact (hQ.2.2.2.2.2.2.2.2.2.2 (f s) ⟨hz.1,hz.2.trans hT⟩ ⟨n,by omega⟩).2.2.2.le
    · exact hVar s hs
  have hPos := SelectedPresectionOriginalRows.positive_tags p (u 0) eQ eT hQ hTag ψ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hAligned,_⟩ := hGr.1.1
  have hAligned' : HierarchyMatchedLowerAlignedCenterC1.AlignedCenterData (ap/2) q L T (1/4) Λ ((1/2:ℝ)/4)
      M Cg (1/2) τStar CpMean (fun _=>N) strength μ n G := by
    simpa only [show (1/2:ℝ)/4=1/8 by norm_num] using hAligned
  have hData (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) (j : Fin (n+1)) (h : Fin 2) := (hRows j t (Ioo_subset_Icc_self ht) h).2
  have hTC : Continuous tail := by dsimp only [tail]; fun_prop
  obtain ⟨hE,hP,hDer,hAll⟩ := ActualCoarseUnweightedPrefix.on_prefix (n:=n) (N:=N) (Cphase:=CphaseLower) (Ccompare:=Ccompare)
    (half_pos hap) hT hq hNum.1 hCl.2.1 hM hCg hy hMean hSh hPh hAct hPatch hCs hCp hCc hCent hqs hqp hLinear
    hFineC (zero_le_one.trans hCQ) (zero_le_one.trans (le_max_left _ _)) hCg (by norm_num : (0:ℝ)<1/2) hte hS hEnd
    Ω μ Φ G hAligned' hActual hPaid hn.le hOffset hSlope hGSl hFine hClosed hCoarse (fun j=>(hNum.2.2.1 j).2.2.le)
    (fun j=>(hCl.2.2 j n N j.isLt T hT₀.le hSchedT).le) (fun t ht j h=>(hData t ht j h).1)
    (fun t ht j h=>(hData t ht j h).2.1) (fun t ht j h=>(hData t ht j h).2.2) hBoth
    (fun s hs=>hPos _ ⟨(hTimes _ (Ioo_subset_Icc_self hs)).1,(hTimes _ (Ioo_subset_Icc_self hs)).2.trans hT⟩)
    tail hTC.continuousOn (fun _ _=>mul_nonneg (mul_nonneg (zero_le_one.trans hA) he) (sq_nonneg _)) hTail
  exact ⟨hE,hP,hP.integrableOn_compact isCompact_Icc,hDer,hAll⟩

end EulerLean.Patch.OriginalCoarseLaterRows

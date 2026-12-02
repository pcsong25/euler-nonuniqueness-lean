import EulerLean.Patch.SelectedPresectionOriginalRows
import EulerLean.Patch.PresectionOriginalFineJets
import EulerLean.Patch.ActualCoarsePreliminaryMaximum
import EulerLean.Patch.PresectionCoarseSourcePrice
import EulerLean.Patch.PresectionEntryEstimate

/-! Printed p. 55. The comparison at the new event origin is inherited
from the original finite Euler data at physical time zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalInheritedReceiverEstimate
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CorrectedEnergyStatic CanonicalSpatialRescaling ClusterCorrectedTransport
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedCoarseSlopeC1
open HierarchyQuietSelectedLowerGraphSlopeC1 SelectedFineTriangularWeightedRemainderHelper
open ActivatedLargerObserverTailBounds PresectionDonorCoverage PresectionReceiverTail PresectionComparisonClock WeightedWienerSpace
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- Use the actual earlier disk histories, compact adjacent donor and
individual deeper donor stages, with the same graph paths through T.
Clock availability is derived from the finite schedules at one large
scale. The estimate needs no prescribed discrepancy slope or event
value. -/
theorem on_stopped_charts
    {q δ rn ap K Cgeo CQ Cf Ccentral Cshape Cqs CphaseLower Cqp Cy M Cg CpMean
      Csh Cph Caction Cpatch Cs Cp Cc Clinear Cfine τStar : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32) (hap : 0 < ap)
    (hK : 16 ≤ K) (hGeo : 0 ≤ Cgeo) (hCQ : 1 ≤ CQ) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf)
    (hShape : 0 ≤ Cshape) (hqs : 0 ≤ Cqs) (hPhaseL : 0 ≤ CphaseLower) (hqp : 0 ≤ Cqp) (hy : 0 ≤ Cy)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) (hM : 0 ≤ M) (hCg : 0 ≤ Cg)
    (hMean : 0 ≤ CpMean) (hSh : 0 ≤ Csh) (hPh : 0 ≤ Cph) (hAct : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch)
    (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc) (hCentral : 0 ≤ Ccentral) (hLinear : 0 ≤ Clinear)
    (hFineC : 0 ≤ Cfine) (hStar : 0 < τStar) :
    ∃ C ≥ (1:ℝ), ∀ {Csched tol : ℝ}, 0 ≤ Csched → 0 < tol → ∀ᶠ L : ℝ in atTop,
    ∀ {B ε η₀ T te κ Λ Cproj Ccompare Dphase Djet J Cchart : ℝ} {n N : ℕ} {hq₀ : 1 < q},
    ∀ (hκ : 0 < κ) (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    n < N → 0 < T → T ≤ 1 → 0 ≤ te → te ≤ T →
    T ≤ Csched*(∑ j ∈ Finset.Icc n N, tau q L j*(1+ell q L j)) →
    te ≤ Csched*(∑ j ∈ Finset.Icc (n+1) N, tau q L j*(1+ell q L j)) →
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
    let Z := TransportedCanonicalReference.reference 1 (Ω 1)
    let core := fun k => SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (centers (μ 1 k))
    let τ := tau q L n
    let S := te/τ
    let W := PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G
    (∀ (j : Fin (n+1)) (h : Fin 2), PhaseWitnessData q L δ 0 (T/tau q L j) Dphase Djet j N (Ω h) (μ h) (Φ j h)) →
    (∀ j : Fin (n+1), ActualReceiverCenteredPaths.ChartRows q L T j μ (Φ j)) →
    GraphComparisonData (ap/2) q L T κ Λ (1/2) (1/8) M Cg τStar J CpMean Cchart Cpatch Cproj Cy CphaseLower Ccompare
      hκ (fun _=>N) strength Ω μ n G →
    ActualCoordinateData q L T κ Λ τStar Cy CphaseLower Ccompare μ n Φ G →
    ActualLowerShapeData q L T κ Λ τStar Cy Cshape μ n Φ G →
    GraphSlopeData q L T κ Λ (1/2) τStar Cg Cy (fun _=>N) μ n Φ G →
    ActualParameterJetsData q L T n N Ω μ Φ → ClosedParameterData q L T n μ Φ →
    PaidFullGradientCoordinateData q L T κ Λ τStar Cy Cfine (fun _=>N) μ n Φ G →
    CurrentGradientPaidSlopeData Cs Cp Cc Ccentral Cqs Cqp Clinear Cfine Csh Cph Caction Cpatch Cy M Cg q L T κ Λ τStar n N Ω μ Φ G →
    FineConfigurationData Cc q L T n μ Φ →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (fun _ z => Z z+(R L k:Plane)) w ≤ δ*R L k) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ n, CenteredChart.axesCLM (fun i => center (density (d q L k) 1 (μ 1 k i w))) ∈ SourceQuietChartClosure.sourceBox) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ n, core k w ≤ d q L k*rn) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ N, n < k → ∀ i j : Fin 4, j ≠ i → (ap/2)*d q L k ≤ ‖centers (μ 1 k) i w-centers (μ 1 k) j w‖) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ N, n < k → core k w ≤ d q L k*(ap/64)) →
    (∀ w ∈ Ioo (0:ℝ) te, (∑ i : Fin 4, variance (μ 1 n i w)) ≤ 8*CQ*(a q L n)^2) →
    CompactThrough q L Cgeo te (n+1) (μ 1) →
    (∀ m, n+1 ≤ m → m+1 ≤ N → ThroughHorizon q L δ Cgeo K te N m (Ω 1) (μ 1)) →
    W 0=0 ∧ (∀ s ∈ Icc (0:ℝ) S, W (τ*s)/epsilon q L n ≤ C*Real.exp (C*s)*accumulated q L n s) ∧
    1 ≤ Real.exp (C*S) ∧ Real.exp (C*S) < 1+tol ∧ W te ≤ tol*epsilon q L n ∧
    |MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n)) 0| ≤ tol*epsilon q L n := by
  obtain ⟨A,hA,hFine⟩ := PresectionOriginalFineJets.on_stopped_charts (ap:=ap) hq hδ hδmax hrn hrnmax
    hK hGeo hCQ hf hJac hShape hqs hPhaseL hqp hy hStatic
  let Gap := HierarchyCentroidAverage.hessianConstant (ap/2)/4+12/(ap/2)^3
  obtain ⟨D,hD,hPrice⟩ := PresectionCoarseSourcePrice.exists_bound M Cg Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc
    Ccentral Cqs Cqp Clinear Cfine CQ Cg (1/2) Gap A
  let C := A+D
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  refine ⟨C,hC,?_⟩
  intro Csched tol hSched htol
  filter_upwards [hFine,SourceComparisonShortClock.eventually_finite_schedule hq hSched (lt_min hStar zero_lt_one),
    PresectionEntryEstimate.uniformly_small hq hSched (zero_le_one.trans hC) htol] with L hRate hClocks hUniform
  intro B ε η₀ T te κ Λ Cproj Ccompare Dphase Djet J Cchart n N hq₀ hκ degrees hNum hn hT₀ hT hte₀ hEnd hScheduleT hScheduleE
    p u eQ eT hQuiet hTag hMatch ψ Φ G
  dsimp only
  intro hPhi hRows hGraph hActual hShapeG hGraphSl hJets hClosed hPaid hSlope hFineConf hMacro hBox hCore hGap hHigh hVar hAdj hDeep
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let τ := tau q L n
  let S := te/τ
  let P := fun h t => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let X := fun s => (positionRatio q L n)⁻¹ • ((P 1 (τ*s)).2.2-(P 0 (τ*s)).2.2)
  let W := PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G
  let e := fun s => epsilon q L n*source q L n s
  let Tail := fun t => A*e (t/τ)
  have hτ := tau_pos q L n
  have hL := hClocks.1
  have hSc := hClocks.2.1
  have hShort : S ≤ 1 := ((hClocks.2.2 n (n+1) N (Nat.lt_succ_self n) te hte₀ hScheduleE).trans_le (min_le_right _ _)).le
  have hClock (j : Fin n) : T/tau q L j ≤ τStar :=
    ((hClocks.2.2 j n N j.isLt T hT₀.le hScheduleT).trans_le (min_le_left _ _)).le
  have hTimes (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) : τ*s ∈ Ioo (0:ℝ) te :=
    ⟨mul_pos hτ hs.1,by simpa only [S,τ,mul_comm (tau q L n)] using (lt_div_iff₀ hτ).mp hs.2⟩
  have he₀ (s : ℝ) (hs : 0 ≤ s) : 0 ≤ e s :=
    mul_nonneg (epsilon_pos (L_pos_of_log_eight_le hL) q n).le
      (add_nonneg (timeRatio_pos q L n).le (mul_nonneg (deep_nonneg ..) (add_nonneg zero_le_one hs)))
  have hQuery (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) :
      tailWeight q L (τ*s) N n (μ 0)+tailWeight q L (τ*s) N n (μ 1) ≤ A*e s ∧
      ∃ (w : FullChartSmooth.Parameters) (v : Plane), HasDerivAt (fun z=>P 1 (τ*z)-P 0 (τ*z)) w s ∧
        HasDerivAt X v s ∧ ‖w‖+‖v‖ ≤ A*(W (τ*s)+e s+(eta q L n)^2) := by
    have ht := hTimes s hs
    have htT : τ*s ∈ Ioo (0:ℝ) T := ⟨ht.1,ht.2.trans_le hEnd⟩
    have hNow (j : Fin n) := (div_le_div_of_nonneg_right htT.2.le (tau_pos q L j).le).trans (hClock j)
    exact (hRate hκ degrees hNum hn hEnd hT (hs.2.le.trans hShort) htT ht.2.le p u eQ eT hQuiet hTag hMatch ψ Φ G
      hPhi hJets (hRows (Fin.last n)) hGraph hShapeG hActual hNow hMacro hBox hCore hGap hHigh (hVar _ ht) hAdj hDeep).2
  have hTails (t : ℝ) (ht : t ∈ Ioo (0:ℝ) te) :
      ActualCoarseAlignedCenterPreliminaryPayment.tail q L t (fun _=>N) n μ 16 96 ≤ Tail t := by
    have h := (hQuery (t/τ) ⟨div_pos ht.1 hτ,(div_lt_div_iff_of_pos_right hτ).mpr ht.2⟩).1
    rw [mul_div_cancel₀ _ hτ.ne'] at h
    simpa only [ActualCoarseAlignedCenterPreliminaryPayment.tail,Fin.sum_univ_two,tailWeight] using h
  have hVars (t : ℝ) (ht : t ∈ Ioo (0:ℝ) te) (h : Fin 2) :
      (∑ i : Fin 4,variance (μ h n i t)) ≤ 8*CQ*(a q L n)^2 := by
    fin_cases h
    · exact (hQuiet.2.2.2.2.2.2.2.2.2.2 t ⟨ht.1.le,(ht.2.le.trans hEnd).trans hT⟩
        ⟨n,by omega⟩).2.2.2.le
    · exact hVar t ht
  have hNonneg := SelectedPresectionOriginalRows.positive_tags p (u 0) eQ eT hQuiet hTag ψ
  obtain ⟨hDonor,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hAligned,_⟩ := hGraph.1.1
  have hAligned' : HierarchyMatchedLowerAlignedCenterC1.AlignedCenterData (ap/2) q L T κ Λ ((1/2:ℝ)/4)
      M Cg (1/2) τStar CpMean (fun _=>N) strength μ n G := by
    simpa only [show (1/2:ℝ)/4=1/8 by norm_num] using hAligned
  obtain ⟨hZ,hW,hWclock⟩ := OriginalReceiverStoppedHistory.anchored hn hT₀.le hT hStar.le hκ
    p u eQ eT hQuiet hTag hMatch ψ Φ G hPhi hClosed hDonor hClock
  have hE := SelectedPresectionOriginalRows.coarse_continuous hClosed hW
  have hTailC : Continuous Tail := by dsimp only [Tail,e,source]; fun_prop
  have hData (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) (j : Fin (n+1)) (h : Fin 2) := (hRows j t (Ioo_subset_Icc_self ht) h).2
  obtain ⟨_,hSl,_⟩ := ActualCoarsePreliminaryMaximum.integral_row (n:=n) (N:=N) (T:=T) (H:=te) (κ:=κ) (Λ:=Λ)
    (τStar:=τStar) (Cphase:=CphaseLower) (Ccompare:=Ccompare) (half_pos hap) hq hL hSc hM hCg hy hMean
    hSh hPh hAct hPatch hCs hCp hCc hCentral hqs hqp hLinear hFineC (zero_le_one.trans hCQ) hCg (by norm_num : (0:ℝ)<1/2) hEnd
    Ω μ Φ G hAligned' hActual hPaid hSlope hGraphSl hFineConf hClosed hE (fun j=>(hNum.2.2.1 j).2.2.le) hClock
    (fun t ht j h=>(hData t ht j h).1) (fun t ht j h=>(hData t ht j h).2.1) (fun t ht j h=>(hData t ht j h).2.2)
    hVars (fun t ht=>hNonneg t ⟨ht.1.le,(ht.2.le.trans hEnd).trans hT⟩) Tail hTailC.continuousOn
    (fun t ht=>mul_nonneg (zero_le_one.trans hA) (he₀ _ (div_nonneg ht.1.le hτ.le))) hTails
  refine ⟨hZ,hUniform n N te κ Λ μ Φ G hte₀ hScheduleE (hWclock S ((mul_div_cancel₀ te hτ.ne').le.trans hEnd)) hZ ?_⟩
  intro s hs
  let t := τ*s
  let E := coordinateMaximum q L κ Λ μ n Φ G t
  let F := ‖P 1 t-P 0 t‖
  let c := ActualCoarsePreliminaryMaximum.price q L M Cg Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral Cqs Cqp
    Clinear Cfine CQ Cg (1/2) Gap n E F ‖X s‖ (Tail t)
  obtain ⟨w,v,hw,hv,hFineSum⟩ := (hQuery s hs).2
  have hE₀ : 0 ≤ E := by dsimp only [E,coordinateMaximum]; positivity
  have hPriceAt := hPrice hq hL n (E:=E) (F:=F) (X:=‖X s‖) hE₀ (norm_nonneg _) (norm_nonneg _) (he₀ s hs.1.le)
  have hAge : τ*s/τ=s := (div_eq_iff hτ.ne').2 (mul_comm _ _)
  have hc : c ≤ D*(W t+e s+(eta q L n)^2) := by
    simpa only [c,ActualCoarsePreliminaryMaximum.price,Tail,t,hAge,W,
      PresectionEntryDiscrepancy.size,P,F,X,E] using hPriceAt
  refine ⟨w,v,c,hw,hv,hSl s hs,?_⟩
  change ‖w‖+‖v‖+c ≤ (A+D)*W t+(A+D)*(e s+(eta q L n)^2)
  nlinarith only [hFineSum,hc]

end EulerLean.Patch.OriginalInheritedReceiverEstimate

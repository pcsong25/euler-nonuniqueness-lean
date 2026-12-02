import EulerLean.Patch.OriginalInheritedReceiverEstimate

/-! The original selected finite family and the inherited receiver
comparison at printed p. 55. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedInheritedReceiverEstimate
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CorrectedEnergyStatic CanonicalSpatialRescaling ClusterCorrectedTransport
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedCoarseSlopeC1
open HierarchyQuietSelectedLowerGraphSlopeC1 SelectedFineTriangularWeightedRemainderHelper
open ActivatedLargerObserverTailBounds PresectionDonorCoverage PresectionReceiverTail PresectionComparisonClock WeightedWienerSpace
open QuietHierarchyEulerParameterFamily (Parameters)
open HierarchyQuietSelectedAlignedMeanC1 HierarchyMatchedLowerGradientBoundC1
open scoped ENNReal Topology

/-- The scheduled comparison is on the actual histories throughout the
longer stopping interval. The shorter interval ends at the given
section time. Its material charts, disk graphs and inherited value
are available together on the same finite realization. -/
def StoppedEstimate (q L B δ rn ap K Cgeo CQ Λ J Cg τStar Cphase Cres C Csched tol : ℝ)
    (N : ℕ) {hq₀ : 1 < q} (p : Parameters q L B N) (u : ℝ → VortexState)
    (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)) : Prop :=
    ∀ (ψ : ℝ) (n : ℕ), n < N → ∀ T te : ℝ, 0 < T → T ≤ 1 → 0 ≤ te → te ≤ T →
    T ≤ Csched*(∑ j ∈ Finset.Icc n N, tau q L j*(1+ell q L j)) →
    te ≤ Csched*(∑ j ∈ Finset.Icc (n+1) N, tau q L j*(1+ell q L j)) →
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun w => canonicalVelocity (Ω 1 w))
    let Z := TransportedCanonicalReference.reference 1 (Ω 1)
    let core := fun k => SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (centers (μ 1 k))
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (fun _ z => Z z+(R L k:Plane)) w ≤ δ*R L k) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ n, CenteredChart.axesCLM (fun i => center (density (d q L k) 1 (μ 1 k i w))) ∈ SourceQuietChartClosure.sourceBox) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ n, core k w ≤ d q L k*rn) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ N, n < k → ∀ i j : Fin 4, j ≠ i → (ap/2)*d q L k ≤ ‖centers (μ 1 k) i w-centers (μ 1 k) j w‖) →
    (∀ w ∈ Icc (0:ℝ) T, ∀ k ≤ N, n < k → core k w ≤ d q L k*(ap/64)) →
    (∀ w ∈ Ioo (0:ℝ) te, (∑ i : Fin 4, variance (μ 1 n i w)) ≤ 8*CQ*(a q L n)^2) →
    (0 < te → CompactThrough q L Cgeo te (n+1) (μ 1)) →
    (0 < te → ∀ m, n+1 ≤ m → m+1 ≤ N → ThroughHorizon q L δ Cgeo K te N m (Ω 1) (μ 1)) →
    ∃ (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    let τ := tau q L n
    let S := te/τ
    let W := PresectionEntryDiscrepancy.size q L (1/4) Λ n μ Φ G
    let M := 7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))
    (∀ (j : Fin (n+1)) (h : Fin 2), PhaseWitnessData q L δ 0 (T/tau q L j) Cphase Cres j N (Ω h) (μ h) (Φ j h)) ∧
    (∀ j : Fin (n+1), ActualReceiverCenteredPaths.ChartRows q L T j μ (Φ j)) ∧
    ActualParameterJetsData q L T n N Ω μ Φ ∧ ClosedParameterData q L T n μ Φ ∧
    (∀ (j : Fin n) (i : Fin 4), DonorData (q:=q) (L:=L) (T:=T) (κ:=1/4) (Λ:=Λ) (J:=J) (R:=1/8)
      (M:=M) (C:=Cg) (τStar:=τStar) (by norm_num) (fun _=>N) strength μ j i (G j i)) ∧
    SelectedSharpFinePatchData q L rn T n N Ω μ ∧
    W 0=0 ∧ (∀ s ∈ Icc (0:ℝ) S, W (τ*s)/epsilon q L n ≤ C*Real.exp (C*s)*accumulated q L n s) ∧
    1 ≤ Real.exp (C*S) ∧ Real.exp (C*S) < 1+tol ∧ W te ≤ tol*epsilon q L n ∧
    |MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n)) 0| ≤ tol*epsilon q L n

/-- The cofinal construction's one comparison query supplies every
differential and graph premise of the physical entry estimate. -/
theorem of_original_family
    {q δ rn ap K Cgeo CQ Cf Ccentral Cshape Cqs CphaseLower Cqp Cy Cg CpMean
      Csh Cph Caction Cpatch Cs Cp Cc Clinear Cfine τStar : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32) (hap : 0 < ap)
    (hK : 16 ≤ K) (hGeo : 0 ≤ Cgeo) (hCQ : 1 ≤ CQ) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf)
    (hShape : 0 ≤ Cshape) (hqs : 0 ≤ Cqs) (hPhaseL : 0 ≤ CphaseLower) (hqp : 0 ≤ Cqp) (hy : 0 ≤ Cy)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) (hCg : 0 ≤ Cg)
    (hMean : 0 ≤ CpMean) (hSh : 0 ≤ Csh) (hPh : 0 ≤ Cph) (hAct : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch)
    (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc) (hCentral : 0 ≤ Ccentral) (hLinear : 0 ≤ Clinear)
    (hFineC : 0 ≤ Cfine) (hStar : 0 < τStar) :
    ∃ C ≥ (1:ℝ), ∀ {Csched tol : ℝ}, 0 ≤ Csched → 0 < tol → ∀ᶠ L : ℝ in atTop,
    ∀ {B ε η₀ Λ Cproj Ccompare J Cchart Cphase Cres Cquad Cscaled Cevt CpatchQ : ℝ} {N : ℕ} {hq₀ : 1 < q},
    ∀ (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT →
    SelectedAlignedFineSharpPatchCapability Cs Cp Cc Ccentral Cqs Cqp Cfine Csh Cph Caction Cshape q L B δ rn ap
      Cy CphaseLower Ccompare Cproj CpMean Cchart Cpatch Λ Cg τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ ε N p u eQ eT →
    StoppedEstimate q L B δ rn ap K Cgeo CQ Λ J Cg τStar Cphase Cres C Csched tol N p u eQ eT := by
  let M := 7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨C,hC,hRate⟩ := OriginalInheritedReceiverEstimate.on_stopped_charts hq hδ hδmax hrn hrnmax hap hK hGeo hCQ hf hJac
    hShape hqs hPhaseL hqp hy hStatic hM hCg hMean hSh hPh hAct hPatch hCs hCp hCc hCentral hLinear hFineC hStar
  refine ⟨C,hC,?_⟩
  intro Csched tol hSched htol
  filter_upwards [hRate hSched htol] with L hL
  intro B ε η₀ Λ Cproj Ccompare J Cchart Cphase Cres Cquad Cscaled Cevt CpatchQ N hq₀ degrees hNum p u eQ eT hQuiet hTag hMatch hCap
    ψ n hn T te hT₀ hT hte₀ hEnd hScheduleT hScheduleE
  dsimp only
  intro hMacro hBox hCore hGap hHigh hVar hAdj hDeep
  obtain ⟨Φ,G,hPhase,hRows,hGraph,hActC,hShapeG,hGSl,hJets,hClosed,hPaid,hSlope,hConfig,hSharp,hInitial,_⟩ :=
    SelectedPresectionOriginalRows.on_stopped_interval hn hStar.le p u eQ eT hQuiet hTag hMatch hCap ψ hT₀ hT
      hMacro hBox hCore hGap hHigh
  refine ⟨Φ,G,hPhase,hRows,hJets,hClosed,hGraph.1.1.1,hSharp,?_⟩
  rcases hte₀.eq_or_lt with hz | hte
  · subst te
    have hε := epsilon_pos (L_pos_of_log_eight_le hNum.1) q n
    have hPay := mul_nonneg htol.le hε.le
    have hComp := PresectionEntryDiscrepancy.inherited_component q L (1/4) Λ 0 n
      (fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ) Φ G
    rw [hInitial] at hComp
    refine ⟨hInitial,?_,?_,?_,hInitial.le.trans hPay,hComp.trans hPay⟩
    · intro s hs
      have hs₀ : s=0 := le_antisymm (by simpa only [zero_div] using hs.2) hs.1
      subst s
      simp only [mul_zero,hInitial,zero_div,accumulated,zero_pow (by decide : 2 ≠ 0),add_zero,le_refl]
    · simp
    · simpa using htol
  exact hL (by norm_num : (0:ℝ)<1/4) degrees hNum hn hT₀ hT hte₀ hEnd hScheduleT hScheduleE
    p u eQ eT hQuiet hTag hMatch ψ Φ G hPhase hRows hGraph hActC hShapeG hGSl hJets hClosed hPaid hSlope hConfig
    hMacro hBox hCore hGap hHigh hVar (hAdj hte) (hDeep hte)

end EulerLean.Patch.SelectedInheritedReceiverEstimate

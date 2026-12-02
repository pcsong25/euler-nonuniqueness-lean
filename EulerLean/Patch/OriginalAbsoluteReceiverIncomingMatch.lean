import EulerLean.Patch.OriginalAbsoluteReceiverBudget
import EulerLean.Patch.FixedPositiveReferenceArcC1

/-! Absolute crossing discrepancy against the DISTINCT incoming reference.
The original material top datum remains uOut throughout. The reference
angle zero is derived from the actual supplied incoming arc packet. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalAbsoluteReceiverIncomingMatch
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic TransportMoment
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open HierarchySourceCurrentWeightedDefectC1
open scoped ENNReal Topology

private theorem stateError_le_error {q L B C Csched t : ℝ} {n : ℕ}
    (ht : t ∈ Icc (0:ℝ) 1) (hH : 0 ≤ OriginalAbsoluteReceiverBudget.horizon q L Csched n) :
    SelectedTriggeredLevelErrorSmallHelper.stateError q L B
      (HierarchySourceActionIntegralC1.actionConstant (2*C))
      (HierarchySourceStableBoundC1.stableConstant (2*C))
      (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n t ≤ OriginalAbsoluteReceiverBudget.error q L B C Csched n := by
  let E := SelectedTriggeredLevelErrorSmallHelper.stateError q L B
    (HierarchySourceActionIntegralC1.actionConstant (2*C))
    (HierarchySourceStableBoundC1.stableConstant (2*C))
    (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n 1
  have hτ := (Scales.tau_pos q L n).le
  have hBase := (Real.rpow_pos_of_pos (Scales.h_pos L) (Scales.beta q)).le
  have hVariance := div_nonneg (sq_nonneg (Scales.eta q L n)) hτ
  have hWidth : 0 ≤ Scales.ReferenceBox.width q L n :=
    add_nonneg (mul_nonneg hτ hBase) (sq_nonneg _)
  have hMono : SelectedTriggeredLevelErrorSmallHelper.stateError q L B
      (HierarchySourceActionIntegralC1.actionConstant (2*C))
      (HierarchySourceStableBoundC1.stableConstant (2*C))
      (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n t ≤ E := by
    dsimp only [E,SelectedTriggeredLevelErrorSmallHelper.stateError]
    exact max_le_max (mul_le_mul_of_nonneg_left ht.2
      (mul_nonneg (abs_nonneg _) (add_nonneg hBase hVariance))) le_rfl
  have hE : 0 ≤ E := by
    apply le_trans _ (le_max_left _ _)
    positivity
  apply hMono.trans
  dsimp only [OriginalAbsoluteReceiverBudget.error]
  have hI : 0 ≤ (|HierarchySourceStableBoundC1.stableConstant (2*C)|+
      |HierarchySourceActionIntegralC1.actionConstant (2*C)| *OriginalAbsoluteReceiverBudget.horizon q L Csched n)*
        Scales.ReferenceBox.width q L n*OriginalAbsoluteReceiverBudget.horizon q L Csched n := by positivity
  change E ≤ 3*E+_
  linarith only [hE,hI]

theorem exists_constant :
    ∃ Cmatch : ℝ, 0 < Cmatch ∧ ∀
    {q L B δ rn C ε η T Csched : ℝ} (_hq : 3 ≤ q) (_hδ : 0 < δ) (_hδmax : δ ≤ 1/64)
    (_hrn : 0 < rn) (_hrnmax : rn ≤ 1/16) (_hC : 1 ≤ C) (_hT : 0 < T) (_hEnd : T ≤ 1)
    (degrees : Finset ℕ) (_hNumeric : QuietNumericalData q L B ε δ rn η (2*C) degrees)
    {N : ℕ} {hq0 : 1 < q}
    {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet : Parameters q L B N} {uOut : ℝ → VortexState}
    {eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (uOut 0) ψ)}
    (_hQuiet : QuietData q L B δ rn C N eQ pquiet)
    (_hTagT : TriggeredHierarchyEulerParameterFamily.TagData pquiet (uOut 0) eT)
    (_hLower : LowerMatchingData q L B N pquiet uOut eQ eT)
    (ψ : ℝ) (n : Fin (N+1)) (_hn : (n:ℕ) < N),
    let _τ := Scales.tau q L n
    let d := Scales.d q L n
    let μ := fun (h : Fin 2) => if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
      else TriggeredHierarchyFiniteTagDataC1.tag pquiet (uOut 0) eT ψ
    let μ0 := TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (uOut 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t => canonicalVelocity ((eT ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core := SourceSupportRadiusContinuity.rawRadius (μ0 n) F (centers (μ 1 n))
    (∀ t ∈ Icc (0:ℝ) T, ∀ k ≤ N, SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t => Z t+(Scales.R L k:Plane)) t ≤ δ*Scales.R L k) →
    (∀ t ∈ Icc (0:ℝ) T, axes q L n (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) T, core t ≤ d*(rn/2)) →
    (∀ t ∈ Icc (0:ℝ) T, (∑ i : Fin 4, variance (μ 1 n i t)) ≤ 8*C*(Scales.a q L n)^2) →
    ∃ Φ : ℝ → ℝ,
      (∀ t ∈ Icc (0:ℝ) T, axes q L n (μ 1) t=FullChartSmooth.inverseTuple
        ((action q L n (μ 1) t,unstable q L n (μ 1) t,stable q L n (μ 1) t),
          (Φ t,offset q L n (μ 1) t))) ∧
      ∀ t ∈ Icc (0:ℝ) T, ∀ hStar : ℝ, |hStar| ≤ 1/16 →
        unstable q L n (μ 1) t-unstable q L n (μ 0) t=hStar →
        ∀ (εref : ℝ) (uRef : ℝ → VortexState),
          FixedPositiveReferenceArcHelper.IncomingReferenceData hStar εref uRef →
        ‖(fun i : Fin 4 => center (density d 1 (μ 1 n i t))-
          Vortex.centroid (center (density d 1 (μ 1 n 0 t))) (center (density d 1 (μ 1 n 1 t)))
            (center (density d 1 (μ 1 n 2 t))) (center (density d 1 (μ 1 n 3 t))))-
          SourceArcCenteredReference.reference (Circle.exp (Φ t)) uRef 0‖ ≤
            Cmatch*OriginalAbsoluteReceiverBudget.error q L B C Csched n := by
  obtain ⟨Cmatch,hCmatch,hMatch⟩ := OriginalAbsoluteReceiverShape.exists_matching_constant
  refine ⟨Cmatch,hCmatch,?_⟩
  intro q L B δ rn C ε η T Csched hq hδ hδmax hrn hrnmax hC hT hEnd degrees hNumeric
    N hq0 eQ pquiet uOut eT hQuiet hTagT hLower ψ n hn
  dsimp only
  intro hMacro hBox hCore hVar
  obtain ⟨Φ,hΦ,hAt⟩ := hMatch hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacro hBox hCore hVar
  refine ⟨Φ,hΦ,?_⟩
  intro t ht hStar hStarBound hCross εref uRef hRef
  have hReference := SourceEntryMatching.reference_at_zero (θ := Φ t) hRef.1
  simp only [sub_zero] at hReference
  rw [hReference]
  have hH : 0 ≤ OriginalAbsoluteReceiverBudget.horizon q L Csched n := mul_nonneg (abs_nonneg _)
    (by linarith only [Scales.ell_nonneg hq hNumeric.1 n])
  exact (hAt t ht hStar hStarBound hCross).trans
    (mul_le_mul_of_nonneg_left (stateError_le_error ⟨ht.1,ht.2.trans hEnd⟩ hH) hCmatch.le)

end EulerLean.Patch.OriginalAbsoluteReceiverIncomingMatch

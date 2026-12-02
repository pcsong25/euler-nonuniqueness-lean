import EulerLean.Patch.OriginalReceiverSignedPrefix
import EulerLean.Patch.SelectedQuietExpandingRateC1
import EulerLean.Patch.HierarchyQuietSelectedCommonProjectionsC1
import EulerLean.Patch.HierarchyQuietSelectedStableRateC1

/-! The coefficient of the weight on printed pp. 52–57 uses the actual
two saddle shapes on the physical section clock. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalReceiverWeight
open Set Filter MeasureTheory Euler Vortex Scales SourceSaddleRateDifference
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedStableRateC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- On the stopped chart the continuous global observables equal both
actual saddle coordinates, for any real lift of the frame. -/
theorem state_eq {q L t : ℝ} {n : ℕ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ}
    (hBox : axes q L n μ t ∈ SourceQuietChartClosure.sourceBox) (φ : ℝ → ℝ) :
    ActualReceiverShapeBounds.state q L n μ t=(actualParameters q L μ n φ t).1 := by
  obtain ⟨hu,hv,_⟩ := SourceQuietChartPaths.coordinates hBox
  change (action q L n μ t,unstable q L n μ t,stable q L n μ t)=_
  exact Prod.ext rfl (Prod.ext hu hv)

/-- Fix the stable feedback multiplier before choosing a scale. The
section rate is the one computed from the two physical states; its
positive lower bound uses the given quiet selector and requires no
sign on the difference. -/
theorem on_charts : ∃ M > 0, ∀ {q : ℝ}, 3 ≤ q → ∀ B CQ c : ℝ, 0 ≤ c → ∀ᶠ L : ℝ in atTop,
    ∀ {δ rn T te S Cb : ℝ} {N n : ℕ} {hq₀ : 1 < q}, n ≤ N → T ≤ 1 → 0 ≤ te → 0 ≤ S →
    time te (tau q L n) S ≤ T →
    ∀ (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (p : Parameters q L B N) (μT : ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ),
    QuietData q L B δ rn CQ N eQ p →
    let μQ := QuietHierarchyInitialCarrier.tag eQ p
    let μ := fun h : Fin 2 => if h=0 then μQ else μT
    let f := time te (tau q L n)
    let P := fun (h : Fin 2) s => actualParameters q L (μ h) n (Φ (Fin.last n) h) (f s)
    let a := OriginalReceiverSignedPrefix.rate q L te n μT μQ
    (∀ t ∈ Icc (0:ℝ) T, axes q L n μT t ∈ SourceQuietChartClosure.sourceBox) →
    ClosedParameterData q L T n μ Φ →
    EqOn a (fun s => effectiveRate (P 1 s).1 (P 0 s).1) (Icc 0 S) ∧
    ContinuousOn a (Icc 0 S) ∧ IntegrableOn a (Icc 0 S) ∧
    (∀ s ∈ Icc (0:ℝ) S, lambda/2 ≤ a s ∧ a s ≤ M) ∧
    (QuietStableData q L (2*CQ) Cb N μQ → ∀ s ∈ Icc (0:ℝ) S,
      |(P 0 s).1.2.2| ≤ |HierarchySourceStableBoundC1.stableConstant (2*CQ)| * ReferenceBox.width q L n ∧
      c*|(P 0 s).1.2.2| ≤ 1/16) := by
  obtain ⟨_,_,M,hM,hBounds⟩ := StoppedReceiverEffectiveRate.on_box
  obtain ⟨Cb₀,_,hQuietRate⟩ := SelectedQuietExpandingRateHelper.exists_quiet_expanding_rate
  refine ⟨M,hM,?_⟩
  intro q hq B CQ c hc
  let V := |HierarchySourceStableBoundC1.stableConstant (2*CQ)|
  have hV : 0 ≤ V := abs_nonneg _
  obtain ⟨L₀,hL₀⟩ := hQuietRate hq B
  filter_upwards [eventually_ge_atTop L₀,ReferenceBox.eventually_all_small (B:=c*V) hq
    (mul_nonneg hc hV) (by norm_num : (0:ℝ)<1/16)] with L hL hVsmall
  intro δ rn T te S Cb N n hq₀ hn hT hte hS hEnd eQ p μT Φ hQuiet
  dsimp only
  intro hBox hClosed
  let μQ := QuietHierarchyInitialCarrier.tag eQ p
  let μ := fun h : Fin 2 => if h=0 then μQ else μT
  let f := time te (tau q L n)
  let P := fun (h : Fin 2) s => (actualParameters q L (μ h) n (Φ (Fin.last n) h) (f s)).1
  let aR := OriginalReceiverSignedPrefix.rate q L te n μT μQ
  let nf : Fin (N+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  have ht {s : ℝ} (hs : s ∈ Icc (0:ℝ) S) : f s ∈ Icc (0:ℝ) T :=
    ⟨add_nonneg hte (mul_nonneg (tau_pos q L n).le hs.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 (tau_pos q L n).le)).trans hEnd⟩
  have ht₁ {s : ℝ} (hs : s ∈ Icc (0:ℝ) S) : f s ∈ Icc (0:ℝ) 1 := ⟨(ht hs).1,(ht hs).2.trans hT⟩
  have hBoxes (h : Fin 2) {s : ℝ} (hs : s ∈ Icc (0:ℝ) S) : axes q L n (μ h) (f s) ∈ SourceQuietChartClosure.sourceBox := by
    fin_cases h
    · exact interior_subset (hQuiet.2.2.2.2.2.2.2.2.2.2 (f s) (ht₁ hs) nf).1
    · exact hBox _ (ht hs)
  have hEq : EqOn aR (fun s => effectiveRate (P 1 s) (P 0 s)) (Icc 0 S) := by
    intro s hs
    exact congrArg₂ effectiveRate (state_eq (hBoxes 1 hs) _) (state_eq (hBoxes 0 hs) _)
  have hCh (h : Fin 2) {s : ℝ} (hs : s ∈ Icc (0:ℝ) S) : P h s ∈ smallSaddleBox := by
    rw [show P h s=ActualReceiverShapeBounds.state q L n (μ h) (f s) from (state_eq (hBoxes h hs) _).symm]
    exact OriginalReceiverStoppedCharts.state_mem (hBoxes h hs)
  have hTime : Continuous f := continuous_const.add (continuous_const.mul continuous_id)
  have hCont (h : Fin 2) : ContinuousOn (P h) (Icc 0 S) := (((hClosed (Fin.last n)).1 h).2.fst).comp hTime.continuousOn (fun _ hs=>ht hs)
  have hPair := (hCont 1).prodMk (hCont 0)
  have hRateC : ContinuousOn aR (Icc 0 S) :=
    (continuousOn_effectiveRate.comp hPair (fun _ hs=>⟨hCh 1 hs,hCh 0 hs⟩)).congr hEq
  refine ⟨hEq,hRateC,hRateC.integrableOn_compact isCompact_Icc,?_,?_⟩
  · intro s hs
    change lambda/2 ≤ aR s ∧ aR s ≤ M
    rw [hEq hs]
    have hQ := ((hL₀ L hL).2 eQ p hQuiet).2 nf (f s) (ht₁ hs)
    exact ⟨hQ.2.2.2.2 _ (hCh 1 hs),(hBounds _ (hCh 1 hs) _ (hCh 0 hs)).1⟩
  · intro hStable s hs
    have hRaw : |(P 0 s).2.2| ≤ HierarchySourceStableBoundC1.stableConstant (2*CQ)*ReferenceBox.width q L n :=
      (hStable n hn (f s) (ht₁ hs)).1
    have hWidth : 0 ≤ ReferenceBox.width q L n :=
      add_nonneg (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
    have hPaid := hRaw.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hWidth)
    exact ⟨hPaid,(mul_le_mul_of_nonneg_left hPaid hc).trans ((mul_assoc _ _ _).ge.trans (hVsmall.2 n).le)⟩

end EulerLean.Patch.OriginalReceiverWeight

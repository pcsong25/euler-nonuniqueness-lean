import EulerLean.Patch.OriginalAbsoluteReceiverShape

/-! Literal integral-plus-supremum budget for the absolute shape in
Lemma5.7. Original physical zero, full native age and actual tags remain
fixed. A crossing is used only for the endpoint matching corollary. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalAbsoluteReceiverBudget
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic TransportMoment
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open HierarchySourceCurrentWeightedDefectC1
open scoped ENNReal Topology

def horizon (q L Csched : ℝ) (n : ℕ) : ℝ :=
  |Csched| *(1+Scales.ell q L n)

def error (q L B C Csched : ℝ) (n : ℕ) : ℝ :=
  3*SelectedTriggeredLevelErrorSmallHelper.stateError q L B
    (HierarchySourceActionIntegralC1.actionConstant (2*C))
    (HierarchySourceStableBoundC1.stableConstant (2*C))
    (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n 1+
  (|HierarchySourceStableBoundC1.stableConstant (2*C)|+
    |HierarchySourceActionIntegralC1.actionConstant (2*C)| *horizon q L Csched n)*
      Scales.ReferenceBox.width q L n*horizon q L Csched n

theorem exists_threshold {q tol : ℝ} (hq : 3 ≤ q) (htol : 0 < tol)
    (B C Cmatch Csched : ℝ) : ∃ L₀ : ℝ, Real.log 8 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      ∀ n : ℕ, 0 ≤ error q L B C Csched n ∧ error q L B C Csched n < tol ∧
        |Cmatch| *error q L B C Csched n < tol := by
  let D := 1+|Cmatch|
  have hD : 0 < D := by dsimp only [D]; positivity
  obtain ⟨La,_,hA⟩ := OriginalAbsoluteReceiverShape.exists_threshold hq
    (div_pos htol (mul_pos (by norm_num : (0:ℝ)<4) hD)) B C Cmatch |Csched|
  refine ⟨max (Real.log 8) La,le_max_left _ _,?_⟩
  intro L hL n
  have hL8 := (le_max_left _ _).trans hL
  have hAll := hA L ((le_max_right _ _).trans hL)
  have hPoint := hAll.1 n 1 ⟨zero_le_one,le_rfl⟩
  have hH : 0 ≤ horizon q L Csched n := mul_nonneg (abs_nonneg _)
    (by linarith only [Scales.ell_nonneg hq hL8 n])
  have hInt := hAll.2 n 0 (horizon q L Csched n) le_rfl hH
    (by simp only [zero_div,zero_add,horizon]; exact le_rfl) (horizon q L Csched n) ⟨hH,le_rfl⟩
  simp only [zero_div,zero_add] at hInt
  have hWidth : 0 ≤ Scales.ReferenceBox.width q L n :=
    add_nonneg (mul_nonneg (Scales.tau_pos q L n).le
      (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) (sq_nonneg _)
  have hState : 0 ≤ SelectedTriggeredLevelErrorSmallHelper.stateError q L B
      (HierarchySourceActionIntegralC1.actionConstant (2*C))
      (HierarchySourceStableBoundC1.stableConstant (2*C))
      (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n 1 := by
    apply le_trans _ (le_max_left _ _)
    have hb := (Real.rpow_pos_of_pos (Scales.h_pos L) (Scales.beta q)).le
    have htau := (Scales.tau_pos q L n).le
    positivity
  have hError : 0 ≤ error q L B C Csched n := by
    unfold error
    exact add_nonneg (mul_nonneg (by norm_num) hState)
      (mul_nonneg (mul_nonneg (add_nonneg (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) hH)) hWidth) hH)
  have hSmall : error q L B C Csched n < tol/D := by
    have heq : 4*(tol/(4*D))=tol/D := by field_simp
    dsimp only [error]
    rw [←heq]
    nlinarith only [hPoint.1,hInt]
  have hPaid : D*error q L B C Csched n < tol := by
    simpa only [mul_comm] using (lt_div_iff₀ hD).mp hSmall
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (abs_nonneg _)
  have hCm : |Cmatch| ≤ D := le_add_of_nonneg_left zero_le_one
  exact ⟨hError,(le_mul_of_one_le_left hError hD1).trans_lt hPaid,
    (mul_le_mul_of_nonneg_right hCm hError).trans_lt hPaid⟩

theorem on_original_history
    {q L B δ rn C ε η T Csched : ℝ} (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hrn : 0 < rn) (hrnmax : rn ≤ 1/16) (hC : 1 ≤ C) (hT : 0 < T) (hEnd : T ≤ 1)
    (degrees : Finset ℕ) (hNumeric : QuietNumericalData q L B ε δ rn η (2*C) degrees)
    {N : ℕ} {hq0 : 1 < q}
    {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet : Parameters q L B N} {u : ℝ → VortexState}
    {eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ)}
    (hQuiet : QuietData q L B δ rn C N eQ pquiet)
    (hTagT : TriggeredHierarchyEulerParameterFamily.TagData pquiet (u 0) eT)
    (hLower : LowerMatchingData q L B N pquiet u eQ eT)
    (ψ : ℝ) (n : Fin (N+1)) (hn : (n:ℕ) < N) :
    let τ := Scales.tau q L n
    let d := Scales.d q L n
    let μ := fun (h : Fin 2) => if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
      else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
    let μ0 := TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t => canonicalVelocity ((eT ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core := SourceSupportRadiusContinuity.rawRadius (μ0 n) F (centers (μ 1 n))
    (∀ t ∈ Icc (0:ℝ) T, ∀ k ≤ N, SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t => Z t+(Scales.R L k:Plane)) t ≤ δ*Scales.R L k) →
    (∀ t ∈ Icc (0:ℝ) T, axes q L n (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) T, core t ≤ d*(rn/2)) →
    (∀ t ∈ Icc (0:ℝ) T, (∑ i : Fin 4, variance (μ 1 n i t)) ≤ 8*C*(Scales.a q L n)^2) →
    ∀ tin S : ℝ, 0 ≤ tin → 0 ≤ S → tin+τ*S ≤ T →
      tin/τ+S ≤ horizon q L Csched n →
      let cost := fun s => |stable q L n (μ 1) (time tin τ s)|+
        |action q L n (μ 1) (time tin τ s)-1|+‖offset q L n (μ 1) (time tin τ s)‖
      IntervalIntegrable (fun s => |stable q L n (μ 1) (time tin τ s)|+
        |action q L n (μ 1) (time tin τ s)-1|) volume 0 S ∧
      BddAbove (cost '' Icc (0:ℝ) S) ∧
      (∫ s in 0..S, |stable q L n (μ 1) (time tin τ s)|+
        |action q L n (μ 1) (time tin τ s)-1|)+sSup (cost '' Icc (0:ℝ) S) ≤
          error q L B C Csched n := by
  dsimp only
  intro hMacro hBox hCore hVar tin S htin hS hEndS hClock
  let μ := fun (h : Fin 2) => if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
    else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
  let τ := Scales.tau q L n
  let w := Scales.ReferenceBox.width q L n
  let H := horizon q L Csched n
  let E := SelectedTriggeredLevelErrorSmallHelper.stateError q L B
    (HierarchySourceActionIntegralC1.actionConstant (2*C))
    (HierarchySourceStableBoundC1.stableConstant (2*C))
    (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n 1
  let cost := fun s => |stable q L n (μ 1) (time tin τ s)|+
    |action q L n (μ 1) (time tin τ s)-1|+‖offset q L n (μ 1) (time tin τ s)‖
  have hτ := Scales.tau_pos q L n
  have hw : 0 ≤ w := add_nonneg (mul_nonneg hτ.le
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) (sq_nonneg _)
  have hAge : 0 ≤ tin/τ+S := add_nonneg (div_nonneg htin hτ.le) hS
  have hH : 0 ≤ H := hAge.trans hClock
  have hSH : S ≤ H := (le_add_of_nonneg_left (div_nonneg htin hτ.le)).trans hClock
  have hData := OriginalAbsoluteReceiverShape.on_original_history hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacro hBox hCore hVar
  have hInt := hData.2.1 tin S htin hS hEndS
  have hPoint (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : cost s ≤ 3*E := by
    have ht : time tin τ s ∈ Icc (0:ℝ) T :=
      ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEndS⟩
    have hp := hData.1.2.2 (time tin τ s) ht
    have hBase : 0 ≤ Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ :=
      add_nonneg (Real.rpow_pos_of_pos (Scales.h_pos L) _).le (div_nonneg (sq_nonneg _) hτ.le)
    have hA : |action q L n (μ 1) (time tin τ s)-1| ≤
        |HierarchySourceActionIntegralC1.actionConstant (2*C)| *
          (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ) := by
      calc
        _ ≤ |HierarchySourceActionIntegralC1.actionConstant (2*C)| *w*(time tin τ s/τ) := hp.1
        _ = |HierarchySourceActionIntegralC1.actionConstant (2*C)| *
            (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*time tin τ s := by
          dsimp only [w,Scales.ReferenceBox.width,τ]
          field_simp [(Scales.tau_pos q L n).ne']
        _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hBase) (ht.2.trans hEnd)
    have hAE : |action q L n (μ 1) (time tin τ s)-1| ≤ E :=
      hA.trans (by dsimp only [E,SelectedTriggeredLevelErrorSmallHelper.stateError]; simpa only [mul_one] using le_max_left _ _)
    have hVE : |stable q L n (μ 1) (time tin τ s)| ≤ E :=
      hp.2.1.trans (by
        dsimp only [E,SelectedTriggeredLevelErrorSmallHelper.stateError]
        exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hXE : ‖offset q L n (μ 1) (time tin τ s)‖ ≤ E :=
      hp.2.2.2.trans (by
        dsimp only [E,SelectedTriggeredLevelErrorSmallHelper.stateError]
        exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    dsimp only [cost]
    linarith only [hAE,hVE,hXE]
  have hNonempty : (cost '' Icc (0:ℝ) S).Nonempty :=
    ⟨cost 0,0,⟨le_rfl,hS⟩,rfl⟩
  have hBdd : BddAbove (cost '' Icc (0:ℝ) S) :=
    ⟨3*E,by rintro _ ⟨s,hs,rfl⟩; exact hPoint s hs⟩
  have hSup : sSup (cost '' Icc (0:ℝ) S) ≤ 3*E :=
    csSup_le hNonempty (by rintro _ ⟨s,hs,rfl⟩; exact hPoint s hs)
  have hBudget :
      (|HierarchySourceStableBoundC1.stableConstant (2*C)|+
        |HierarchySourceActionIntegralC1.actionConstant (2*C)| *(tin/τ+S))*w*S ≤
      (|HierarchySourceStableBoundC1.stableConstant (2*C)|+
        |HierarchySourceActionIntegralC1.actionConstant (2*C)| *H)*w*H := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hClock (abs_nonneg _))) hw
    · exact hSH
    · exact hS
    · exact mul_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hH)) hw
  refine ⟨hInt.1,hBdd,?_⟩
  have hi := (hInt.2 S ⟨hS,le_rfl⟩).trans hBudget
  change _ ≤ 3*E+_ 
  linarith only [hi,hSup]


private theorem stateError_le_error {q L B C Csched t : ℝ} {n : ℕ}
    (ht : t ∈ Icc (0:ℝ) 1) (hH : 0 ≤ horizon q L Csched n) :
    SelectedTriggeredLevelErrorSmallHelper.stateError q L B
      (HierarchySourceActionIntegralC1.actionConstant (2*C))
      (HierarchySourceStableBoundC1.stableConstant (2*C))
      (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n t ≤ error q L B C Csched n := by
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
  dsimp only [error]
  have hI : 0 ≤ (|HierarchySourceStableBoundC1.stableConstant (2*C)|+
      |HierarchySourceActionIntegralC1.actionConstant (2*C)| *horizon q L Csched n)*
        Scales.ReferenceBox.width q L n*horizon q L Csched n := by positivity
  change E ≤ 3*E+_
  linarith only [hE,hI]

theorem exists_endpoint_constant :
    ∃ Cmatch : ℝ, 0 < Cmatch ∧ ∀
    {q L B δ rn C ε η T Csched : ℝ} (_hq : 3 ≤ q) (_hδ : 0 < δ) (_hδmax : δ ≤ 1/64)
    (_hrn : 0 < rn) (_hrnmax : rn ≤ 1/16) (_hC : 1 ≤ C) (_hT : 0 < T) (_hEnd : T ≤ 1)
    (degrees : Finset ℕ) (_hNumeric : QuietNumericalData q L B ε δ rn η (2*C) degrees)
    {N : ℕ} {hq0 : 1 < q}
    {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet : Parameters q L B N} {u : ℝ → VortexState}
    {eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ)}
    (_hQuiet : QuietData q L B δ rn C N eQ pquiet)
    (_hTagT : TriggeredHierarchyEulerParameterFamily.TagData pquiet (u 0) eT)
    (_hLower : LowerMatchingData q L B N pquiet u eQ eT)
    (ψ : ℝ) (n : Fin (N+1)) (_hn : (n:ℕ) < N),
    let _τ := Scales.tau q L n
    let d := Scales.d q L n
    let μ := fun (h : Fin 2) => if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
      else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
    let μ0 := TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) ψ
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
        ∀ θref : ℝ, u 0=Reconstruction.fromSaddle 1 hStar 0 θref →
        ‖(fun i : Fin 4 => center (density d 1 (μ 1 n i t))-
          Vortex.centroid (center (density d 1 (μ 1 n 0 t))) (center (density d 1 (μ 1 n 1 t)))
            (center (density d 1 (μ 1 n 2 t))) (center (density d 1 (μ 1 n 3 t))))-
          SourceArcCenteredReference.reference (Circle.exp (Φ t-θref)) u 0‖ ≤
            Cmatch*error q L B C Csched n := by
  obtain ⟨Cmatch,hCmatch,hMatch⟩ := OriginalAbsoluteReceiverShape.exists_matching_constant
  refine ⟨Cmatch,hCmatch,?_⟩
  intro q L B δ rn C ε η T Csched hq hδ hδmax hrn hrnmax hC hT hEnd degrees hNumeric
    N hq0 eQ pquiet u eT hQuiet hTagT hLower ψ n hn
  dsimp only
  intro hMacro hBox hCore hVar
  obtain ⟨Φ,hΦ,hAt⟩ := hMatch hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacro hBox hCore hVar
  refine ⟨Φ,hΦ,?_⟩
  intro t ht hStar hStarBound hCross θref hOrbit
  rw [SourceEntryMatching.reference_at_zero hOrbit]
  have hH : 0 ≤ horizon q L Csched n := mul_nonneg (abs_nonneg _)
    (by linarith only [Scales.ell_nonneg hq hNumeric.1 n])
  exact (hAt t ht hStar hStarBound hCross).trans
    (mul_le_mul_of_nonneg_left (stateError_le_error ⟨ht.1,ht.2.trans hEnd⟩ hH) hCmatch.le)

end EulerLean.Patch.OriginalAbsoluteReceiverBudget

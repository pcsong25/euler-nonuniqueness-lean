import EulerLean.Patch.ActualCoarseLateMaximum

/-! Actual late coarse maximum on a later-only prefix. The SAME original
histories/charts/graph stay on T; variance and tail are queried only after te. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualCoarseUnweightedPrefix
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedScaledPhaseC1 ActualCoarsePreliminaryMaximum ActualCoarseLateMaximum
open scoped ENNReal Topology

private theorem physical_to_observed {f : ℝ → ℝ} {tin τ s B : ℝ} (hτ : 0 < τ)
    (hD : ∀ ε > 0, ∀ᶠ v : ℝ in 𝓝[>] 0,
      (f (time tin τ s+v)-f (time tin τ s))/v ≤ B/τ+ε) :
    ∀ ε > 0, ∀ᶠ v : ℝ in 𝓝[>] 0,
      (f (time tin τ (s+v))-f (time tin τ s))/v ≤ B+ε := by
  have hShift : Tendsto (fun v : ℝ => τ*v) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc : Tendsto (fun v : ℝ => τ*v) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (τ*0)) :=
        (continuous_const.mul continuous_id).continuousWithinAt.tendsto
      simpa only [mul_zero] using hc
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact mul_pos hτ hv
  intro ε hε
  filter_upwards [hShift.eventually (hD (ε/τ) (div_pos hε hτ)),self_mem_nhdsWithin] with v hv hv0
  change 0 < v at hv0
  have hTime : time tin τ (s+v)=time tin τ s+τ*v := by unfold time; ring
  have hNew := mul_le_mul_of_nonneg_left hv hτ.le
  calc
    _ = τ*((f (time tin τ s+τ*v)-f (time tin τ s))/(τ*v)) := by
      rw [hTime]
      field_simp
    _ ≤ τ*(B/τ+ε/τ) := hNew
    _ = B+ε := by field_simp

private theorem maximum_eq {q L κ Λ : ℝ} (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (n : ℕ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → WeightedWienerSpace.Space ℤ) (t : ℝ) :
    ((Finset.univ.sup (fun ki : Label n => Real.toNNReal (component q L κ Λ μ n Φ G ki t)) : NNReal) : ℝ)=
      coordinateMaximum q L κ Λ μ n Φ G t := by
  classical
  let f := fun ki : Label n => Real.toNNReal (component q L κ Λ μ n Φ G ki t)
  let row := fun j : Fin n => max
    (Real.toNNReal ‖HierarchyAlignedPositions.alignedCenterDifference L (fun h m i => center (μ h m i t)) n j‖)
    (max (Real.toNNReal ‖actualParameters q L (μ 1) j (Φ j.castSucc 1) t-
        actualParameters q L (μ 0) j (Φ j.castSucc 0) t‖)
      (Finset.univ.sup (fun i : Fin 4 => Real.toNNReal (ActualCoarseGraphPayment.graph q L κ Λ G j i t))))
  have hEq : Finset.univ.sup f=Finset.univ.sup row := by
    apply le_antisymm
    · apply Finset.sup_le
      intro ki _
      obtain ⟨j,lab⟩ := ki
      have hr : row j ≤ Finset.univ.sup row := Finset.le_sup (Finset.mem_univ j)
      rcases lab with u|lab
      · exact (le_max_left _ _).trans hr
      · rcases lab with u|i
        · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hr
        · exact ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)).trans
            ((le_max_right _ _).trans hr)
    · apply Finset.sup_le
      intro j _
      apply max_le
      · exact Finset.le_sup (f:=f) (Finset.mem_univ ((j,Sum.inl ()) : Label n))
      · apply max_le
        · exact Finset.le_sup (f:=f) (Finset.mem_univ ((j,Sum.inr (Sum.inl ())) : Label n))
        · apply Finset.sup_le
          intro i _
          exact Finset.le_sup (f:=f) (Finset.mem_univ ((j,Sum.inr (Sum.inr i)) : Label n))
  exact congrArg (fun x : NNReal => (x:ℝ)) hEq

private theorem prices_nonneg {q L M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
    Cfine Cv Cevt Cgraph σ Cgap E F Xi Tail : ℝ} (n : ℕ)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hMean : 0 ≤ CpMean)
    (hCsh : 0 ≤ Csh) (hCph : 0 ≤ Cph) (hAction : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch)
    (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc) (hCentral : 0 ≤ Ccentral)
    (hQShape : 0 ≤ CqShape) (hQPhase : 0 ≤ CqPhase) (hLinear : 0 ≤ Clinear)
    (hFine : 0 ≤ Cfine) (hCv : 0 ≤ Cv) (hCevt : 0 ≤ Cevt) (hGraph : 0 ≤ Cgraph) (hσ : 0 < σ) (hGap : 0 ≤ Cgap)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hXi : 0 ≤ Xi) (hTail : 0 ≤ Tail) :
    0 ≤ ActualCoarseAlignedCenterSharpPayment.price q L M C Cy CpMean Cfine Cv Cc Cevt Cgap n (n-1) E F Xi Tail ∧
    0 ≤ ActualCoarseCombinedPayment.rowPrice q L M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
      Cfine Cv n (n-1) E F Tail ∧
    0 ≤ ActualCoarseGraphPayment.price q L Cgraph Cy σ Cc Cv n E F Tail := by
  have hRatio := (div_pos (tau_pos q L n) (tau_pos q L (n-1))).le
  have hA := mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le (beta q))
  have hp := (positionRatio_pos q L n).le
  have hAbs : 0 ≤ ActualCoarsePatchFeedback.absoluteConstant := by
    unfold ActualCoarsePatchFeedback.absoluteConstant HierarchyCentroidAverage.hessianConstant
    positivity
  refine ⟨?_,?_,?_⟩
  · unfold ActualCoarseAlignedCenterSharpPayment.price ActualCoarseAlignedCenterPreliminaryPayment.feedback
    positivity
  · unfold ActualCoarseCombinedPayment.rowPrice ActualCoarseCombinedPayment.rowFeedback
      ActualCoarsePatchFeedback.feedbackCoefficient
    positivity
  · unfold ActualCoarseGraphPayment.price ActualCoarseGraphPayment.feedback
    positivity

/-- Genuine local Euler/centroid/chart/graph rows yield every closed observed prefix. -/
theorem on_prefix
    {q L T te S κ Λ τStar cGap M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
      Cfine Cv Cevt Cgraph σ Cphase Ccompare : ℝ} {n N : ℕ}
    (hcGap : 0 < cGap) (hT : T ≤ 1) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hMean : 0 ≤ CpMean)
    (hCsh : 0 ≤ Csh) (hCph : 0 ≤ Cph) (hAction : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch)
    (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc) (hCentral : 0 ≤ Ccentral)
    (hQShape : 0 ≤ CqShape) (hQPhase : 0 ≤ CqPhase) (hLinear : 0 ≤ Clinear)
    (hFineC : 0 ≤ Cfine) (hCv : 0 ≤ Cv) (hCevt : 0 ≤ Cevt) (hCgraph : 0 ≤ Cgraph) (hσ : 0 < σ) (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : time te (tau q L n) S ≤ T)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → WeightedWienerSpace.Space ℤ)
    (hAligned : HierarchyMatchedLowerAlignedCenterC1.AlignedCenterData cGap q L T κ Λ ((1/2:ℝ)/4)
      M C (1/2) τStar CpMean (fun _=>N) ConfigurationField.strength μ n G)
    (hActual : ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hPaid : HierarchyQuietSelectedCoarseComparisonC1.PaidFullGradientCoordinateData q L T κ Λ τStar Cy Cfine (fun _=>N) μ n Φ G)
    (hnN : n ≤ N) (hQuiet : QuietOffsetGrowthData q L Cevt N (μ 0))
    (hSlope : HierarchyQuietSelectedCoarseSlopeC1.CurrentGradientPaidSlopeData Cs Cp Cc Ccentral CqShape CqPhase Clinear
      Cfine Csh Cph Caction Cpatch Cy M C q L T κ Λ τStar n N Ω μ Φ G)
    (hGraph : HierarchyQuietSelectedLowerGraphSlopeC1.GraphSlopeData q L T κ Λ σ τStar Cgraph Cy (fun _=>N) μ n Φ G)
    (hFine : HierarchyQuietSelectedCoarseSlopeC1.FineConfigurationData Cc q L T n μ Φ)
    (hClosed : HierarchyQuietSelectedCommonProjectionsC1.ClosedParameterData q L T n μ Φ)
    (hE : ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc (0:ℝ) T))
    (hEta : ∀ j : Fin n, eta q L j ≤ 1) (hClock : ∀ j : Fin n, T/tau q L j ≤ τStar)
    (hBox : ∀ t ∈ Ioo (0:ℝ) T, ∀ (j : Fin (n+1)) h,
      (actualParameters q L (μ h) j (Φ j h) t).1 ∈ smallSaddleBox)
    (hOff : ∀ t ∈ Ioo (0:ℝ) T, ∀ (j : Fin (n+1)) h,
      ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖ ≤ 1/16)
    (hAxes : ∀ t ∈ Ioo (0:ℝ) T, ∀ (j : Fin (n+1)) h,
      CenteredChart.axesCLM (fun i => center (CanonicalSpatialRescaling.density (d q L j) 1 (μ h j i t)))=
      FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t))
    (hVar : ∀ s ∈ Ioo (0:ℝ) S, ∀ h : Fin 2,
      (∑ i : Fin 4, variance (μ h n i (time te (tau q L n) s))) ≤ 8*Cv*(a q L n)^2)
    (hPos : ∀ s ∈ Ioo (0:ℝ) S, ∀ h j, j ≤ N → ∀ i,
      ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ h j i (time te (tau q L n) s) x)
    (Tail : ℝ → ℝ) (hTailC : ContinuousOn Tail (Icc (0:ℝ) S))
    (hTail0 : ∀ s ∈ Ioo (0:ℝ) S, 0 ≤ Tail s)
    (hTail : ∀ s ∈ Ioo (0:ℝ) S,
      ActualCoarseAlignedCenterPreliminaryPayment.tail q L (time te (tau q L n) s) (fun _=>N) n μ 16 96 ≤ Tail s) :
    let Gap := HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
    let f := time te (tau q L n)
    let E := fun s => coordinateMaximum q L κ Λ μ n Φ G (f s)
    let P := fun s => ActualCoarseLateMaximum.price q L M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
      Cfine Cv Cevt Cgraph σ Gap n (E s)
      ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (f s)-
        actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (f s)‖
      ‖(positionRatio q L n)⁻¹ • ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (f s)).2.2-
        (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (f s)).2.2)‖ (Tail s)
    ContinuousOn E (Icc (0:ℝ) S) ∧ ContinuousOn P (Icc (0:ℝ) S) ∧
    (∀ s ∈ Ioo (0:ℝ) S, ∀ ε > 0, ∀ᶠ v : ℝ in 𝓝[>] 0,
      (E (s+v)-E s)/v ≤ P s+ε) ∧
    ∀ a ∈ Icc (0:ℝ) S, ∀ b ∈ Icc a S,
      IntervalIntegrable P volume a b ∧ E b ≤ E a+∫ z in a..b, P z := by
  dsimp only
  let Gap := HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
  let f := time te (tau q L n)
  let E := fun s => coordinateMaximum q L κ Λ μ n Φ G (f s)
  let F := fun s => ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (f s)-
    actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (f s)‖
  let Xi := fun s => ‖(positionRatio q L n)⁻¹ • ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (f s)).2.2-
    (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (f s)).2.2)‖
  let P := fun s => ActualCoarseLateMaximum.price q L M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
    Cfine Cv Cevt Cgraph σ Gap n (E s) (F s) (Xi s) (Tail s)
  have hτ : 0 < tau q L n := tau_pos q L n
  have hMap : MapsTo f (Icc (0:ℝ) S) (Icc 0 T) := by
    intro s hs
    refine ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),?_⟩
    by_cases hz : s=0
    · subst s
      simpa only [f,time,mul_zero,add_zero] using
        ((le_add_of_nonneg_right (mul_nonneg hτ.le hS) : te ≤ te+tau q L n*S).trans hEnd)
    · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd
  have hTimeC : Continuous f := by
    change Continuous (fun z : ℝ => te+tau q L n*z)
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hEC : ContinuousOn E (Icc (0:ℝ) S) := hE.comp hTimeC.continuousOn hMap
  have hFC : ContinuousOn F (Icc (0:ℝ) S) :=
    (hClosed (Fin.last n)).2.2.1.norm.comp hTimeC.continuousOn hMap
  have hXiC : ContinuousOn Xi (Icc (0:ℝ) S) :=
    (((hClosed (Fin.last n)).2.2.1.snd.snd).const_smul ((positionRatio q L n)⁻¹)).norm.comp hTimeC.continuousOn hMap
  have hPC : ContinuousOn P (Icc (0:ℝ) S) := by
    dsimp only [P,ActualCoarseLateMaximum.price,ActualCoarseAlignedCenterSharpPayment.price,ActualCoarseCombinedPayment.rowPrice,
      ActualCoarseGraphPayment.price]
    fun_prop
  have hGap : 0 ≤ Gap := by unfold Gap HierarchyCentroidAverage.hessianConstant;positivity
  have hCenterFb : 0 ≤ ActualCoarseAlignedCenterPreliminaryPayment.feedback M C Cy CpMean := by
    unfold ActualCoarseAlignedCenterPreliminaryPayment.feedback;positivity
  have hChartFb : 0 ≤ ActualCoarseCombinedPayment.rowFeedback M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral
      CqShape CqPhase Clinear := by
    have hAbs : 0 ≤ ActualCoarsePatchFeedback.absoluteConstant := by
      unfold ActualCoarsePatchFeedback.absoluteConstant HierarchyCentroidAverage.hessianConstant;positivity
    unfold ActualCoarseCombinedPayment.rowFeedback ActualCoarsePatchFeedback.feedbackCoefficient;positivity
  have hRate (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) :
      ∀ ε > 0, ∀ᶠ v : ℝ in 𝓝[>] 0, (E (s+v)-E s)/v ≤ P s+ε := by
    let t := f s
    have htT : t ∈ Ioo (0:ℝ) T :=
      ⟨add_pos_of_nonneg_of_pos hte (mul_pos hτ hs.1),
        (add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hs.2 hτ)).trans_le hEnd⟩
    let Cen := fun j => ActualCoarseAlignedCenterSharpPayment.price q L M C Cy CpMean Cfine Cv Cc Cevt Gap n j
      (E s) (F s) (Xi s) (Tail s)
    let Ch := fun j => ActualCoarseCombinedPayment.rowPrice q L M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape
      CqPhase Clinear Cfine Cv n j (E s) (F s) (Tail s)
    let Gr := ActualCoarseGraphPayment.price q L Cgraph Cy σ Cc Cv n (E s) (F s) (Tail s)
    have hE0 : 0 ≤ E s := by unfold E coordinateMaximum;positivity
    obtain ⟨hCn,hCh,hGr⟩ := prices_nonneg (q:=q) (L:=L) n hM hC hCy hMean hCsh hCph hAction hPatch hCs hCp hCc
      hCentral hQShape hQPhase hLinear hFineC hCv hCevt hCgraph hσ hGap hE0
      (show 0 ≤ F s from norm_nonneg _) (show 0 ≤ Xi s from norm_nonneg _) (hTail0 s hs)
    have hPrice : P s=Cen (n-1)+Ch (n-1)+Gr := rfl
    have hP0 : 0 ≤ P s := by rw [hPrice];exact add_nonneg (add_nonneg hCn hCh) hGr
    have hNow : ∀ j : Fin n, t/tau q L j ≤ τStar := fun j =>
      (div_le_div_of_nonneg_right htT.2.le (tau_pos q L j).le).trans (hClock j)
    have hRatio (j : Fin n) : tau q L n/tau q L j ≤ tau q L n/tau q L (n-1) :=
      div_le_div_of_nonneg_left hτ.le (tau_pos q L (n-1))
        (HierarchyNeutralTailClock.tau_le hq (L_pos_of_log_eight_le hL).le (Nat.le_pred_of_lt j.isLt))
    have hCenLe (j : Fin n) : Cen j ≤ P s := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRatio j) hCenterFb) hE0
      have hMono : Cen j ≤ Cen (n-1) := by
        dsimp only [Cen,ActualCoarseAlignedCenterSharpPayment.price];nlinarith only [hh]
      rw [hPrice]
      exact hMono.trans (by linarith only [hCh,hGr])
    have hChLe (j : Fin n) : Ch j ≤ P s := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRatio j) hChartFb) hE0
      have hMono : Ch j ≤ Ch (n-1) := by
        dsimp only [Ch,ActualCoarseCombinedPayment.rowPrice];nlinarith only [hh]
      rw [hPrice]
      exact hMono.trans (by linarith only [hCn,hGr])
    have hGrLe : Gr ≤ P s := by rw [hPrice];linarith only [hCn,hCh]
    have hTailChart : ActivatedLargerObserverTailBounds.tailWeight q L t N n (μ 0)+
        ActivatedLargerObserverTailBounds.tailWeight q L t N n (μ 1) ≤ Tail s := by
      simpa only [ActualCoarseAlignedCenterPreliminaryPayment.tail,Fin.sum_univ_two,
        ActivatedLargerObserverTailBounds.tailWeight] using hTail s hs
    have hRows (ki : Label n) (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ v : ℝ in 𝓝[>] 0,
          (component q L κ Λ μ n Φ G ki (f (s+v))-component q L κ Λ μ n Φ G ki (f s))/v ≤ P s+ε := by
      obtain ⟨j,lab⟩ := ki
      rcases lab with u|lab
      · have hCenter := ActualCoarseAlignedCenterSharpPayment.at_time hcGap hT hq hL hScale hCy hM hC hMean
          hCevt hFineC hCc hCv hEta (fun _=>N) μ Φ G hAligned hActual hPaid hnN hQuiet hFine j t htT hNow
          (hBox t htT j.castSucc) (hOff t htT j.castSucc) (hAxes t htT j.castSucc)
          (hBox t htT (Fin.last n)) (hOff t htT (Fin.last n)) (hAxes t htT (Fin.last n))
          (hVar s hs) (hPos s hs) (hTail s hs)
        let r := fun z => HierarchyAlignedPositions.alignedCenterDifference L
          (fun h m i => center (μ h m i z)) n j
        have hAff : HasDerivAt f (tau q L n) s := by
          change HasDerivAt (fun z : ℝ => te+tau q L n*z) (tau q L n) s
          simpa only [id_eq,mul_one] using ((hasDerivAt_id s).const_mul (tau q L n)).const_add te
        have hAt : HasDerivAt r (deriv r t) (f s) := hCenter.2.2.2.1
        have hJet : HasDerivAt (fun z => r (f z)) (tau q L n • deriv r t) s :=
          hAt.scomp s hAff
        have hBound : ‖tau q L n • deriv r t‖ ≤ P s := by
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos hτ]
          exact hCenter.2.2.2.2.trans (hCenLe j)
        simpa only [component,Sum.elim_inl,r] using InteriorRightSlopeIntegral.norm_slope hJet hBound hε
      · rcases lab with u|i
        · have hChart := ActualCoarseTailBoundPayment.at_time hM hC hCy hCsh hCph hAction hPatch hCs hCp hCc hCentral
            hQShape hQPhase hLinear hFineC hCv (hTail0 s hs) Ω μ Φ G hSlope hFine j htT hNow (hEta j)
            (hVar s hs) hTailChart te s (rfl : time te (tau q L n) s=t)
          filter_upwards [hChart.2 ε hε] with v hv
          have hh : (component q L κ Λ μ n Φ G (j,Sum.inr (Sum.inl u)) (f (s+v))-
              component q L κ Λ μ n Φ G (j,Sum.inr (Sum.inl u)) (f s))/v ≤ Ch j+ε := hv.le
          exact hh.trans (add_le_add (hChLe j) le_rfl)
        · have hD : ∀ δ > 0, ∀ᶠ v : ℝ in 𝓝[>] 0,
              (component q L κ Λ μ n Φ G (j,Sum.inr (Sum.inr i)) (time te (tau q L n) s+v)-
                component q L κ Λ μ n Φ G (j,Sum.inr (Sum.inr i)) (time te (tau q L n) s))/v ≤ Gr/tau q L n+δ := by
            intro δ hδ
            filter_upwards [ActualCoarseGraphPayment.at_time hq hL hσ hCgraph hCy (fun _=>N) μ Φ G hGraph hFine hClock t htT
              (hVar s hs) (hTail s hs) j i (tau q L n*δ) (mul_pos hτ hδ)] with v hv
            have hv' : tau q L n*((component q L κ Λ μ n Φ G (j,Sum.inr (Sum.inr i)) (time te (tau q L n) s+v)-
                component q L κ Λ μ n Φ G (j,Sum.inr (Sum.inr i)) (time te (tau q L n) s))/v) ≤ Gr+tau q L n*δ := by
              simpa only [component,Sum.elim_inr,mul_div_assoc,Gr,E,F,t,f] using hv
            calc
              _ ≤ (Gr+tau q L n*δ)/tau q L n := (le_div_iff₀ hτ).mpr (by nlinarith only [hv'])
              _ = Gr/tau q L n+δ := by field_simp
          filter_upwards [physical_to_observed hτ hD ε hε] with v hv
          exact hv.trans (add_le_add hGrLe le_rfl)
    have hMax := FinitePositiveMaximumDini.common_bound
      (fun ki : Label n => fun z => component q L κ Λ μ n Φ G ki (f z)) s (P s) hP0 hRows
    simpa only [maximum_eq] using hMax
  refine ⟨hEC,hPC,hRate,?_⟩
  intro a ha b hb
  have hSub : Icc a b ⊆ Icc (0:ℝ) S := Icc_subset_Icc ha.1 hb.2
  have hRC := hPC.mono hSub
  refine ⟨hRC.intervalIntegrable_of_Icc hb.1,?_⟩
  exact InteriorRightSlopeIntegral.bound hb.1 (hEC.mono hSub) hRC
    (fun z hz => hRate z ⟨ha.1.trans_lt hz.1,hz.2.trans_le hb.2⟩) b ⟨hb.1,le_rfl⟩

/-- Fixed literal cubic fine coefficient; no scale/index is involved. -/
def configurationCoefficient (C Cfine Cc Cevt Cs Cp Caction Cpatch Cgraph : ℝ) : ℝ :=
  64*C*Cfine+(1064+256*Cevt)*Cc+
    (4*Cc*(16*(Cs+Cp)+64)+256*(Caction+Cpatch+2)*C*Cfine)+64*Cgraph*Cc

def varianceCoefficient (C Cgap Cs Cp Caction Cpatch Cgraph : ℝ) : ℝ :=
  22528*C+16*Cgap+7680+16*(1408*(Cs+Cp)+5632)+90112*(Caction+Cpatch+2)*C+22528*Cgraph

def tailCoefficient (C Cs Cp Caction Cpatch Cgraph : ℝ) : ℝ :=
  (C+1)+(Cs+Cp+4+4*(Caction+Cpatch+2)*C)+Cgraph

/-- Exact expansion of the already proved price. It retains p_n^3 and p_n^2. -/
theorem price_eq (q L M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
    Cfine Cv Cevt Cgraph σ Cgap : ℝ) (n : ℕ) (E F Xi Tail : ℝ) :
    ActualCoarseLateMaximum.price q L M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
      Cfine Cv Cevt Cgraph σ Cgap n E F Xi Tail=
    ActualCoarsePreliminaryMaximum.feedback M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase
        Clinear Cgraph σ*(tau q L n/tau q L (n-1)+tau q L n*h L^beta q)*E+
      configurationCoefficient C Cfine Cc Cevt Cs Cp Caction Cpatch Cgraph*(positionRatio q L n)^3*F+
      8*(positionRatio q L n)^2*Xi+
      varianceCoefficient C Cgap Cs Cp Caction Cpatch Cgraph*Cv*(eta q L n)^2+
      tailCoefficient C Cs Cp Caction Cpatch Cgraph*Tail := by
  dsimp only [ActualCoarseLateMaximum.price,ActualCoarseAlignedCenterSharpPayment.price,
    ActualCoarseCombinedPayment.rowPrice,ActualCoarseGraphPayment.price,ActualCoarsePreliminaryMaximum.feedback,
    configurationCoefficient,varianceCoefficient,tailCoefficient]
  ring

/-- Ordinary actual-coordinate caps also bound the complete fine chart norm. -/
theorem parameter_norm_of_caps {D : FullChartSmooth.Parameters} {p Xi U Y P : ℝ}
    (hp : 0 < p) (hXi : ‖p⁻¹ • D.2.2‖ ≤ Xi) (hU : |D.1.2.1| ≤ U)
    (hY : |D.1.1|+|D.1.2.2| ≤ Y) (hP : |D.2.1| ≤ P) :
    ‖D‖ ≤ U+Y+P+p*Xi := by
  have hOff : ‖D.2.2‖ ≤ p*Xi := by
    have h := mul_le_mul_of_nonneg_left hXi hp.le
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] using h
  have hNorm : ‖D‖ ≤ |D.1.1|+|D.1.2.1|+|D.1.2.2|+|D.2.1|+‖D.2.2‖ := by
    simp only [Prod.norm_def,Real.norm_eq_abs]
    refine max_le (max_le ?_ (max_le ?_ ?_)) (max_le ?_ ?_)
    all_goals linarith only [abs_nonneg D.1.1,abs_nonneg D.1.2.1,abs_nonneg D.1.2.2,
      abs_nonneg D.2.1,norm_nonneg D.2.2]
  linarith only [hNorm,hOff,hU,hY,hP]

/-- Apply to the actual on_prefix output after price_eq. All caps and
original-age tail bounds are ordinary working quantities. No new dynamics
or comparison certificate is supplied to an ordinary Euler constructor. -/
theorem from_caps {E F Xi Tail : ℝ → ℝ} {S s₀ b c p v K e : ℝ}
    (m : ℕ) (hS : 0 ≤ S) (hs₀ : 0 ≤ s₀) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hK : 0 ≤ K) (he : 0 ≤ e)
    (hEC : ContinuousOn E (Icc (0:ℝ) S)) (ECap FCap XiCap : NNReal) :
    let P := fun s => b*E s+c*p^3*F s+8*p^2*Xi s+v+K*Tail s
    ContinuousOn P (Icc (0:ℝ) S) →
    (∀ s ∈ Icc (0:ℝ) S,E s ≤ E 0+∫ z in 0..s,P z) →
    (∀ s ∈ Ioo (0:ℝ) S,E s ≤ ECap ∧ F s ≤ FCap ∧ Xi s ≤ XiCap) →
    (∀ s ∈ Ioo (0:ℝ) S,Tail s ≤ e*(1+s₀+s)^m) →
    let M := b*ECap+c*p^3*FCap+8*p^2*XiCap+v
    (∀ s ∈ Icc (0:ℝ) S,E s ≤ E 0+s*M+K*e*s*(1+s₀+s)^m) ∧
    ∃ u ∈ Icc (0:ℝ) S,(∀ s ∈ Icc (0:ℝ) S,E s ≤ E u) ∧
      E u ≤ E 0+S*M+K*e*(1+s₀)^m*(1+S)^(m+1) := by
  dsimp only
  intro hPC hRows hCaps hTail
  let P := fun s => b*E s+c*p^3*F s+8*p^2*Xi s+v+K*Tail s
  let M := b*ECap+c*p^3*FCap+8*p^2*XiCap+v
  have hM : 0 ≤ M := by dsimp only [M];positivity
  have hKe : 0 ≤ K*e := mul_nonneg hK he
  have hPrice (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) : P s ≤ M+K*e*(1+s₀+s)^m := by
    obtain ⟨hE,hF,hXi⟩ := hCaps s hs
    have h₁ := mul_le_mul_of_nonneg_left hE hb
    have h₂ := mul_le_mul_of_nonneg_left hF (mul_nonneg hc (pow_nonneg hp 3))
    have h₃ := mul_le_mul_of_nonneg_left hXi (by positivity : 0 ≤ 8*p^2)
    have h₄ := mul_le_mul_of_nonneg_left (hTail s hs) hK
    dsimp only [P,M]
    nlinarith only [h₁,h₂,h₃,h₄]
  have hAll (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) :
      E s ≤ E 0+s*M+K*e*s*(1+s₀+s)^m := by
    have hPI : IntervalIntegrable P volume 0 s :=
      (hPC.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
    have hDom : ∀ᵐ z ∂((volume:Measure ℝ).restrict (Icc 0 s)),P z ≤ M+K*e*(1+s₀+s)^m := by
      rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      have hPow : (1+s₀+z)^m ≤ (1+s₀+s)^m :=
        pow_le_pow_left₀ (by linarith only [hs₀,hz.1]) (by linarith only [hz.2]) m
      exact (hPrice z ⟨hz.1,hz.2.trans_le hs.2⟩).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPow hKe))
    have hCompare := intervalIntegral.integral_mono_ae_restrict hs.1 hPI
      (intervalIntegrable_const (c:=M+K*e*(1+s₀+s)^m)) hDom
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hCompare
    have hRow := hRows s hs
    change E s ≤ E 0+∫ z in 0..s,P z at hRow
    nlinarith only [hRow,hCompare]
  refine ⟨hAll,?_⟩
  obtain ⟨u,hu,hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS) hEC
  refine ⟨u,hu,hMax,?_⟩
  have hPow : (1+s₀+u)^m ≤ (1+s₀)^m*(1+S)^m := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by linarith only [hs₀,hu.1]) (by nlinarith only [hu.2,mul_nonneg hs₀ hS]) m
  have hPoly := mul_le_mul (hu.2.trans (by linarith only [] : S ≤ 1+S)) hPow
    (pow_nonneg (by linarith only [hs₀,hu.1] : 0 ≤ 1+s₀+u) m) (by linarith only [hS] : 0 ≤ 1+S)
  have hPoly' : u*(1+s₀+u)^m ≤ (1+s₀)^m*(1+S)^(m+1) :=
    hPoly.trans_eq (by rw [pow_succ];ring)
  have hTerm := mul_le_mul_of_nonneg_left hPoly' hKe
  have hMono := mul_le_mul_of_nonneg_right hu.2 hM
  nlinarith only [hAll u hu,hTerm,hMono]

end EulerLean.Patch.ActualCoarseUnweightedPrefix

import EulerLean.Patch.ActualCoarseAlignedCenterSharpPayment
import EulerLean.Patch.ActualCoarsePreliminaryMaximum

/-! The sharp late coarser maximum on the SAME histories, charts and original clock.
Cubic configuration and quadratic scaled impulse remain distinct. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualCoarseLateMaximum
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedScaledPhaseC1 ActualCoarsePreliminaryMaximum
open scoped ENNReal Topology

private theorem observed_to_physical {f : ℝ → ℝ} {tin τ s B : ℝ} (hτ : 0 < τ)
    (hD : ∀ ε > 0, ∀ᶠ v : ℝ in 𝓝[>] 0,
      (f (time tin τ (s+v))-f (time tin τ s))/v ≤ B+ε) :
    ∀ ε > 0, ∀ᶠ v : ℝ in 𝓝[>] 0,
      (f (time tin τ s+v)-f (time tin τ s))/v ≤ B/τ+ε := by
  have hShift : Tendsto (fun v : ℝ => v/τ) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc : Tendsto (fun v : ℝ => v/τ) (𝓝[Ioi (0:ℝ)] 0) (𝓝 ((0:ℝ)/τ)) :=
        (continuous_id.div_const τ).continuousWithinAt.tendsto
      simpa only [zero_div] using hc
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact div_pos hv hτ
  intro ε hε
  filter_upwards [hShift.eventually (hD (τ*ε) (mul_pos hτ hε)),self_mem_nhdsWithin] with v hv hv0
  change 0 < v at hv0
  have hTime : time tin τ (s+v/τ)=time tin τ s+v := by
    unfold time
    field_simp
    ring
  rw [hTime] at hv
  have hDen : (f (time tin τ s+v)-f (time tin τ s))/(v/τ)=
      τ*((f (time tin τ s+v)-f (time tin τ s))/v) := by
    field_simp
  have hh : τ*((f (time tin τ s+v)-f (time tin τ s))/v) ≤ B+τ*ε := by rwa [←hDen]
  calc
    _ ≤ (B+τ*ε)/τ := (le_div_iff₀ hτ).mpr (by nlinarith only [hh])
    _ = B/τ+ε := by field_simp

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


/-- Fixed coefficients and literal source powers, before every cutoff.
The fine configuration is cubic; the scaled impulse remains quadratic. -/
def price (q L M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
    Cfine Cv Cevt Cgraph σ Cgap : ℝ) (n : ℕ) (E F Xi Tail : ℝ) : ℝ :=
  ActualCoarseAlignedCenterSharpPayment.price q L M C Cy CpMean Cfine Cv Cc Cevt Cgap n (n-1) E F Xi Tail+
  ActualCoarseCombinedPayment.rowPrice q L M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
    Cfine Cv n (n-1) E F Tail+
  ActualCoarseGraphPayment.price q L Cgraph Cy σ Cc Cv n E F Tail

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


/-- All three genuine rows close the LITERAL coarse coordinate maximum.
The sharp p_n^3 configuration price and separate p_n^2 impulse remain visible.
The SAME supplied Phi/G is used in every packet and every finite maximum. -/
theorem integral_row
    {q L T H κ Λ τStar cGap M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
      Cfine Cv Cevt Cgraph σ Cphase Ccompare : ℝ} {n N : ℕ}
    (hcGap : 0 < cGap) (hT : T ≤ 1) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hMean : 0 ≤ CpMean)
    (hCsh : 0 ≤ Csh) (hCph : 0 ≤ Cph) (hAction : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch)
    (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc) (hCentral : 0 ≤ Ccentral)
    (hQShape : 0 ≤ CqShape) (hQPhase : 0 ≤ CqPhase) (hLinear : 0 ≤ Clinear)
    (hFineC : 0 ≤ Cfine) (hCv : 0 ≤ Cv) (hCevt : 0 ≤ Cevt) (hCgraph : 0 ≤ Cgraph) (hσ : 0 < σ) (hH : H ≤ T)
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
    (hVar : ∀ t ∈ Ioo (0:ℝ) H, ∀ h : Fin 2,
      (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2)
    (hPos : ∀ t ∈ Ioo (0:ℝ) H, ∀ h j, j ≤ N → ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ h j i t x)
    (Tail : ℝ → ℝ) (hTailC : ContinuousOn Tail (Icc (0:ℝ) H))
    (hTail0 : ∀ t ∈ Ioo (0:ℝ) H, 0 ≤ Tail t)
    (hTail : ∀ t ∈ Ioo (0:ℝ) H,
      ActualCoarseAlignedCenterPreliminaryPayment.tail q L t (fun _=>N) n μ 16 96 ≤ Tail t) :
    let Gap := HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
    let P := fun t => price q L M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
      Cfine Cv Cevt Cgraph σ Gap n (coordinateMaximum q L κ Λ μ n Φ G t)
      ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
        actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
      ‖(positionRatio q L n)⁻¹ • ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t).2.2-
        (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t).2.2)‖ (Tail t)
    ContinuousOn P (Icc (0:ℝ) H) ∧
    (∀ s ∈ Ioo (0:ℝ) (H/tau q L n), ∀ ε > 0, ∀ᶠ v : ℝ in 𝓝[>] 0,
      (coordinateMaximum q L κ Λ μ n Φ G (tau q L n*(s+v))-
        coordinateMaximum q L κ Λ μ n Φ G (tau q L n*s))/v ≤ P (tau q L n*s)+ε) ∧
    (∀ a ∈ Icc (0:ℝ) H, ∀ b ∈ Icc a H,
      IntervalIntegrable (fun t => P t/tau q L n) volume a b ∧
      coordinateMaximum q L κ Λ μ n Φ G b ≤ coordinateMaximum q L κ Λ μ n Φ G a+
        ∫ t in a..b, P t/tau q L n) ∧
    ∀ a ∈ Icc (0:ℝ) (H/tau q L n), ∀ b ∈ Icc a (H/tau q L n),
      IntervalIntegrable (fun s => P (tau q L n*s)) volume a b ∧
      coordinateMaximum q L κ Λ μ n Φ G (tau q L n*b) ≤
        coordinateMaximum q L κ Λ μ n Φ G (tau q L n*a)+
          ∫ s in a..b, P (tau q L n*s) := by
  dsimp only
  let Gap := HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
  let F := fun t => ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
    actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
  let Xi := fun t => ‖(positionRatio q L n)⁻¹ • ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t).2.2-
    (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t).2.2)‖
  let E := coordinateMaximum q L κ Λ μ n Φ G
  let P := fun t => price q L M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
    Cfine Cv Cevt Cgraph σ Gap n (E t) (F t) (Xi t) (Tail t)
  have hGap : 0 ≤ Gap := by unfold Gap HierarchyCentroidAverage.hessianConstant; positivity
  have hSubHT : Icc (0:ℝ) H ⊆ Icc 0 T := Icc_subset_Icc le_rfl hH
  have hEC : ContinuousOn E (Icc (0:ℝ) H) := hE.mono hSubHT
  have hFC : ContinuousOn F (Icc (0:ℝ) H) := (hClosed (Fin.last n)).2.2.1.norm.mono hSubHT
  have hXiC : ContinuousOn Xi (Icc (0:ℝ) H) := by
    exact (((hClosed (Fin.last n)).2.2.1.snd.snd).const_smul ((positionRatio q L n)⁻¹)).norm.mono hSubHT
  have hPC : ContinuousOn P (Icc (0:ℝ) H) := by
    dsimp only [P,price,ActualCoarseAlignedCenterSharpPayment.price,ActualCoarseCombinedPayment.rowPrice,
      ActualCoarseGraphPayment.price]
    fun_prop
  have hτ : 0 < tau q L n := tau_pos q L n
  have hCenterFb : 0 ≤ ActualCoarseAlignedCenterPreliminaryPayment.feedback M C Cy CpMean := by
    unfold ActualCoarseAlignedCenterPreliminaryPayment.feedback
    positivity
  have hChartFb : 0 ≤ ActualCoarseCombinedPayment.rowFeedback M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral
      CqShape CqPhase Clinear := by
    have hAbs : 0 ≤ ActualCoarsePatchFeedback.absoluteConstant := by
      unfold ActualCoarsePatchFeedback.absoluteConstant HierarchyCentroidAverage.hessianConstant
      positivity
    unfold ActualCoarseCombinedPayment.rowFeedback ActualCoarsePatchFeedback.feedbackCoefficient
    positivity
  have hRate (t : ℝ) (ht : t ∈ Ioo (0:ℝ) H) :
      ∀ ε > 0, ∀ᶠ v : ℝ in 𝓝[>] 0, (E (t+v)-E t)/v ≤ P t/tau q L n+ε := by
    have htT : t ∈ Ioo (0:ℝ) T := ⟨ht.1,ht.2.trans_le hH⟩
    let Cen := fun j => ActualCoarseAlignedCenterSharpPayment.price q L M C Cy CpMean Cfine Cv Cc Cevt Gap n j
      (E t) (F t) (Xi t) (Tail t)
    let Ch := fun j => ActualCoarseCombinedPayment.rowPrice q L M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape
      CqPhase Clinear Cfine Cv n j (E t) (F t) (Tail t)
    let Gr := ActualCoarseGraphPayment.price q L Cgraph Cy σ Cc Cv n (E t) (F t) (Tail t)
    have hE0 : 0 ≤ E t := by unfold E coordinateMaximum; positivity
    obtain ⟨hCn,hCh,hGr⟩ := prices_nonneg (q:=q) (L:=L) n hM hC hCy hMean hCsh hCph hAction hPatch hCs hCp hCc
      hCentral hQShape hQPhase hLinear hFineC hCv hCevt hCgraph hσ hGap hE0
      (show 0 ≤ F t from norm_nonneg _) (show 0 ≤ Xi t from norm_nonneg _) (hTail0 t ht)
    have hPrice : P t=Cen (n-1)+Ch (n-1)+Gr := rfl
    have hP0 : 0 ≤ P t := by rw [hPrice]; exact add_nonneg (add_nonneg hCn hCh) hGr
    have hNow : ∀ j : Fin n, t/tau q L j ≤ τStar := fun j =>
      (div_le_div_of_nonneg_right htT.2.le (tau_pos q L j).le).trans (hClock j)
    have hRatio (j : Fin n) : tau q L n/tau q L j ≤ tau q L n/tau q L (n-1) :=
      div_le_div_of_nonneg_left hτ.le (tau_pos q L (n-1))
        (HierarchyNeutralTailClock.tau_le hq (L_pos_of_log_eight_le hL).le (Nat.le_pred_of_lt j.isLt))
    have hCenLe (j : Fin n) : Cen j ≤ P t := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRatio j) hCenterFb) hE0
      have hMono : Cen j ≤ Cen (n-1) := by
        dsimp only [Cen,ActualCoarseAlignedCenterSharpPayment.price]
        nlinarith only [hh]
      rw [hPrice]
      exact hMono.trans (by linarith only [hCh,hGr])
    have hChLe (j : Fin n) : Ch j ≤ P t := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRatio j) hChartFb) hE0
      have hMono : Ch j ≤ Ch (n-1) := by
        dsimp only [Ch,ActualCoarseCombinedPayment.rowPrice]
        nlinarith only [hh]
      rw [hPrice]
      exact hMono.trans (by linarith only [hCn,hGr])
    have hGrLe : Gr ≤ P t := by rw [hPrice]; linarith only [hCn,hCh]
    have hTime : time 0 (tau q L n) (t/tau q L n)=t := by unfold time; field_simp; ring
    have hTailChart : ActivatedLargerObserverTailBounds.tailWeight q L t N n (μ 0)+
        ActivatedLargerObserverTailBounds.tailWeight q L t N n (μ 1) ≤ Tail t := by
      simpa only [ActualCoarseAlignedCenterPreliminaryPayment.tail,Fin.sum_univ_two,
        ActivatedLargerObserverTailBounds.tailWeight] using hTail t ht
    have hRows (ki : Label n) (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ v : ℝ in 𝓝[>] 0,
          (component q L κ Λ μ n Φ G ki (t+v)-component q L κ Λ μ n Φ G ki t)/v ≤ P t/tau q L n+ε := by
      obtain ⟨j,lab⟩ := ki
      rcases lab with u|lab
      · have hCenter := ActualCoarseAlignedCenterSharpPayment.at_time hcGap hT hq hL hScale hCy hM hC hMean
          hCevt hFineC hCc hCv hEta (fun _=>N) μ Φ G hAligned hActual hPaid hnN hQuiet hFine j t htT hNow
          (hBox t htT j.castSucc) (hOff t htT j.castSucc) (hAxes t htT j.castSucc)
          (hBox t htT (Fin.last n)) (hOff t htT (Fin.last n)) (hAxes t htT (Fin.last n))
          (hVar t ht) (hPos t ht) (hTail t ht)
        let r := fun z => HierarchyAlignedPositions.alignedCenterDifference L
          (fun h m i => center (μ h m i z)) n j
        have hBound : ‖deriv r t‖ ≤ Cen j/tau q L n :=
          (le_div_iff₀ hτ).mpr (by simpa only [mul_comm] using hCenter.2.2.2.2)
        have hShift : HasDerivAt (fun v => r (t+v)) (deriv r t) 0 := by
          have hAt : HasDerivAt r (deriv r t) (t+id (0:ℝ)) := by
            simpa only [id_eq,add_zero] using hCenter.2.2.2.1
          simpa only [Function.comp_def,id_eq,add_zero,one_smul] using
            hAt.scomp 0 ((hasDerivAt_id (0:ℝ)).const_add t)
        have hSlope := hShift.hasDerivWithinAt.limsup_slope_norm_le (s:=Ioi (0:ℝ))
          (hBound.trans_lt (lt_add_of_pos_right _ hε))
        filter_upwards [hSlope,self_mem_nhdsWithin] with v hv hv0
        change 0<v at hv0
        have hNative : (component q L κ Λ μ n Φ G (j,Sum.inl u) (t+v)-
            component q L κ Λ μ n Φ G (j,Sum.inl u) t)/v < Cen j/tau q L n+ε := by
          rw [div_eq_mul_inv,mul_comm]
          simpa only [component,Sum.elim_inl,r,sub_zero,add_zero,Real.norm_eq_abs,abs_of_pos hv0] using hv
        exact hNative.le.trans (add_le_add (div_le_div_of_nonneg_right (hCenLe j) hτ.le) le_rfl)
      · rcases lab with u|i
        · have hChart := ActualCoarseTailBoundPayment.at_time hM hC hCy hCsh hCph hAction hPatch hCs hCp hCc hCentral
            hQShape hQPhase hLinear hFineC hCv (hTail0 t ht) Ω μ Φ G hSlope hFine j htT hNow (hEta j)
            (hVar t ht) hTailChart 0 (t/tau q L n) hTime
          have hNative : ∀ δ > 0, ∀ᶠ v : ℝ in 𝓝[>] 0,
              (component q L κ Λ μ n Φ G (j,Sum.inr (Sum.inl u)) (time 0 (tau q L n) (t/tau q L n+v))-
                component q L κ Λ μ n Φ G (j,Sum.inr (Sum.inl u)) (time 0 (tau q L n) (t/tau q L n)))/v ≤ Ch j+δ := by
            intro δ hδ
            filter_upwards [hChart.2 δ hδ] with v hv
            exact hv.le
          filter_upwards [observed_to_physical hτ hNative ε hε] with v hv
          rw [hTime] at hv
          exact hv.trans (add_le_add (div_le_div_of_nonneg_right (hChLe j) hτ.le) le_rfl)
        · filter_upwards [ActualCoarseGraphPayment.at_time hq hL hσ hCgraph hCy (fun _=>N) μ Φ G hGraph hFine hClock t htT
            (hVar t ht) (hTail t ht) j i (tau q L n*ε) (mul_pos hτ hε)] with v hv
          have hv' : tau q L n*((component q L κ Λ μ n Φ G (j,Sum.inr (Sum.inr i)) (t+v)-
              component q L κ Λ μ n Φ G (j,Sum.inr (Sum.inr i)) t)/v) ≤ Gr+tau q L n*ε := by
            simpa only [component,Sum.elim_inr,mul_div_assoc,Gr,E,F] using hv
          have hPaid : (component q L κ Λ μ n Φ G (j,Sum.inr (Sum.inr i)) (t+v)-
              component q L κ Λ μ n Φ G (j,Sum.inr (Sum.inr i)) t)/v ≤ Gr/tau q L n+ε := by
            calc
              _ ≤ (Gr+tau q L n*ε)/tau q L n := (le_div_iff₀ hτ).mpr (by nlinarith only [hv'])
              _ = Gr/tau q L n+ε := by field_simp
          exact hPaid.trans (add_le_add (div_le_div_of_nonneg_right hGrLe hτ.le) le_rfl)
    have hMax := FinitePositiveMaximumDini.common_bound
      (fun ki : Label n => component q L κ Λ μ n Φ G ki) t (P t/tau q L n) (div_nonneg hP0 hτ.le) hRows
    simpa only [maximum_eq] using hMax
  have hObserved : ∀ s ∈ Ioo (0:ℝ) (H/tau q L n), ∀ ε > 0, ∀ᶠ v : ℝ in 𝓝[>] 0,
      (E (tau q L n*(s+v))-E (tau q L n*s))/v ≤ P (tau q L n*s)+ε := by
    intro s hs
    have ht : tau q L n*s ∈ Ioo (0:ℝ) H :=
      ⟨mul_pos hτ hs.1,by simpa only [mul_comm] using (lt_div_iff₀ hτ).mp hs.2⟩
    have hD : ∀ ε > 0, ∀ᶠ v : ℝ in 𝓝[>] 0,
        (E (time 0 (tau q L n) s+v)-E (time 0 (tau q L n) s))/v ≤ P (tau q L n*s)/tau q L n+ε := by
      simpa only [time,zero_add] using hRate (tau q L n*s) ht
    simpa only [time,zero_add] using physical_to_observed hτ hD
  refine ⟨hPC,hObserved,?_,?_⟩
  · intro a ha b hb
    have hSub : Icc a b ⊆ Icc (0:ℝ) H := Icc_subset_Icc ha.1 hb.2
    have hRC := (hPC.div_const (tau q L n)).mono hSub
    refine ⟨hRC.intervalIntegrable_of_Icc hb.1,?_⟩
    exact InteriorRightSlopeIntegral.bound hb.1 (hEC.mono hSub) hRC
      (fun t ht => hRate t ⟨ha.1.trans_lt ht.1,ht.2.trans_le hb.2⟩) b ⟨hb.1,le_rfl⟩
  · intro a ha b hb
    have hImage : ∀ u ∈ Icc a b, tau q L n*u ∈ Icc (0:ℝ) H := by
      intro u hu
      refine ⟨mul_nonneg hτ.le (ha.1.trans hu.1),?_⟩
      simpa only [mul_comm] using (le_div_iff₀ hτ).mp (hu.2.trans hb.2)
    have hScaleC : Continuous (fun u : ℝ => tau q L n*u) := continuous_const.mul continuous_id
    have hNC : ContinuousOn (fun u => E (tau q L n*u)) (Icc a b) :=
      hEC.comp hScaleC.continuousOn hImage
    have hNPC : ContinuousOn (fun u => P (tau q L n*u)) (Icc a b) :=
      hPC.comp hScaleC.continuousOn hImage
    refine ⟨hNPC.intervalIntegrable_of_Icc hb.1,?_⟩
    exact InteriorRightSlopeIntegral.bound hb.1 hNC hNPC
      (fun u hu => hObserved u ⟨ha.1.trans_lt hu.1,hu.2.trans_le hb.2⟩) b ⟨hb.1,le_rfl⟩

end EulerLean.Patch.ActualCoarseLateMaximum

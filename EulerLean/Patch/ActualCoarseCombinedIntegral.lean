import EulerLean.Patch.ActualCoarseTailBoundPayment

/-! Integrate the genuine full coarse chart row in the original receiver
clock. The price is proved integrable before comparing the true Euler/chart
rate integrals; closed endpoints require no temporal jet. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualCoarseCombinedIntegral
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCommonLowerJetsC1
open ActualCoarseParameterDifferenceIntegral
open scoped ENNReal Topology

/-- The literal maximum continuity is the output of122, not a desired
comparison estimate. All numerical tails and variance working guards remain
explicit, and entry time is retained in the resulting original-clock row. -/
theorem integral_row {q L T κ Λ τStar te S M C Cy Csh Cph Caction Cpatch Cs Cp Cc
    Ccentral CqShape CqPhase Clinear Cfine Cv : ℝ} {n N : ℕ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hCsh : 0 ≤ Csh) (hCph : 0 ≤ Cph)
    (hAction : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch) (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc)
    (hCentral : 0 ≤ Ccentral) (hQShape : 0 ≤ CqShape) (hQPhase : 0 ≤ CqPhase) (hLinear : 0 ≤ Clinear)
    (hFineC : 0 ≤ Cfine) (hCv : 0 ≤ Cv)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → WeightedWienerSpace.Space ℤ)
    (hClosed : ClosedParameterData q L T n μ Φ)
    (hJets : ActualParameterJetsData q L T n N Ω μ Φ)
    (hSlope : HierarchyQuietSelectedCoarseSlopeC1.CurrentGradientPaidSlopeData Cs Cp Cc Ccentral CqShape CqPhase
      Clinear Cfine Csh Cph Caction Cpatch Cy M C q L T κ Λ τStar n N Ω μ Φ G)
    (hFine : HierarchyQuietSelectedCoarseSlopeC1.FineConfigurationData Cc q L T n μ Φ)
    (hE : ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc (0:ℝ) T))
    (Tail : ℝ → ℝ) (hTailC : ContinuousOn Tail (Icc (0:ℝ) T))
    (hTail0 : ∀ t ∈ Ioo (0:ℝ) T, 0 ≤ Tail t)
    (hBound : ∀ t ∈ Ioo (0:ℝ) T,
      ActivatedLargerObserverTailBounds.tailWeight q L t N n (μ 0)+
        ActivatedLargerObserverTailBounds.tailWeight q L t N n (μ 1) ≤ Tail t)
    (hClock : ∀ t ∈ Ioo (0:ℝ) T, ∀ k : Fin n, t/tau q L k ≤ τStar)
    (hVar : ∀ t ∈ Ioo (0:ℝ) T, ∀ h : Fin 2,
      (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2)
    (j : Fin n) (hEta : eta q L j ≤ 1) (hte : 0 ≤ te) (hS : 0 ≤ S)
    (hEnd : time te (tau q L n) S ≤ T) :
    let D := difference q L μ j (Φ j.castSucc)
    let Price := fun z => ActualCoarseCombinedPayment.rowPrice q L M C Cy Csh Cph Caction Cpatch Cs Cp Cc
      Ccentral CqShape CqPhase Clinear Cfine Cv n j
      (coordinateMaximum q L κ Λ μ n Φ G (time te (tau q L n) z))
      ‖difference q L μ n (Φ (Fin.last n)) (time te (tau q L n) z)‖ (Tail (time te (tau q L n) z))
    ContinuousOn Price (Icc (0:ℝ) S) ∧
    ∀ U ∈ Icc (0:ℝ) S, IntervalIntegrable Price volume 0 U ∧
      ‖D (time te (tau q L n) U)‖ ≤ ‖D te‖+∫ z in 0..U, Price z := by
  dsimp only
  let τ := tau q L n
  let E := fun z => coordinateMaximum q L κ Λ μ n Φ G (time te τ z)
  let F := fun z => ‖difference q L μ n (Φ (Fin.last n)) (time te τ z)‖
  let Price := fun z => ActualCoarseCombinedPayment.rowPrice q L M C Cy Csh Cph Caction Cpatch Cs Cp Cc
    Ccentral CqShape CqPhase Clinear Cfine Cv n j (E z) (F z) (Tail (time te τ z))
  have hτ : 0 < τ := tau_pos q L n
  have hT : 0 ≤ T := (add_nonneg hte (mul_nonneg hτ.le hS)).trans hEnd
  have hMap : MapsTo (time te τ) (Icc (0:ℝ) S) (Icc 0 T) := by
    intro z hz
    exact ⟨add_nonneg hte (mul_nonneg hτ.le hz.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.2 hτ.le)).trans hEnd⟩
  have hTimeC : Continuous (time te τ) := by unfold time; fun_prop
  have hEC : ContinuousOn E (Icc (0:ℝ) S) := hE.comp hTimeC.continuousOn hMap
  have hFC : ContinuousOn F (Icc (0:ℝ) S) :=
    (hClosed (Fin.last n)).2.2.1.norm.comp hTimeC.continuousOn hMap
  have hTC : ContinuousOn (fun z => Tail (time te τ z)) (Icc (0:ℝ) S) :=
    hTailC.comp hTimeC.continuousOn hMap
  have hPriceC : ContinuousOn Price (Icc (0:ℝ) S) := by
    dsimp only [Price,ActualCoarseCombinedPayment.rowPrice]
    fun_prop
  refine ⟨hPriceC,?_⟩
  intro U hU
  have hPI : IntervalIntegrable Price volume 0 U :=
    (hPriceC.mono (Icc_subset_Icc le_rfl hU.2)).intervalIntegrable_of_Icc hU.1
  obtain ⟨hRI,_,hRow⟩ := common_clock_row hT hClosed hJets j.castSucc hte hS hEnd U hU
  have hDom : ∀ᵐ z ∂((volume : Measure ℝ).restrict (Icc 0 U)),
      ‖rate q L μ n j (Φ j.castSucc) (time te τ z)‖ ≤ Price z := by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have ht : time te τ z ∈ Ioo (0:ℝ) T :=
      ⟨hte.trans_lt (lt_add_of_pos_right te (mul_pos hτ hz.1)),
        (add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hz.2 hτ)).trans_le
          ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hU.2 hτ.le)).trans hEnd)⟩
    have hD := (ActualCoarseTailBoundPayment.at_time hM hC hCy hCsh hCph hAction hPatch hCs hCp hCc hCentral
      hQShape hQPhase hLinear hFineC hCv (hTail0 _ ht) Ω μ Φ G hSlope hFine j ht (hClock _ ht)
      hEta (hVar _ ht) (hBound _ ht) te z rfl).1
    have hRJ := (observed_jet (tin:=te) (s:=z) hJets j.castSucc ht).deriv
    change deriv (fun w => difference q L μ j (Φ j.castSucc) (time te τ w)) z=
      rate q L μ n j (Φ j.castSucc) (time te τ z) at hRJ
    change ‖deriv (fun w => difference q L μ j (Φ j.castSucc) (time te τ w)) z‖ ≤ Price z at hD
    rw [hRJ] at hD
    exact hD
  have hCompare := intervalIntegral.integral_mono_ae_restrict hU.1 hRI.norm hPI hDom
  exact ⟨hPI,hRow.trans (add_le_add le_rfl hCompare)⟩

end EulerLean.Patch.ActualCoarseCombinedIntegral

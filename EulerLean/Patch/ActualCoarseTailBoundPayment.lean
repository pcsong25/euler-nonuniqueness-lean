import EulerLean.Patch.ActualCoarseCombinedPayment

/-! The actual coarse chart payment accepts the verified tail bound
available at the query time, including preliminary mixed histories.
No future activated-stage coverage is requested by this interface. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualCoarseTailBoundPayment
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open scoped ENNReal Topology

/-- Apply the SAME genuine full-chart/offset slope to ANY verified upper
bound for BOTH literal current moment tails. It may be their literal sum.
The given slope packet is the proved actual jet, not a new desired row. -/
theorem at_time {q L T κ Λ τStar t M C Cy Csh Cph Caction Cpatch Cs Cp Cc
    Ccentral CqShape CqPhase Clinear Cfine Cv Tail : ℝ} {n N : ℕ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hCsh : 0 ≤ Csh) (hCph : 0 ≤ Cph)
    (hAction : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch) (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc)
    (hCentral : 0 ≤ Ccentral) (hQShape : 0 ≤ CqShape) (hQPhase : 0 ≤ CqPhase) (hLinear : 0 ≤ Clinear)
    (hFineC : 0 ≤ Cfine) (hCv : 0 ≤ Cv) (hTail : 0 ≤ Tail)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → WeightedWienerSpace.Space ℤ)
    (hSlope : HierarchyQuietSelectedCoarseSlopeC1.CurrentGradientPaidSlopeData Cs Cp Cc Ccentral CqShape CqPhase
      Clinear Cfine Csh Cph Caction Cpatch Cy M C q L T κ Λ τStar n N Ω μ Φ G)
    (hFine : HierarchyQuietSelectedCoarseSlopeC1.FineConfigurationData Cc q L T n μ Φ)
    (j : Fin n) (ht : t ∈ Ioo (0:ℝ) T)
    (hClock : ∀ k : Fin n, t/tau q L k ≤ τStar) (hEta : eta q L j ≤ 1)
    (hVar : ∀ h : Fin 2, (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2)
    (hB : ActivatedLargerObserverTailBounds.tailWeight q L t N n (μ 0)+
      ActivatedLargerObserverTailBounds.tailWeight q L t N n (μ 1) ≤ Tail)
    (tin s : ℝ) (hTime : time tin (tau q L n) s=t) :
    let path := fun h z => actualParameters q L (μ h) j (Φ j.castSucc h) (time tin (tau q L n) z)
    let price := ActualCoarseCombinedPayment.rowPrice q L M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral
      CqShape CqPhase Clinear Cfine Cv n j (coordinateMaximum q L κ Λ μ n Φ G t)
      ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
        actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖ Tail
    ‖deriv (fun z => path 1 z-path 0 z) s‖ ≤ price ∧
    ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      (‖path 1 (s+h)-path 0 (s+h)‖-‖path 1 s-path 0 s‖)/h < price+ε := by
  dsimp only
  have hPaid := ActualCoarseCombinedPayment.gradient_budget (κ:=κ) (Λ:=Λ)
    hM hC hCy hCsh hCph hAction hPatch hCs hCp hCc hCentral hQShape hQPhase hLinear
    hFineC hCv hTail μ Φ G hFine j (Ioo_subset_Icc_self ht) hEta hVar hB
  have hActual := (hSlope j t ht hClock tin s hTime).2
  refine ⟨hActual.1.trans hPaid,?_⟩
  intro ε hε
  filter_upwards [hActual.2 ε hε] with h hh
  exact hh.trans_le (add_le_add hPaid le_rfl)

end EulerLean.Patch.ActualCoarseTailBoundPayment

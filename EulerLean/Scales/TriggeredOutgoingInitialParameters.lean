import EulerLean.Scales.OutgoingPairConcentrationCostSmall
import EulerLean.Scales.OutgoingPairGrowthGuardSmall
import EulerLean.Scales.TriggeredInitialCarrierParameters
import EulerLean.Scales.ReferenceBoxSmall

/-!
# One outgoing section before one all-later initial parameter threshold

Printed21--25,28,41--42,69. The section threshold is chosen BEFORE the
actual outgoing state and growth constant. Existing all-later numerical
producers then give one L threshold before EVERY index and finite cutoff.
No history, stage, matching, current moment or concentration law is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.TriggeredOutgoingInitialParameters
open Filter Vortex
open scoped Topology

theorem exists_threshold {q ap c δcost δ ηMax r : ℝ}
    (hq : 3 ≤ q) (hap : 0 < ap) (hc : 0 < c) (hCost : 0 < δcost)
    (hδ : 0 < δ) (hηMax : 0 < ηMax) (hr : 0 < r) (B Kmin : ℝ) :
    ∃ K₀ : ℝ, max 16 Kmin ≤ K₀ ∧
      ∀ K : ℝ, K₀ ≤ K → ∀ v : VortexState, ∀ Cstar : ℝ, 1 ≤ Cstar → ∀ Lbase : ℝ,
        ∃ L₀ : ℝ, Lbase ≤ L₀ ∧ 0 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
          Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*alpha q*L ∧
          (∀ n : ℕ, B*ReferenceBox.width q L n < 1/16) ∧
          (∀ n : ℕ, 0 < eta q L n ∧ eta q L n < ηMax ∧ eta q L n < r ∧ eta q L n < 1) ∧
          (∀ n : ℕ, a q L n + max 2 ‖ConfigurationField.centralState v.1 v.2‖*d q L n ≤ δ*R L n/2) ∧
          136*h L^beta q < δ ∧
          OutgoingPairConcentrationCostSmall.cost q L ap c K < δcost ∧
          ∀ n : ℕ, Cstar*((eta q L n)^2+320*h L^beta q) ≤ 1/8 := by
  obtain ⟨K₀,hK₀,hCostLater⟩ :=
    OutgoingPairConcentrationCostSmall.exists_threshold hq hap hc hCost (max 16 Kmin)
  refine ⟨K₀,(le_max_right 1 _).trans hK₀,?_⟩
  intro K hK v Cstar hCstar Lbase
  obtain ⟨Lc,hLc,_,hCostL⟩ := hCostLater Lbase
  obtain ⟨_,_,Lg,hLg,_,hGrowth⟩ :=
    OutgoingPairGrowthGuardSmall.exists_threshold hq hCstar Lc
  obtain ⟨Le,hLe,_,hEta⟩ := SourceEtaSmall.exists_threshold hq (lt_min hηMax hr) Lg
  obtain ⟨Lm,hLm,hLm0,hMargin⟩ :=
    TriggeredInitialCarrierParameters.exists_threshold hq hδ v Le
  have hAll : ∀ᶠ L : ℝ in atTop, Lbase ≤ L ∧ 0 ≤ L ∧
      Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*alpha q*L ∧
      (∀ n : ℕ, B*ReferenceBox.width q L n < 1/16) ∧
      (∀ n : ℕ, 0 < eta q L n ∧ eta q L n < ηMax ∧ eta q L n < r ∧ eta q L n < 1) ∧
      (∀ n : ℕ, a q L n + max 2 ‖ConfigurationField.centralState v.1 v.2‖*d q L n ≤ δ*R L n/2) ∧
      136*h L^beta q < δ ∧
      OutgoingPairConcentrationCostSmall.cost q L ap c K < δcost ∧
      ∀ n : ℕ, Cstar*((eta q L n)^2+320*h L^beta q) ≤ 1/8 := by
    filter_upwards [eventually_ge_atTop Lm,eventually_scale_admissible hq,
      ReferenceBox.eventually_all_small (B:=|B|) hq (abs_nonneg B) (by norm_num : (0:ℝ)<1/16),
      ConcentricMarginParameters.eventually_margin (half_pos hδ) (272:ℝ)] with L hLate hScale hWidth hSmall
    have hL0 : 0 ≤ L := hLm0.trans hLate
    have hLeL : Le ≤ L := hLm.trans hLate
    have hLgL : Lg ≤ L := hLe.trans hLeL
    have hLcL : Lc ≤ L := hLg.trans hLgL
    have hEtaL := hEta L hLeL
    have hGrowthL := hGrowth L hLgL
    have hh : h L ≤ 1 := by rw [h,Real.exp_le_one_iff];exact neg_nonpos.mpr hL0
    have hPower : h L^beta q ≤ h L :=
      Real.rpow_le_self_of_le_one (h_pos L).le hh (one_lt_beta hq).le
    refine ⟨hLc.trans hLcL,hL0,hScale.1,hScale.2,?_,?_,hMargin L hLate,?_,hCostL K hK L hLcL,?_⟩
    · intro n
      have hw0 : 0 ≤ ReferenceBox.width q L n :=
        add_nonneg (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right (le_abs_self B) hw0).trans_lt (hWidth.2 n)
    · intro n
      exact ⟨(hEtaL n).1,((hEtaL n).2.1).trans_le (min_le_left _ _),
        ((hEtaL n).2.1).trans_le (min_le_right _ _),(hEtaL n).2.2⟩
    · calc
        _ ≤ 136*h L := mul_le_mul_of_nonneg_left hPower (by norm_num)
        _ = h L*272/2 := by ring
        _ ≤ δ/2 := hSmall
        _ < δ := half_lt_self hδ
    · intro n
      exact hGrowthL.2.2 _ (hGrowthL.1 n).le
  obtain ⟨L₀,hLater⟩ := eventually_atTop.mp hAll
  exact ⟨L₀,(hLater L₀ le_rfl).1,(hLater L₀ le_rfl).2.1,fun L hL => (hLater L hL).2.2⟩

end EulerLean.Scales.TriggeredOutgoingInitialParameters

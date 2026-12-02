import EulerLean.Scales.ReceiverComparisonMargins

/-! Uniform payment for the absolute stable/action integral on the
original receiver clock in Lemma 5.7. The donor age is present in H. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.BootstrapSectionIntegral
open Filter

theorem eventually_small {q CV CA Csched ε : ℝ} (hq : 3 ≤ q) (hV : 0 ≤ CV) (hA : 0 ≤ CA)
    (hC : 0 ≤ Csched) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ∀ S H : ℝ, 0 ≤ S → S ≤ H → H ≤ 1+Csched*(1+ell q L n) →
      (CV+CA*H)*ReferenceBox.width q L n*S ≤ ε := by
  let M := 1+Csched
  let D := 1+CV+CA
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hDp : 0 < D := by dsimp [D]; positivity
  have hDM : 0 < D*M^2 := mul_pos hDp (sq_pos_of_pos hMp)
  filter_upwards [ReceiverComparisonMargins.comparison hq (div_pos hε hDM) 2,eventually_ge_atTop (Real.log 8)]
    with L hprice hL
  intro n S H hS hSH htime
  let E := 1+ell q L n
  let w := ReferenceBox.width q L n
  have hE : 1 ≤ E := by dsimp [E]; linarith only [ell_nonneg hq hL n]
  have hHE : H ≤ M*E := by
    change H ≤ 1+Csched*E at htime
    dsimp only [M]
    linarith only [htime,hE]
  have hME := one_le_mul_of_one_le_of_one_le hM hE
  have hw : 0 ≤ w := by
    unfold w ReferenceBox.width
    positivity [tau_pos q L n,h_pos L]
  have hplus : CV+CA*H ≤ D*(M*E) := by
    have hv := mul_le_mul_of_nonneg_left hME hV
    have ha := mul_le_mul_of_nonneg_left hHE hA
    dsimp only [D]
    nlinarith only [hv,ha,hME]
  have h₂ : E^2*w ≤ ε/(D*M^2) := by
    apply le_trans _ (hprice n)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    change w ≤ w+(positionRatio q L n)^2+(eta q L n)^2/epsilon q L n
    linarith only [sq_nonneg (positionRatio q L n),div_nonneg (sq_nonneg (eta q L n))
      (epsilon_pos (L_pos_of_log_eight_le hL) q n).le]
  calc
    _ ≤ (D*(M*E))*w*(M*E) := mul_le_mul (mul_le_mul_of_nonneg_right hplus hw) (hSH.trans hHE) hS
      (mul_nonneg (mul_nonneg hDp.le (zero_le_one.trans hME)) hw)
    _ = E^2*w*(D*M^2) := by ring
    _ ≤ ε := (le_div_iff₀ hDM).mp h₂

end EulerLean.Scales.BootstrapSectionIntegral

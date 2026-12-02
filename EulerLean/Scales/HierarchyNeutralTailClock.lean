import EulerLean.Scales.Hierarchy

/-!
# Original fine clocks and the neutral-tail epsilon

Source printed21--22 defines tau, epsilon and the adjacent radial ratio;
printed45 and48 use their exact cancellation in the neutral upper tail.
These identities retain the original clock and the factor (1-radialRatio)^4.
No new large-L threshold, cutoff, history or moment bound is introduced.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.HierarchyNeutralTailClock

theorem epsilon_clock_eq {q L:ℝ} (hL:0<L) (n:ℕ) :
    (tau q L n)^2*(Gamma q L (n+1))^2/(R L n)^4=
      epsilon q L n*(1-radialRatio L n)^4 := by
  have hRatio:sigma q L n^(2*beta q)=(Gamma q L (n+1)/Gamma q L n)^2 := by
    rw [Gamma_succ_div_Gamma,show 2*beta q=beta q*2 by ring,
      Real.rpow_mul (sigma_pos q L n).le,Real.rpow_two]
  rw [epsilon,hRatio,D_eq_one_sub_radialRatio_div,zpow_neg,
    tau,positionRatio]
  field_simp [(Gamma_pos q L n).ne',(d_pos q L n).ne',(R_pos L n).ne',
    (sub_pos.mpr (radialRatio_lt_one hL n)).ne']

theorem epsilon_clock_le {q L:ℝ} (hL:0<L) (n:ℕ) :
    (tau q L n)^2*(Gamma q L (n+1))^2/(R L n)^4≤epsilon q L n := by
  rw [epsilon_clock_eq hL]
  have h0:0≤1-radialRatio L n:=(sub_pos.mpr (radialRatio_lt_one hL n)).le
  have h1:1-radialRatio L n≤1:=sub_le_self _ (radialRatio_pos L n).le
  exact mul_le_of_le_one_right (epsilon_pos hL q n).le (pow_le_one₀ h0 h1)

theorem tau_le {q L:ℝ} (hq:3≤q) (hL:0≤L) {n j:ℕ} (hnj:n≤j) :
    tau q L j≤tau q L n := by
  rw [tau_eq_exp,tau_eq_exp]
  apply Real.exp_le_exp.mpr
  have hsq:(n:ℝ)^2≤(j:ℝ)^2:=
    pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.cast_le.mpr hnj) 2
  exact mul_le_mul_of_nonpos_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (alpha_pos hq).le))
    (neg_nonpos.mpr hL)

end EulerLean.Scales.HierarchyNeutralTailClock

import EulerLean.Scales.EarlyReceiverClock

/-! Uniform polynomial losses in the receiver comparison on pp. 56–58,
for the true stage logarithm, variance scale and preceding time ratio. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.ReceiverComparisonMargins
open Set Filter
open scoped Topology

/-- The scheduled receiver horizon is controlled by the logarithmic
center separation uniformly in the index, at each fixed q. -/
theorem horizon {q : ℝ} (hq : 3 ≤ q) : ∃ A > 0, ∀ᶠ L : ℝ in atTop, ∀ k : ℕ,
    1+ell q L k ≤ A*(1+Real.log (D q L k)) := by
  let K := max 4 (alpha q)⁻¹
  have hα := alpha_pos hq
  have hK4 : (4:ℝ) ≤ K := le_max_left _ _
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) hK4
  have hKα : 1 ≤ K*alpha q := by
    simpa only [inv_mul_cancel₀ hα.ne'] using mul_le_mul_of_nonneg_right (le_max_right (4:ℝ) (alpha q)⁻¹) hα.le
  refine ⟨10*K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (Real.log 8),eventually_ge_atTop (2:ℝ)] with L hL h2
  intro k
  have hL0 := L_pos_of_log_eight_le hL
  let n := (k:ℝ)
  let X := Real.log (D q L k)
  have hRatio : (1/2:ℝ) ≤ 1-radialRatio L k := by linarith only [radialRatio_le_one_eighth hL k]
  have hLog := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hRatio
  have hHalf : Real.log (1/2:ℝ)= -Real.log 2 := by rw [one_div,Real.log_inv]
  rw [hHalf] at hLog
  have hLog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hX : L/2+2*alpha q*L*n^2 ≤ X := by dsimp only [X,n]; rw [log_D hq hL0]; linarith only [h2,hLog,hLog2]
  have hn : (n+1)^2 ≤ 2*(n^2+1) := by nlinarith only [sq_nonneg (n-1)]
  have hQuad : 2*L*n^2 ≤ K*(2*alpha q*L*n^2) := by
    have h := mul_le_mul_of_nonneg_right hKα (show 0 ≤ 2*L*n^2 by positivity)
    linarith only [h]
  have hConst : 2*L ≤ K*(L/2) := by linarith only [mul_le_mul_of_nonneg_right hK4 (half_pos hL0).le]
  have hMn : L*(n+1)^2 ≤ K*(1+X) := by
    calc
      _ ≤ L*(2*(n^2+1)) := mul_le_mul_of_nonneg_left hn hL0.le
      _ ≤ K*(L/2+2*alpha q*L*n^2) := by linarith only [hQuad,hConst]
      _ ≤ K*(1+X) := mul_le_mul_of_nonneg_left (by linarith only [hX]) hK.le
  exact (one_add_ell_le hq hL k).trans (by linarith only [mul_le_mul_of_nonneg_left hMn (by norm_num : (0:ℝ) ≤ 10)])

/-- Every fixed polynomial on the finite receiver clock is paid by the
physical width, squared position ratio and normalized variance margin. -/
theorem comparison {q tol : ℝ} (hq : 3 ≤ q) (htol : 0 < tol) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ k : ℕ, (1+ell q L k)^m*(ReferenceBox.width q L k+(positionRatio q L k)^2+
      (eta q L k)^2/epsilon q L k) ≤ tol := by
  obtain ⟨A,hA,hH⟩ := horizon hq
  filter_upwards [hH,EarlyReceiverClock.eventually_pay (M:=0) (c:=1) hq zero_lt_one (by norm_num)
      (pow_nonneg hA.le m) (half_pos htol) m 0,variance_polynomial_uniformly_small hq m (half_pos htol),
    eventually_ge_atTop (Real.log 8)] with L hH hPay hVar hL
  intro k
  let X := Real.log (D q L k)
  let b := epsilon q L k+ReferenceBox.width q L k+(D q L k)⁻¹
  let P := (1+ell q L k)^m
  have hL0 := L_pos_of_log_eight_le hL
  have hw : 0 ≤ ReferenceBox.width q L k := add_nonneg (mul_nonneg (tau_pos q L k).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have he := epsilon_pos hL0 q k
  have hID : 0 ≤ (D q L k)⁻¹ := inv_nonneg.mpr (D_pos hL0 q k).le
  have hb : 0 ≤ b := add_nonneg (add_nonneg he.le hw) hID
  have hP₀ : 0 ≤ 1+ell q L k := add_nonneg zero_le_one (ell_nonneg hq hL k)
  have hP : P ≤ A^m*(1+X)^m := by simpa only [mul_pow] using pow_le_pow_left₀ hP₀ (hH k) m
  have hρ := (positionRatio_pos q L k).le
  have hρ1 : positionRatio q L k ≤ 1 := (positionRatio_le_one_eighth hq hL k).trans (by norm_num)
  have hρD : positionRatio q L k ≤ (D q L k)⁻¹ := by
    rw [D_eq_one_sub_radialRatio_div,inv_div,le_div_iff₀ (sub_pos.mpr (radialRatio_lt_one hL0 k))]
    exact mul_le_of_le_one_right hρ (sub_le_self _ (radialRatio_pos L k).le)
  have hPart : ReferenceBox.width q L k+(positionRatio q L k)^2 ≤ b := by
    have h := (mul_le_of_le_one_right hρ hρ1).trans hρD
    dsimp only [b]; linarith only [h,he.le]
  have hMain := (mul_le_mul_of_nonneg_left hPart (pow_nonneg hP₀ m)).trans (mul_le_mul_of_nonneg_right hP hb)
  have hPaid := (hPay k).2.1.trans (hPay k).2.2
  simp only [one_mul,zero_mul,Real.exp_zero,mul_one] at hPaid
  have hV := (hVar k).le
  change P*(ReferenceBox.width q L k+(positionRatio q L k)^2+(eta q L k)^2/epsilon q L k) ≤ tol
  change A^m*(1+X)^m*b ≤ tol/2 at hPaid
  change P*(eta q L k)^2/epsilon q L k ≤ tol/2 at hV
  rw [mul_add,←mul_div_assoc]
  linarith only [hMain.trans hPaid,hV]

/-- The adjacent time ratio pays every fixed polynomial in the larger
of the two indices' horizon bounds, including the outer-feedback clock. -/
theorem adjacent {q tol : ℝ} (hq : 3 ≤ q) (htol : 0 < tol) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ k j : ℕ, j ≤ k+1 →
      (1+ell q L j)^m * timeRatio q L k ≤ tol := by
  have hα := alpha_pos hq
  have hlim : Tendsto (fun x : ℝ => (40:ℝ)^m*(x^(2*m)*Real.exp (-(alpha q)*x))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*m:ℕ):ℝ) (alpha q) hα).const_mul ((40:ℝ)^m)
  obtain ⟨X,hX⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds htol))
  filter_upwards [eventually_ge_atTop (Real.log 8),eventually_ge_atTop X] with L hL hBig
  intro k j hj
  let x := L*(2*(k:ℝ)+1)
  have hL1 := one_lt_log_eight.le.trans hL
  have hL0 := L_pos_of_log_eight_le hL
  have hk := Nat.cast_nonneg (α:=ℝ) k
  have hxL : L ≤ x := by dsimp only [x]; nlinarith only [mul_nonneg hL0.le hk]
  have hj' : (j:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hj
  have hSq : ((j:ℝ)+1)^2 ≤ (2*(2*(k:ℝ)+1))^2 := pow_le_pow_left₀ (by positivity) (by linarith only [hk,hj']) 2
  have hLL : L ≤ L^2 := by nlinarith only [mul_nonneg hL0.le (sub_nonneg.mpr hL1)]
  have hEll : 1+ell q L j ≤ 40*x^2 := by
    apply (one_add_ell_le hq hL j).trans
    calc
      _ ≤ 10*L*(2*(2*(k:ℝ)+1))^2 := mul_le_mul_of_nonneg_left hSq (by positivity)
      _ ≤ 10*L^2*(2*(2*(k:ℝ)+1))^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLL (by norm_num)) (sq_nonneg _)
      _ = 40*x^2 := by dsimp only [x]; ring
  have hr : timeRatio q L k=Real.exp (-(alpha q)*x) := by rw [timeRatio_eq_radialRatio_rpow,radialRatio_eq_exp,←Real.exp_mul]; dsimp only [x]; congr 1; ring
  rw [hr]
  have hPow := pow_le_pow_left₀ (add_nonneg zero_le_one (ell_nonneg hq hL j)) hEll m
  rw [mul_pow,←pow_mul] at hPow
  exact (mul_le_mul_of_nonneg_right hPow (Real.exp_pos _).le).trans ((mul_assoc _ _ _).trans_le (hX x (hBig.trans hxL)).le)

end EulerLean.Scales.ReceiverComparisonMargins

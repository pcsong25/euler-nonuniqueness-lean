import EulerLean.Scales.ReferenceBoxSmall

/-! Printed pp. 57–59. The logarithmic cutoff controls every fixed
polynomial loss uniformly over the original receiver hierarchy. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.EarlyReceiverClock
open Set Filter
open scoped Topology

/-- All normalized receiver logarithms go to infinity together. -/
theorem eventually_log_distance {q : ℝ} (hq : 3 ≤ q) (X₀ : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, X₀ ≤ Real.log (D q L n) := by
  filter_upwards [eventually_ge_atTop (Real.log 8),eventually_ge_atTop (X₀-Real.log (7/8:ℝ))] with L hL hX
  intro n
  have hL0 := L_pos_of_log_eight_le hL
  have hLog := Real.log_le_log (by norm_num : (0:ℝ)<7/8)
    (by linarith only [radialRatio_le_one_eighth hL n] : 7/8 ≤ 1-radialRatio L n)
  rw [log_D hq hL0]
  linarith only [hX,hLog,mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (alpha_pos hq).le) hL0.le) (sq_nonneg (n:ℝ))]

/-- At a single scale the true forcing, reference-box width and inverse
distance are all bounded by four inverse square roots of D together. -/
theorem eventually_base {q : ℝ} (hq : 3 ≤ q) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, let X := Real.log (D q L n)
      0 ≤ X ∧ epsilon q L n ≤ Real.exp (-4*X) ∧
      epsilon q L n+ReferenceBox.width q L n+(D q L n)⁻¹ ≤ 4*Real.exp (-X/2) := by
  filter_upwards [eventually_ge_atTop (Real.log 8),variance_polynomial_uniformly_small hq 0 zero_lt_one]
    with L hL hCore
  have hL0 := L_pos_of_log_eight_le hL
  intro n
  let X := Real.log (D q L n)
  have hD := D_pos hL0 q n
  have hX : 0 ≤ X := Real.log_nonneg (by linarith only [seven_le_D hq hL n])
  have hσ : sigma q L n ≤ 1 := by
    rw [sigma_eq_radialRatio_rpow]
    exact Real.rpow_le_one (radialRatio_pos L n).le (radialRatio_lt_one hL0 n).le (rho_pos hq).le
  have hPow : sigma q L n^(2*beta q) ≤ 1 :=
    Real.rpow_le_one (sigma_pos q L n).le hσ (by linarith only [one_lt_beta hq])
  have hExp : Real.exp X = D q L n := Real.exp_log hD
  have hD4 : D q L n^(-4:ℤ) = Real.exp (-4*X) := by
    rw [show (-4:ℝ)*X= -(4*X) by ring,Real.exp_neg,show (4:ℝ)*X=(4:ℕ)*X by norm_num,Real.exp_nat_mul,hExp]
    norm_num
  have hε : epsilon q L n ≤ Real.exp (-4*X) := by
    rw [epsilon,hD4]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hPow
  have hη : (eta q L n)^2 ≤ epsilon q L n := by
    have hh := hCore n
    simp only [pow_zero,one_mul] at hh
    exact ((div_lt_one (epsilon_pos hL0 q n)).mp hh).le
  have hA : tau q L n*h L^beta q ≤ Real.exp (-X/2) := by
    rw [tau_eq_exp,h,←Real.exp_mul,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [X]
    rw [log_D hq hL0]
    have hlog := Real.log_nonpos (sub_pos.mpr (radialRatio_lt_one hL0 n)).le (sub_le_self _ (radialRatio_pos L n).le)
    have hSum : delta q+beta q=2 := by unfold beta; ring
    have hprod := congrArg (fun z : ℝ => L*z) hSum
    linarith only [hlog,hL0,hprod]
  have hD1 : (D q L n)⁻¹ ≤ Real.exp (-X/2) := by
    rw [←hExp,←Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith only [hX])
  have he1 := hε.trans (Real.exp_le_exp.mpr (by linarith only [hX] : -4*X ≤ -X/2))
  exact ⟨hX,hε,by dsimp only [ReferenceBox.width]; linarith only [he1,hη,hA,hD1]⟩

/-- The early exponential growth and any fixed polynomial are absorbed
at one threshold before every cutoff. The exponent 1/4 is retained. -/
theorem eventually_pay {q c M C tol : ℝ} (hq : 3 ≤ q) (hc : 0 < c) (hM : M*c ≤ 1/4)
    (hC : 0 ≤ C) (htol : 0 < tol) (m : ℕ) (b₀ : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, let X := Real.log (D q L n)
      let b := c*X
      let base := epsilon q L n+ReferenceBox.width q L n+(D q L n)⁻¹
      b₀ ≤ b ∧ C*(1+b)^m*Real.exp (M*b)*base ≤ 4*C*(1+b)^m*Real.exp (-X/4) ∧
      4*C*(1+b)^m*Real.exp (-X/4) ≤ tol := by
  have hlim : Tendsto (fun x : ℝ => (4*C*(1+c)^m)*(x^m*Real.exp (-(1/4:ℝ)*x))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m:ℝ) (1/4) (by norm_num)).const_mul (4*C*(1+c)^m)
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds htol))
  filter_upwards [eventually_base hq,eventually_log_distance hq (max x₀ (max 1 (b₀/c)))] with L hBase hLarge
  intro n
  let X := Real.log (D q L n)
  let b := c*X
  let base := epsilon q L n+ReferenceBox.width q L n+(D q L n)⁻¹
  have hX := (hBase n).1
  have hx := hLarge n
  have hX1 : 1 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hb : b₀ ≤ b := (div_le_iff₀ hc).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hx)) |>.trans_eq (mul_comm _ _)
  have hg : Real.exp (M*b)*base ≤ 4*Real.exp (-X/4) := by
    calc
      _ ≤ Real.exp (M*b)*(4*Real.exp (-X/2)) := mul_le_mul_of_nonneg_left (hBase n).2.2 (Real.exp_pos _).le
      _ = 4*Real.exp ((M*c)*X-X/2) := by dsimp only [b]; rw [sub_eq_add_neg,Real.exp_add,show -(X/2)= -X/2 by ring,show M*(c*X)=M*c*X by ring]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hM hX])) (by norm_num)
  have hPoly : (1+b)^m ≤ (1+c)^m*X^m := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (show 0 ≤ 1+b by dsimp only [b]; positivity)
      (show 1+b ≤ (1+c)*X by dsimp only [b]; linarith only [hX1]) m
  have hbpos : 0 ≤ b := mul_nonneg hc.le hX
  refine ⟨hb,?_,?_⟩
  · calc
      C*(1+b)^m*Real.exp (M*b)*base = (C*(1+b)^m)*(Real.exp (M*b)*base) := by ring
      _ ≤ (C*(1+b)^m)*(4*Real.exp (-X/4)) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring
  · have hpt := hx₀ X ((le_max_left _ _).trans hx)
    apply le_trans _ hpt.le
    change 4*C*(1+b)^m*Real.exp (-X/4) ≤ (4*C*(1+c)^m)*(X^m*Real.exp (-(1/4:ℝ)*X))
    rw [show -X/4= -(1/4:ℝ)*X by ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPoly (by positivity : 0 ≤ 4*C))
      (Real.exp_pos _).le).trans_eq (by ring)

end EulerLean.Scales.EarlyReceiverClock

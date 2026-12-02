import EulerLean.Patch.OriginalUnweightedFineFeedback
import EulerLean.Patch.OriginalCoarseUnweightedCaps
import EulerLean.Patch.ReceiverTriangularAbsorption

/-! Source pp56–57: finite absorption retaining the actual joint Y.
This numerical consumer is not an ordinary Euler-data producer. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalUnweightedReceiverAbsorption
open Set Filter MeasureTheory Euler Vortex Scales ReceiverMaterialSupremum
open OriginalUnweightedFineFeedback

/-- Add the fine and genuine coarse rows, retain the manuscript's joint
supremum Y, and use the sharp B-row only as an explicit numerical input. -/
theorem from_rows {C T e B df dc dx h Y : ℝ} (v : Components)
    (hC : 1 ≤ C) (hT : 1 ≤ T) (he : 0 ≤ e) (hB : 0 ≤ B)
    (hf : 0 ≤ df) (hc : 0 ≤ dc) (hx : 0 ≤ dx) (hh : 0 ≤ h) (hY : 0 ≤ Y)
    (hYlo : Y ≤ (auxiliary v:ℝ)) (hYhi : (auxiliary v:ℝ) ≤ 3*Y)
    (hFine : (v.action:ℝ)+v.stable ≤ C*e*T^3+df*(h+(auxiliary v:ℝ)+v.angle+v.impulse))
    (hCoarse : (v.coarse:ℝ) ≤ C*e*T^3+dc*(h+(auxiliary v:ℝ)+v.angle+v.impulse))
    (hPhase : (v.angle:ℝ) ≤ C*T*(h+(auxiliary v:ℝ))+C*e*T^3+df*((auxiliary v:ℝ)+v.angle+v.impulse))
    (hSharpImpulse : (v.impulse:ℝ) ≤ C*e*T^5+C*B*T*(h+(auxiliary v:ℝ)+v.angle)+dx*v.impulse) :
    let C₀ := 4*C
    let δ₀ := 3*(df+dc+dx)
    δ₀*(2+C₀*T) ≤ 1/4 → 16*C₀^2*B*T^2 ≤ 1 →
    (Y ≤ C₀*e*T^5+δ₀*(h+Y+v.angle+v.impulse)) ∧
    ((v.angle:ℝ) ≤ C₀*T*(h+Y)+C₀*e*T^5+δ₀*(Y+v.angle+v.impulse)) ∧
    ((v.impulse:ℝ) ≤ C₀*e*T^5+C₀*B*T*(h+Y+v.angle)+δ₀*v.impulse) ∧
    (v.impulse:ℝ) ≤ 16*C₀^2*(e*T^5+B*T^4*h) := by
  let C₀ := 4*C
  let δ₀ := 3*(df+dc+dx)
  dsimp only
  intro hδ hBT
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hC₀ : 1 ≤ C₀ := by dsimp only [C₀];linarith only [hC]
  have hδ₀ : 0 ≤ δ₀ := by dsimp only [δ₀];positivity
  have hP := v.angle.coe_nonneg
  have hX := v.impulse.coe_nonneg
  have hThreeFive : T^3 ≤ T^5 := by
    have hSq : 1 ≤ T^2 := by nlinarith only [hT]
    have h := mul_le_mul_of_nonneg_left hSq (pow_nonneg hT0 3)
    nlinarith only [h]
  have hSource : C*e*T^3 ≤ C*e*T^5 := mul_le_mul_of_nonneg_left hThreeFive (mul_nonneg hC0 he)
  have hSum : (auxiliary v:ℝ) ≤ 2*C*e*T^3+(df+dc)*(h+(auxiliary v:ℝ)+v.angle+v.impulse) := by
    have hAuxEq : (auxiliary v:ℝ)=(v.action:ℝ)+v.stable+v.coarse := by
      simp only [auxiliary,NNReal.coe_add]
    linarith only [hFine,hCoarse,hAuxEq]
  have hArg : h+(auxiliary v:ℝ)+v.angle+v.impulse ≤ 3*(h+Y+v.angle+v.impulse) := by
    linarith only [hYhi,hh,hP,hX]
  have hArgP : (auxiliary v:ℝ)+v.angle+v.impulse ≤ 3*(Y+v.angle+v.impulse) := by
    linarith only [hYhi,hP,hX]
  have hArgX : h+(auxiliary v:ℝ)+v.angle ≤ 4*(h+Y+v.angle) := by
    linarith only [hYhi,hh,hY,hP]
  have hPayY := mul_le_mul_of_nonneg_left hArg (add_nonneg hf hc)
  have hAddY := mul_nonneg hx (show 0 ≤ h+Y+v.angle+v.impulse by positivity)
  have hSource0 := mul_nonneg (mul_nonneg hC0 he) (pow_nonneg hT0 5)
  have hRowY : Y ≤ C₀*e*T^5+δ₀*(h+Y+v.angle+v.impulse) := by
    dsimp only [C₀,δ₀]
    nlinarith only [hYlo,hSum,hPayY,hAddY,hSource,hSource0]
  have hPayP := mul_le_mul_of_nonneg_left hArgP hf
  have hExtraP := mul_nonneg (add_nonneg hc hx) (show 0 ≤ Y+v.angle+v.impulse by positivity)
  have hShape := mul_le_mul_of_nonneg_left (show h+(auxiliary v:ℝ) ≤ 4*(h+Y) by linarith only [hYhi,hh,hY])
    (mul_nonneg hC0 hT0)
  have hRowP : (v.angle:ℝ) ≤ C₀*T*(h+Y)+C₀*e*T^5+δ₀*(Y+v.angle+v.impulse) := by
    dsimp only [C₀,δ₀]
    nlinarith only [hPhase,hPayP,hExtraP,hShape,hSource,hSource0]
  have hPayX := mul_le_mul_of_nonneg_left hArgX (mul_nonneg (mul_nonneg hC0 hB) hT0)
  have hExtraX : dx*(v.impulse:ℝ) ≤ δ₀*v.impulse := by
    dsimp only [δ₀]
    nlinarith only [mul_nonneg hf hX,mul_nonneg hc hX,mul_nonneg hx hX]
  have hRowX : (v.impulse:ℝ) ≤ C₀*e*T^5+C₀*B*T*(h+Y+v.angle)+δ₀*v.impulse := by
    dsimp only [C₀]
    nlinarith only [hSharpImpulse,hPayX,hExtraX,hSource0]
  refine ⟨hRowY,hRowP,hRowX,?_⟩
  exact ReceiverTriangularAbsorption.unweighted_rows hC₀ hT he hB hδ₀ hh hX hY hP hδ hBT hRowY hRowP hRowX

/-- Existing scale engines pay the real signal, variance and sharp B_n
with every fixed horizon power at one scale before all indices. -/
private theorem source_margin {q Cs Cevt tol : ℝ} (hq : 3 ≤ q) (hCs : 0 ≤ Cs)
    (hEvt : 0 ≤ Cevt) (htol : 0 < tol) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ∀ S : ℝ, 0 ≤ S → S ≤ Cs*(1+ell q L n) →
      (1+S)^m*(epsilon q L n+(eta q L n)^2+Cevt*(positionRatio q L n)^2) ≤ tol := by
  obtain ⟨A,hA,hHorizon⟩ := ReceiverComparisonMargins.horizon hq
  let K := ((1+Cs)*A)^m*(1+Cevt)
  have hK : 0 ≤ K := by dsimp only [K];positivity
  filter_upwards [hHorizon,eventually_ge_atTop (Real.log 8),
    EarlyReceiverClock.eventually_pay (M:=0) (c:=1) hq zero_lt_one (by norm_num) hK htol m 0]
    with L hHL hL hPay
  intro n S hS hClock
  let X := Real.log (D q L n)
  let base := epsilon q L n+ReferenceBox.width q L n+(D q L n)⁻¹
  have hL0 := L_pos_of_log_eight_le hL
  have hEll := ell_nonneg hq hL n
  have hX : 0 ≤ X := Real.log_nonneg (by linarith only [seven_le_D hq hL n])
  have hp := (positionRatio_pos q L n).le
  have hp1 : positionRatio q L n ≤ 1 := (positionRatio_le_one_eighth hq hL n).trans (by norm_num)
  have hpD : positionRatio q L n ≤ (D q L n)⁻¹ := by
    rw [D_eq_one_sub_radialRatio_div,inv_div,le_div_iff₀ (sub_pos.mpr (radialRatio_lt_one hL0 n))]
    exact mul_le_of_le_one_right hp (sub_le_self _ (radialRatio_pos L n).le)
  have hp2 : (positionRatio q L n)^2 ≤ (D q L n)⁻¹ := by
    rw [pow_two]
    exact (mul_le_of_le_one_right hp hp1).trans hpD
  have hA0 : 0 ≤ tau q L n*h L^beta q :=
    mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)
  have hη : (eta q L n)^2 ≤ ReferenceBox.width q L n := le_add_of_nonneg_left hA0
  have hε := (epsilon_pos hL0 q n).le
  have hw : 0 ≤ ReferenceBox.width q L n := (sq_nonneg _).trans hη
  have hd : 0 ≤ (D q L n)⁻¹ := inv_nonneg.mpr (D_pos hL0 q n).le
  have hb : 0 ≤ base := by dsimp only [base];positivity
  have hSource : epsilon q L n+(eta q L n)^2 ≤ base := by
    dsimp only [base];linarith only [hη,hd]
  have hpBase : (positionRatio q L n)^2 ≤ base := hp2.trans (by
    dsimp only [base];linarith only [hε,hw])
  have hTotal : epsilon q L n+(eta q L n)^2+Cevt*(positionRatio q L n)^2 ≤ (1+Cevt)*base := by
    nlinarith only [hSource,mul_le_mul_of_nonneg_left hpBase hEvt]
  have hPoly : (1+S)^m ≤ ((1+Cs)*A)^m*(1+X)^m := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by linarith only [hS])
    calc
      1+S ≤ (1+Cs)*(1+ell q L n) := by nlinarith only [hClock,hEll,hCs]
      _ ≤ (1+Cs)*(A*(1+X)) := mul_le_mul_of_nonneg_left (hHL n) (by linarith only [hCs])
      _ = ((1+Cs)*A)*(1+X) := by ring
  have hMajor := mul_le_mul hPoly hTotal
    (by positivity : 0 ≤ epsilon q L n+(eta q L n)^2+Cevt*(positionRatio q L n)^2)
    (by positivity : 0 ≤ ((1+Cs)*A)^m*(1+X)^m)
  have hPaid := (hPay n).2.1.trans (hPay n).2.2
  simp only [one_mul,zero_mul,Real.exp_zero,mul_one] at hPaid
  exact (hMajor.trans_eq (by dsimp only [K];ring)).trans hPaid

/-- The sharp-B source and B*T² absorption threshold are paid uniformly;
this is numerical and does not assert that an Euler impulse obeys the B-row. -/
theorem uniform_source {q Cs Cevt C hStar tol : ℝ} (hq : 3 ≤ q)
    (hCs : 0 ≤ Cs) (hEvt : 0 ≤ Cevt) (hC : 1 ≤ C) (hh : 0 ≤ hStar) (htol : 0 < tol) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ∀ S : ℝ, 0 ≤ S → S ≤ Cs*(1+ell q L n) →
      let T := 1+S
      let B := Cevt*(positionRatio q L n)^2
      16*(4*C)^2*B*T^2 ≤ 1 ∧
      16*(4*C)^2*((epsilon q L n+(eta q L n)^2)*T^5+B*T^4*hStar) ≤ tol := by
  let A := 16*(4*C)^2
  have hA : 0 < A := by dsimp only [A];positivity
  let d := min (1/A) (tol/(A*(1+hStar)))
  have hd : 0 < d := lt_min (one_div_pos.mpr hA) (div_pos htol (mul_pos hA (by linarith only [hh])))
  filter_upwards [source_margin hq hCs hEvt hd 5,eventually_ge_atTop (Real.log 8)] with L hPay hL
  intro n S hS hClock
  dsimp only
  let T := 1+S
  let e := epsilon q L n+(eta q L n)^2
  let B := Cevt*(positionRatio q L n)^2
  have hT : 1 ≤ T := by dsimp only [T];linarith only [hS]
  have hT0 := zero_le_one.trans hT
  have he : 0 ≤ e := add_nonneg (epsilon_pos (L_pos_of_log_eight_le hL) q n).le (sq_nonneg _)
  have hB : 0 ≤ B := mul_nonneg hEvt (sq_nonneg _)
  have hSmall : T^5*(e+B) ≤ d := hPay n S hS hClock
  have h25 : T^2 ≤ T^5 := pow_le_pow_right₀ hT (by norm_num)
  have h45 : T^4 ≤ T^5 := pow_le_pow_right₀ hT (by norm_num)
  have hB2 : B*T^2 ≤ T^5*(e+B) := by
    have h := mul_le_mul_of_nonneg_left h25 hB
    nlinarith only [h,mul_nonneg (pow_nonneg hT0 5) he]
  have hBase : e*T^5+B*T^4*hStar ≤ (1+hStar)*(T^5*(e+B)) := by
    have h := mul_le_mul_of_nonneg_left h45 (mul_nonneg hB hh)
    nlinarith only [h,mul_nonneg hh (mul_nonneg (pow_nonneg hT0 5) he),mul_nonneg (pow_nonneg hT0 5) hB]
  have hS1 := hSmall.trans (min_le_left _ _)
  have hS2 := hSmall.trans (min_le_right _ _)
  constructor
  · change A*B*T^2 ≤ 1
    have h := mul_le_mul_of_nonneg_left (hB2.trans hS1) hA.le
    simpa only [mul_one_div_cancel hA.ne',mul_assoc] using h
  · change A*(e*T^5+B*T^4*hStar) ≤ tol
    have h := mul_le_mul_of_nonneg_left hS2 (mul_nonneg hA.le (by linarith only [hh] : 0 ≤ 1+hStar))
    have hEq : A*(1+hStar)*(tol/(A*(1+hStar)))=tol := mul_div_cancel₀ _ (mul_pos hA (by linarith only [hh])).ne'
    nlinarith only [mul_le_mul_of_nonneg_left hBase hA.le,h,hEq]

end EulerLean.Patch.OriginalUnweightedReceiverAbsorption

import EulerLean.Patch.OriginalUnweightedReceiverAbsorption

/-! The joint three-row absorption on the actual maximum when the integrated
quartic forcing has already spent the fifth clock power in the neutral rows. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapUnitTriangularAbsorption
open ReceiverMaterialSupremum
open OriginalUnweightedFineFeedback (auxiliary)

theorem from_rows {C T e B df dc dx h Y : ℝ} (v : Components)
    (hC : 1 ≤ C) (hT : 1 ≤ T) (he : 0 ≤ e) (hB : 0 ≤ B)
    (hf : 0 ≤ df) (hc : 0 ≤ dc) (hx : 0 ≤ dx) (hh : 0 ≤ h) (hY : 0 ≤ Y)
    (hYlo : Y ≤ (auxiliary v:ℝ)) (hYhi : (auxiliary v:ℝ) ≤ 3*Y)
    (hFine : (v.action:ℝ)+v.stable ≤ C*e*T^5+df*(h+(auxiliary v:ℝ)+v.angle+v.impulse))
    (hCoarse : (v.coarse:ℝ) ≤ C*e*T^5+dc*(h+(auxiliary v:ℝ)+v.angle+v.impulse))
    (hPhase : (v.angle:ℝ) ≤ C*T*(h+(auxiliary v:ℝ))+C*e*T^5+df*((auxiliary v:ℝ)+v.angle+v.impulse))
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
  have hSum : (auxiliary v:ℝ) ≤ 2*C*e*T^5+(df+dc)*(h+(auxiliary v:ℝ)+v.angle+v.impulse) := by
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
    nlinarith only [hYlo,hSum,hPayY,hAddY,hSource0]
  have hPayP := mul_le_mul_of_nonneg_left hArgP hf
  have hExtraP := mul_nonneg (add_nonneg hc hx) (show 0 ≤ Y+v.angle+v.impulse by positivity)
  have hShape := mul_le_mul_of_nonneg_left (show h+(auxiliary v:ℝ) ≤ 4*(h+Y) by linarith only [hYhi,hh,hY])
    (mul_nonneg hC0 hT0)
  have hRowP : (v.angle:ℝ) ≤ C₀*T*(h+Y)+C₀*e*T^5+δ₀*(Y+v.angle+v.impulse) := by
    dsimp only [C₀,δ₀]
    nlinarith only [hPhase,hPayP,hExtraP,hShape,hSource0]
  have hPayX := mul_le_mul_of_nonneg_left hArgX (mul_nonneg (mul_nonneg hC0 hB) hT0)
  have hExtraX : dx*(v.impulse:ℝ) ≤ δ₀*v.impulse := by
    dsimp only [δ₀]
    nlinarith only [mul_nonneg hf hX,mul_nonneg hc hX,mul_nonneg hx hX]
  have hRowX : (v.impulse:ℝ) ≤ C₀*e*T^5+C₀*B*T*(h+Y+v.angle)+δ₀*v.impulse := by
    dsimp only [C₀]
    nlinarith only [hSharpImpulse,hPayX,hExtraX,hSource0]
  refine ⟨hRowY,hRowP,hRowX,?_⟩
  exact ReceiverTriangularAbsorption.unweighted_rows hC₀ hT he hB hδ₀ hh hX hY hP hδ hBT hRowY hRowP hRowX

end EulerLean.Patch.BootstrapUnitTriangularAbsorption

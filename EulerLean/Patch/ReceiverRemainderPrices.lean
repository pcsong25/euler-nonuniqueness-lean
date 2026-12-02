import EulerLean.Scales.ReceiverRemainderLedger
import EulerLean.Patch.WeightedUpperGradientEnvelope

/-! Comparison of the material prices against the actual ten terms of (5.23).
The incoming donor discrepancy has its own coefficient outside the loss. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverRemainderPrices
open Scales ReceiverRemainderLedger

theorem on_scale {q L c Cevt:ℝ} (hq:3≤q) (hl:Real.log 8≤L) (hc:c≤1) (he:1≤Cevt)
    (n:ℕ) (ζ:ℝ) (hε:epsilon q L n≤1) :
    let P:=terms q L c Cevt n
    (D q L n)^(-c)+timeRatio q L n+tau q L n*h L^beta q+positionRatio q L n≤2*P ∧
    WeightedUpperGradientEnvelope.cost q L (ζ+(eta q L (n+1))^2) n≤ζ+3*P ∧
    ReferenceBox.width q L n+(positionRatio q L n)^2+(eta q L n)^2/epsilon q L n≤2*P := by
  let A:=tau q L n*h L^beta q
  let B:=(positionRatio q L n)^2
  let Q:=radialRatio L (n+1)^(2*nu q)
  let I:=radialRatio L n^(nu q-3)*Q
  let V:=(eta q L n)^2/epsilon q L n
  let Z:=(D q L n)^(-c)
  let T:=Z+timeRatio q L n+previous q L n+Cevt*A+Cevt*B+B+Q+I+(eta q L (n+1))^2+V
  have hl₀:=L_pos_of_log_eight_le hl
  have hD:1≤D q L n:=(by norm_num:(1:ℝ)≤7).trans (seven_le_D hq hl n)
  have hd:(D q L n)⁻¹≤Z:=by
    simpa only [Z,Real.rpow_neg_one] using (Real.rpow_le_rpow_of_exponent_le hD
      (by linarith only [hc]:(-1:ℝ)≤ -c))
  have hp:positionRatio q L n≤(D q L n)⁻¹:=by
    rw [D_eq_one_sub_radialRatio_div,inv_div,le_div_iff₀ (sub_pos.mpr (radialRatio_lt_one hl₀ n))]
    exact mul_le_of_le_one_right (positionRatio_pos q L n).le (sub_le_self _ (radialRatio_pos L n).le)
  have hb:B≤1:=pow_le_one₀ (positionRatio_pos q L n).le ((positionRatio_le_one_eighth hq hl n).trans (by norm_num))
  have hI:0≤I:=mul_nonneg (Real.rpow_nonneg (radialRatio_pos L n).le _) (Real.rpow_nonneg (radialRatio_pos L (n+1)).le _)
  have hBI:B*I≤I:=mul_le_of_le_one_left hI hb
  have hA:0≤A:=mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)
  have hB:0≤B:=sq_nonneg _
  have hQ:0≤Q:=Real.rpow_nonneg (radialRatio_pos L (n+1)).le _
  have hV:(eta q L n)^2≤V:=(le_div_iff₀ (epsilon_pos hl₀ q n)).mpr (mul_le_of_le_one_right (sq_nonneg _) hε)
  have hV₀:0≤V:=(sq_nonneg _).trans hV
  have hZ:0≤Z:=Real.rpow_nonneg (D_pos hl₀ q n).le _
  have ho:0≤previous q L n:=by cases n with
    | zero=>exact le_rfl
    | succ j=>exact (timeRatio_pos q L j).le
  have heA:A≤Cevt*A:=le_mul_of_one_le_left hA he
  have heB:B≤Cevt*B:=le_mul_of_one_le_left hB he
  have hr:0≤timeRatio q L n:=(timeRatio_pos q L n).le
  have hM:=sq_nonneg (eta q L (n+1))
  change Z+timeRatio q L n+A+positionRatio q L n≤2*T ∧
    ζ+(eta q L (n+1))^2+timeRatio q L n+A+B+Q+B*I+3/D q L n≤ζ+3*T ∧
    A+(eta q L n)^2+B+V≤2*T
  have hDiv:3/D q L n≤3*Z:=by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hd (by norm_num:0≤(3:ℝ))
  dsimp only [T]
  constructor
  · linarith only [hp.trans hd,ho,heA,heB,hB,hQ,hI,hM,hV₀,hr,hA]
  constructor
  · linarith only [hDiv,hBI,ho,heA,heB,hA,hB,hQ,hI,hM,hV₀,hr]
  · linarith only [hV,ho,heA,heB,hA,hB,hQ,hI,hM,hV₀,hr,hZ]

end EulerLean.Patch.ReceiverRemainderPrices

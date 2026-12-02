import EulerLean.Patch.ActualCoarseGraphPayment
import EulerLean.Patch.ActualCoarseTailBoundPayment

/-! Uniform preliminary price of the finite maximum on printed page
55. The later weighted comparison keeps the sharper coefficients. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PresectionCoarseSourcePrice
open Scales

private theorem term {a x W : ℝ} (hx : 0 ≤ x) (hxW : x ≤ W) :
    a*x ≤ |a| * W :=
  (mul_le_mul_of_nonneg_right (le_abs_self a) hx).trans (mul_le_mul_of_nonneg_left hxW (abs_nonneg _))

/-- One fixed coefficient bounds the actual center, chart and graph
prices on the preliminary clock. This includes observer zero, whose
coarser maximum has no entries. -/
theorem exists_bound (M C Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
    Cfine Cv Cgraph σ Cgap A : ℝ) :
    ∃ B ≥ (1:ℝ), ∀ {q L : ℝ}, 3 ≤ q → Real.log 8 ≤ L → ∀ (n : ℕ) {E F X e : ℝ},
    0 ≤ E → 0 ≤ F → 0 ≤ X → 0 ≤ e →
    ActualCoarseAlignedCenterPreliminaryPayment.price q L M C Cy CpMean Cfine Cv Cc Cgap n (n-1) E F X (A*e)+
      ActualCoarseCombinedPayment.rowPrice q L M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear
        Cfine Cv n (n-1) E F (A*e)+
      ActualCoarseGraphPayment.price q L Cgraph Cy σ Cc Cv n E F (A*e) ≤
      B*(F+X+E+e+(eta q L n)^2) := by
  let b := ActualCoarseAlignedCenterPreliminaryPayment.feedback M C Cy CpMean+
    ActualCoarseCombinedPayment.rowFeedback M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear+
    ActualCoarseGraphPayment.feedback Cgraph Cy σ
  let f := (64*C*Cfine+40*Cc)+(4*Cc*(16*(Cs+Cp)+64)+256*(Caction+Cpatch+2)*C*Cfine)+64*Cgraph*Cc
  let v := (22528*C+16*Cgap+7680)*Cv+
    (16*Cv*(1408*(Cs+Cp)+5632)+90112*(Caction+Cpatch+2)*C*Cv)+22528*Cgraph*Cv
  let d := ((C+1)+(Cs+Cp+4+4*(Caction+Cpatch+2)*C)+Cgraph)*A
  let B := 1+2*|b|+|f|+|1040*Cc|+8+|v|+|d|
  refine ⟨B,by dsimp only [B]; linarith only [abs_nonneg b,abs_nonneg f,abs_nonneg (1040*Cc),abs_nonneg v,abs_nonneg d],?_⟩
  intro q L hq hL n E F X e hE hF hX he
  let g := tau q L n/tau q L (n-1)+tau q L n*h L^beta q
  let p := positionRatio q L n
  let η := eta q L n
  let W := F+X+E+e+η^2
  have hL₀ := (L_pos_of_log_eight_le hL).le
  have hT : tau q L n ≤ 1 := by
    rw [tau_eq_exp,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL₀)
      (add_nonneg (delta_pos hq).le (mul_nonneg (alpha_pos hq).le (sq_nonneg _)))
  have hh := Real.rpow_le_one (h_pos L).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL₀)) (beta_pos hq).le
  have hA := mul_le_one₀ hT (Real.rpow_nonneg (h_pos L).le _) hh
  have hτ : tau q L n/tau q L (n-1) ≤ 1 := (div_le_one (tau_pos q L (n-1))).mpr
    (HierarchyNeutralTailClock.tau_le hq hL₀ (Nat.sub_le n 1))
  have hg : g ≤ 2 := by dsimp only [g]; linarith only [hA,hτ]
  have hg₀ : 0 ≤ g := add_nonneg (div_nonneg (tau_pos q L n).le (tau_pos q L (n-1)).le)
    (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _))
  have hp₀ := (positionRatio_pos q L n).le
  have hp : p ≤ 1 := (positionRatio_le_one_eighth hq hL n).trans (by norm_num)
  have hη := sq_nonneg η
  have hFW : F ≤ W := by dsimp only [W]; linarith
  have hXW : X ≤ W := by dsimp only [W]; linarith
  have hEW : E ≤ W := by dsimp only [W]; linarith
  have heW : e ≤ W := by dsimp only [W]; linarith
  have hηW : η^2 ≤ W := by dsimp only [W]; linarith
  have hfb := term (a:=b) (mul_nonneg hg₀ hE) ((mul_le_mul_of_nonneg_right hg hE).trans
    (mul_le_mul_of_nonneg_left hEW (by norm_num)))
  have hfx := term (a:=f) (mul_nonneg (pow_nonneg hp₀ 3) hF)
    ((mul_le_of_le_one_left hF (pow_le_one₀ hp₀ hp)).trans hFW)
  have hf₀ := term (a:=1040*Cc) hF hFW
  have hxx := (mul_le_of_le_one_left hX (pow_le_one₀ (n:=2) hp₀ hp)).trans hXW
  have hv := term (a:=v) hη hηW
  have hd := term (a:=d) he heW
  calc
    _ = b*(g*E)+f*(p^3*F)+(1040*Cc)*F+8*(p^2*X)+v*η^2+d*e := by
      dsimp only [ActualCoarseAlignedCenterPreliminaryPayment.price,ActualCoarseCombinedPayment.rowPrice,ActualCoarseGraphPayment.price,
        b,f,g,p,v,η,d]
      ring
    _ ≤ B*W := by dsimp only [B]; nlinarith only [hfb,hfx,hf₀,hxx,hv,hd,hF.trans hFW]

end EulerLean.Patch.PresectionCoarseSourcePrice

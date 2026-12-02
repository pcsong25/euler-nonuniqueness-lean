import EulerLean.Patch.BootstrapCoupledIntegralRows

/-! Numerical bounds for the two material prices in (5.10). The impulse
retains the squared position ratio on the shape, real phase and coarser
discrepancy. Only its own supremum receives the direct rate A. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoupledPrice
open Euler Vortex Scales Set Filter

def feedback (q L:ℝ) (n:ℕ) : ℝ :=
  BootstrapCoarserEnvelope.outerRatio q L n+tau q L n*Scales.h L^beta q+(positionRatio q L n)^2

theorem feedback_nonneg (q L:ℝ) (n:ℕ) : 0≤feedback q L n := by
  exact add_nonneg (add_nonneg (BootstrapCoarserEnvelope.outer_nonneg q L n)
    (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _))) (sq_nonneg _)

theorem fine_le (p:ℝ) (D:FullChartSmooth.Parameters) :
    BootstrapImpulsePrice.fineMaximum p D≤‖D‖+‖p⁻¹ • D.2.2‖ := by
  have hD:‖D.2.1‖≤‖D‖:=(norm_fst_le D.2).trans (norm_snd_le D)
  have hX:0≤‖p⁻¹ • D.2.2‖:=norm_nonneg _
  have hD0:=norm_nonneg D
  unfold BootstrapImpulsePrice.fineMaximum
  rw [max_le_iff,max_le_iff,←Real.norm_eq_abs]
  exact ⟨(norm_fst_le D).trans (le_add_of_nonneg_right hX),hD.trans (le_add_of_nonneg_right hX),
    le_add_of_nonneg_left hD0⟩

theorem separate {o A p D E X F V J:ℝ} (ho:0≤o) (hA:0≤A) (hp:0≤p) (hp1:p≤1)
    (hD:0≤D) (hE:0≤E) (hX:0≤X) (hV:0≤V) (hF:F≤D+X) :
    let d:=o+A+p^2
    (o+A)*E+p^3*F+p^2*X+J+V≤d*(D+E+2*X)+J+V ∧
    A*X+p^2*(F+E)+J+p^2*V≤p^2*(D+E)+(A+p^2)*X+J+V := by
  have hp2:0≤p^2:=sq_nonneg _
  have hp3:0≤p^3:=pow_nonneg hp 3
  have h32:p^3≤p^2:=by simpa only [pow_succ p 2] using mul_le_of_le_one_right hp2 hp1
  have h21:p^2≤1:=pow_le_one₀ hp hp1
  have hC: p^3*F≤p^2*(D+X):=(mul_le_mul_of_nonneg_left hF hp3).trans
    (mul_le_mul_of_nonneg_right h32 (add_nonneg hD hX))
  have hI:=mul_le_mul_of_nonneg_left hF hp2
  have hvar:=mul_le_of_le_one_left hV h21
  have hs:=add_nonneg ho hA
  dsimp only
  constructor
  · nlinarith only [hC,mul_nonneg hs hD,mul_nonneg hs hX,mul_nonneg hp2 hE]
  · nlinarith only [hI,hvar]

end EulerLean.Patch.BootstrapCoupledPrice

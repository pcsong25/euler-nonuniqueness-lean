import EulerLean.Vortex.IntrinsicDynamics
import EulerLean.Vortex.ShapeDynamics

/-!
# Exact saddle coordinates along the actual isolated vortex ODE

Source: Section 2.1, Proposition 2.1, equations (2.2), (2.6)–(2.8),
PDF pp. 12–14. The coordinates here are angle-free expressions for the source
coordinates, with explicit bridges to the relative-angle formulas. Their ODE
identities are derived from actual complex vortex velocities.

This does not construct trajectories, establish lifted orientation dynamics, or
prove the full six-dimensional chart estimates.
-/

noncomputable section

namespace EulerLean.Vortex.ActualSaddle

open Intrinsic

/-- The actual radius-product derivative, obtained from the signed B/C pairings. -/
theorem hasDerivAt_R {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hz0 : z t ≠ 0) (hw0 : w t ≠ 0)
    (hm : z t - w t ≠ 0) (hp : z t + w t ≠ 0) :
    HasDerivAt (fun s => R (z s) (w s))
      (4 * S (z t) (w t) * B (z t) (w t) * C (z t) (w t) /
        (R (z t) (w t) * Delta (z t) (w t))) t := by
  have hB := Intrinsic.hasDerivAt_B hz hw hz0 hw0 hm hp
  have hC := Intrinsic.hasDerivAt_C hz hw hz0 hw0 hm hp
  have hRpos := R_pos hz0 hw0
  have hR0 := ne_of_gt hRpos
  have hD0 := ne_of_gt (Delta_pos hm hp)
  have hsumpos : 0 < B (z t) (w t) ^ 2 + C (z t) (w t) ^ 2 := by
    rw [B_sq_add_C_sq]
    exact sq_pos_of_pos hRpos
  have hd := ((hB.pow 2).add (hC.pow 2)).sqrt (ne_of_gt hsumpos)
  simp only [Pi.pow_apply, Pi.add_apply] at hd
  have hfun : (fun s => Real.sqrt (B (z s) (w s) ^ 2 + C (z s) (w s) ^ 2)) =
      (fun s => R (z s) (w s)) := by
    funext s
    rw [B_sq_add_C_sq, Real.sqrt_sq (R_nonneg _ _)]
  rw [hfun] at hd
  apply hd.congr_deriv
  simp only [B_sq_add_C_sq, Real.sqrt_sq (R_nonneg (z t) (w t))]
  field_simp
  rw [← B_sq_add_C_sq, Delta_eq_A_sq_add_C_sq]
  ring

/-- The source's radial shape coordinate X. -/
def X (z w : Plane) : ℝ := (R z w - A z w) / Real.sqrt (A z w * R z w)

/-- The source's angular shape coordinate Y written without an angle. -/
def Y (z w : Plane) : ℝ := -B z w / Real.sqrt (A z w * R z w)

def U (z w : Plane) : ℝ := X z w - Y z w

def V (z w : Plane) : ℝ := X z w + Y z w

/-- The conserved energy combination in Proposition 2.1. -/
def E (z w : Plane) : ℝ := Delta z w / R z w

/-- The source's saddle coefficient using `C = R sin φ`. -/
def rate (z w : Plane) : ℝ :=
  2 * (R z w + A z w) * S z w * C z w / (R z w ^ 2 * Delta z w)

theorem X_eq_shapeX (z w : Plane) : X z w = shapeX (A z w) (R z w) := rfl

/-- The angle-free Y is exactly (2.2), with the source's relative-angle sign. -/
theorem Y_eq_shapeY (z w : Plane) (φ : ℝ) (hA : 0 < A z w) (hR : 0 < R z w)
    (hB : B z w = R z w * Real.cos φ) :
    Y z w = shapeY (A z w) (R z w) φ := by
  rw [shapeY_eq_neg_cos, sqrt_ratio_eq (A z w) (R z w) hA hR]
  unfold Y
  rw [hB]
  ring

theorem U_eq_shapeU (z w : Plane) (φ : ℝ) (hA : 0 < A z w) (hR : 0 < R z w)
    (hB : B z w = R z w * Real.cos φ) :
    U z w = shapeU (A z w) (R z w) φ := by
  unfold U shapeU
  rw [X_eq_shapeX, Y_eq_shapeY z w φ hA hR hB]

theorem V_eq_shapeV (z w : Plane) (φ : ℝ) (hA : 0 < A z w) (hR : 0 < R z w)
    (hB : B z w = R z w * Real.cos φ) :
    V z w = shapeV (A z w) (R z w) φ := by
  unfold V shapeV
  rw [X_eq_shapeX, Y_eq_shapeY z w φ hA hR hB]

theorem E_eq_shapeEnergy (z w : Plane) (φ : ℝ)
    (hC : C z w = R z w * Real.sin φ) :
    E z w = shapeEnergy (A z w) (R z w) φ := by
  unfold E shapeEnergy
  rw [Delta_eq_A_sq_add_C_sq, hC, mul_pow]

theorem rate_eq_saddleRate (z w : Plane) (φ : ℝ)
    (hR : 0 < R z w) (hm : z - w ≠ 0) (hp : z + w ≠ 0)
    (hC : C z w = R z w * Real.sin φ) :
    rate z w = saddleRate (A z w) (R z w) φ := by
  have hR0 := ne_of_gt hR
  have hD0 := ne_of_gt (Delta_pos hm hp)
  unfold rate saddleRate
  rw [← S_eq_sqrt_A_sq_add_R_sq, ← E_eq_shapeEnergy z w φ hC]
  unfold E
  rw [hC]
  field_simp

/-- The exact invariant factorization (2.8) in the actual angle-free coordinates. -/
theorem U_mul_V (z w : Plane) (hA : 0 < A z w) (hR : 0 < R z w) :
    U z w * V z w = E z w / A z w - 2 := by
  have hA0 := ne_of_gt hA
  have hR0 := ne_of_gt hR
  have hAR := mul_pos hA hR
  have hx : X z w ^ 2 = (R z w - A z w) ^ 2 / (A z w * R z w) := by
    rw [X, div_pow, Real.sq_sqrt hAR.le]
  have hy : Y z w ^ 2 = B z w ^ 2 / (A z w * R z w) := by
    rw [Y, div_pow, neg_sq, Real.sq_sqrt hAR.le]
  calc
    U z w * V z w = X z w ^ 2 - Y z w ^ 2 := by unfold U V; ring
    _ = E z w / A z w - 2 := by
      rw [hx, hy]
      unfold E
      field_simp
      rw [Delta_eq_A_sq_add_C_sq]
      linear_combination -(B_sq_add_C_sq z w)

/-- Actual X derivative, including the zero derivative of the varying A coordinate. -/
theorem hasDerivAt_X {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hz0 : z t ≠ 0) (hw0 : w t ≠ 0)
    (hm : z t - w t ≠ 0) (hp : z t + w t ≠ 0)
    (hApos : 0 < A (z t) (w t)) :
    HasDerivAt (fun s => X (z s) (w s))
      (-rate (z t) (w t) * Y (z t) (w t)) t := by
  have hA : HasDerivAt (fun s => A (z s) (w s)) 0 t :=
    hasDerivAt_radiusDifference hz hw
  have hR := hasDerivAt_R hz hw hz0 hw0 hm hp
  have hRpos := R_pos hz0 hw0
  have hR0 := ne_of_gt hRpos
  have hD0 := ne_of_gt (Delta_pos hm hp)
  have hARpos := mul_pos hApos hRpos
  have hs0 := ne_of_gt (Real.sqrt_pos.mpr hARpos)
  have hs2 := Real.sq_sqrt hARpos.le
  have hd := (hR.sub hA).div ((hA.mul hR).sqrt (ne_of_gt hARpos)) hs0
  unfold X
  apply hd.congr_deriv
  unfold rate Y
  simp only [Pi.mul_apply, Pi.sub_apply]
  field_simp
  rw [Real.sq_sqrt (mul_pos hRpos hApos).le]
  ring

/-- Actual Y derivative, using the genuine B and R rates and A′=0. -/
theorem hasDerivAt_Y {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hz0 : z t ≠ 0) (hw0 : w t ≠ 0)
    (hm : z t - w t ≠ 0) (hp : z t + w t ≠ 0)
    (hApos : 0 < A (z t) (w t)) :
    HasDerivAt (fun s => Y (z s) (w s))
      (-rate (z t) (w t) * X (z t) (w t)) t := by
  have hA : HasDerivAt (fun s => A (z s) (w s)) 0 t :=
    hasDerivAt_radiusDifference hz hw
  have hB := Intrinsic.hasDerivAt_B hz hw hz0 hw0 hm hp
  have hR := hasDerivAt_R hz hw hz0 hw0 hm hp
  have hRpos := R_pos hz0 hw0
  have hR0 := ne_of_gt hRpos
  have hD0 := ne_of_gt (Delta_pos hm hp)
  have hARpos := mul_pos hApos hRpos
  have hs0 := ne_of_gt (Real.sqrt_pos.mpr hARpos)
  have hs2 := Real.sq_sqrt hARpos.le
  have hd := hB.neg.div ((hA.mul hR).sqrt (ne_of_gt hARpos)) hs0
  unfold Y
  apply hd.congr_deriv
  unfold rate X
  simp only [Pi.mul_apply, Pi.neg_apply]
  field_simp
  rw [hs2]
  linear_combination
    (-4 * S (z t) (w t) * C (z t) (w t) * A (z t) (w t) * R (z t) (w t)) *
      (B_sq_add_C_sq (z t) (w t))

/-- U′=aU along the actual complex isolated ODE, including U=0. -/
theorem hasDerivAt_U {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hz0 : z t ≠ 0) (hw0 : w t ≠ 0)
    (hm : z t - w t ≠ 0) (hp : z t + w t ≠ 0)
    (hApos : 0 < A (z t) (w t)) :
    HasDerivAt (fun s => U (z s) (w s))
      (rate (z t) (w t) * U (z t) (w t)) t :=
  hasDerivAt_expanding_mode (hasDerivAt_X hz hw hz0 hw0 hm hp hApos)
    (hasDerivAt_Y hz hw hz0 hw0 hm hp hApos)

/-- V′=−aV along the actual complex isolated ODE, including V=0. -/
theorem hasDerivAt_V {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hz0 : z t ≠ 0) (hw0 : w t ≠ 0)
    (hm : z t - w t ≠ 0) (hp : z t + w t ≠ 0)
    (hApos : 0 < A (z t) (w t)) :
    HasDerivAt (fun s => V (z s) (w s))
      (-rate (z t) (w t) * V (z t) (w t)) t :=
  hasDerivAt_contracting_mode (hasDerivAt_X hz hw hz0 hw0 hm hp hApos)
    (hasDerivAt_Y hz hw hz0 hw0 hm hp hApos)

/-- The actual interaction denominator derivative, from Δ=A²+C². -/
theorem hasDerivAt_Delta {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hz0 : z t ≠ 0) (hw0 : w t ≠ 0)
    (hm : z t - w t ≠ 0) (hp : z t + w t ≠ 0) :
    HasDerivAt (fun s => Delta (z s) (w s))
      (4 * S (z t) (w t) * B (z t) (w t) * C (z t) (w t) /
        R (z t) (w t) ^ 2) t := by
  have hA : HasDerivAt (fun s => A (z s) (w s)) 0 t :=
    hasDerivAt_radiusDifference hz hw
  have hC := Intrinsic.hasDerivAt_C hz hw hz0 hw0 hm hp
  have hd := (hA.pow 2).add (hC.pow 2)
  have hfun : (fun s => Delta (z s) (w s)) =
      (fun s => A (z s) (w s) ^ 2 + C (z s) (w s) ^ 2) := by
    funext s
    exact Delta_eq_A_sq_add_C_sq _ _
  rw [hfun]
  apply hd.congr_deriv
  ring

/-- E′=0 for the actual complex isolated ODE, without an assumed energy law. -/
theorem hasDerivAt_E {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hz0 : z t ≠ 0) (hw0 : w t ≠ 0)
    (hm : z t - w t ≠ 0) (hp : z t + w t ≠ 0) :
    HasDerivAt (fun s => E (z s) (w s)) 0 t := by
  have hR0 := ne_of_gt (R_pos hz0 hw0)
  have hD0 := ne_of_gt (Delta_pos hm hp)
  have hd := (hasDerivAt_Delta hz hw hz0 hw0 hm hp).div
    (hasDerivAt_R hz hw hz0 hw0 hm hp) hR0
  unfold E
  apply hd.congr_deriv
  field_simp
  ring

/-- The exact source saddle rate is positive on the positive-C chart. -/
theorem rate_pos {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hm : z - w ≠ 0) (hp : z + w ≠ 0) (hA : 0 < A z w) (hC : 0 < C z w) :
    0 < rate z w := by
  have hR := R_pos hz hw
  have hS : 0 < S z w :=
    add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hz) (Complex.normSq_nonneg w)
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (add_pos hR hA)) hS) hC)
    (mul_pos (sq_pos_of_pos hR) (Delta_pos hm hp))

/-- The source's four scalar saddle identities hold for the actual isolated ODE.
This statement does not include orientation dynamics or six-dimensional chart bounds. -/
theorem actual_saddle_equations {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hz0 : z t ≠ 0) (hw0 : w t ≠ 0)
    (hm : z t - w t ≠ 0) (hp : z t + w t ≠ 0)
    (hApos : 0 < A (z t) (w t)) :
    HasDerivAt (fun s => A (z s) (w s)) 0 t ∧
      HasDerivAt (fun s => E (z s) (w s)) 0 t ∧
        HasDerivAt (fun s => U (z s) (w s)) (rate (z t) (w t) * U (z t) (w t)) t ∧
          HasDerivAt (fun s => V (z s) (w s)) (-rate (z t) (w t) * V (z t) (w t)) t :=
  ⟨hasDerivAt_radiusDifference hz hw, hasDerivAt_E hz hw hz0 hw0 hm hp,
    hasDerivAt_U hz hw hz0 hw0 hm hp hApos, hasDerivAt_V hz hw hz0 hw0 hm hp hApos⟩

end EulerLean.Vortex.ActualSaddle

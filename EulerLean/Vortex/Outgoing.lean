import EulerLean.Vortex.ActualSaddle
import EulerLean.Vortex.Reconstruction
import EulerLean.Vortex.ChartSmooth
import Mathlib.Tactic.Positivity

/-!
# Algebra and geometry of the positive outgoing branch

Source: Proposition 2.2, equations (2.12)–(2.13), PDF pages 14–15.
All branch hypotheses below concern the actual complex vortex coordinates.
No global orbit, section crossing, limiting velocity, or scattering map is
assumed or asserted by this module.
-/

noncomputable section

namespace EulerLean.Vortex.Outgoing

open Intrinsic

/-- The exact positive radial velocity in (2.12). -/
def g (r : ℝ) : ℝ :=
  2 * Real.sqrt (1 + r ^ 2) * (r - 1) * Real.sqrt (2 * r - 1) / r ^ 2

/-- The radius of the section U=h on the source branch, before time evolution. -/
def initialRadius (h : ℝ) : ℝ := ((h + Real.sqrt (h ^ 2 + 16)) / 4) ^ 2

/-- The source's actual labeled initial state U=h,V=0,A=1 at common angle θ. -/
def initialState (h θ : ℝ) : Plane × Plane := Reconstruction.fromSaddle 1 h 0 θ

/-- The neutral-pair vector from the negative to the positive vortex. -/
def pairVector (z w : Plane) : Plane := z - w

/-- The midpoint of the first neutral pair. -/
def pairMidpoint (z w : Plane) : Plane := (z + w) / 2

/-- The standard oriented real determinant on the complex plane. -/
def determinant (u v : Plane) : ℝ := u.re * v.im - u.im * v.re

theorem B_eq_R_sub_one {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0) : B z w = R z w - 1 := by
  have hroot : 0 < Real.sqrt (R z w) := Real.sqrt_pos.mpr (R_pos hz hw)
  unfold ActualSaddle.V ActualSaddle.X ActualSaddle.Y at hV
  rw [hA, one_mul] at hV
  field_simp [ne_of_gt hroot] at hV
  linarith

theorem U_eq {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0) :
    ActualSaddle.U z w = 2 * (R z w - 1) / Real.sqrt (R z w) := by
  have hB := B_eq_R_sub_one hz hw hA hV
  unfold ActualSaddle.U ActualSaddle.X ActualSaddle.Y
  rw [hA, one_mul, hB]
  ring

theorem one_lt_R {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0) (hU : 0 < ActualSaddle.U z w) :
    1 < R z w := by
  rw [U_eq hz hw hA hV] at hU
  have hroot : 0 < Real.sqrt (R z w) := Real.sqrt_pos.mpr (R_pos hz hw)
  have hnum := (div_pos_iff_of_pos_right hroot).mp hU
  linarith

theorem C_sq_eq {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0) : C z w ^ 2 = 2 * R z w - 1 := by
  have hB := B_eq_R_sub_one hz hw hA hV
  have hgeom := B_sq_add_C_sq z w
  rw [hB] at hgeom
  nlinarith

theorem C_eq_sqrt {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0) (hC : 0 < C z w) :
    C z w = Real.sqrt (2 * R z w - 1) := by
  rw [← C_sq_eq hz hw hA hV, Real.sqrt_sq hC.le]

theorem Delta_eq_two_mul_R {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0) : Delta z w = 2 * R z w := by
  rw [Delta_eq_A_sq_add_C_sq, hA, C_sq_eq hz hw hA hV]
  ring

theorem energy_eq_two {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0) : ActualSaddle.E z w = 2 := by
  rw [ActualSaddle.E, Delta_eq_two_mul_R hz hw hA hV]
  have hR0 := ne_of_gt (R_pos hz hw)
  field_simp

theorem S_eq_sqrt {z w : Plane} (hA : A z w = 1) :
    S z w = Real.sqrt (1 + R z w ^ 2) := by
  rw [S_eq_sqrt_A_sq_add_R_sq, hA, one_pow]

theorem g_pos {r : ℝ} (hr : 1 < r) : 0 < g r := by
  unfold g
  have hr0 : 0 < r := by linarith
  have hs : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < Real.sqrt (2 * r - 1) := Real.sqrt_pos.mpr (by linarith)
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hs) (sub_pos.mpr hr)) hc)
    (sq_pos_of_pos hr0)

/-- The actual radial ODE reduces to the positive scalar expression in (2.12). -/
theorem hasDerivAt_R {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hz0 : z t ≠ 0) (hw0 : w t ≠ 0)
    (hm : z t - w t ≠ 0) (hp : z t + w t ≠ 0)
    (hA : A (z t) (w t) = 1) (hV : ActualSaddle.V (z t) (w t) = 0)
    (hC : 0 < C (z t) (w t)) :
    HasDerivAt (fun s => R (z s) (w s)) (g (R (z t) (w t))) t := by
  have hd := ActualSaddle.hasDerivAt_R hz hw hz0 hw0 hm hp
  apply hd.congr_deriv
  rw [B_eq_R_sub_one hz0 hw0 hA hV, C_eq_sqrt hz0 hw0 hA hV hC,
    Delta_eq_two_mul_R hz0 hw0 hA hV, S_eq_sqrt hA]
  unfold g
  have hR0 := ne_of_gt (R_pos hz0 hw0)
  field_simp
  ring

/-- The complete pointwise algebra of (2.12), in actual intrinsic coordinates. -/
theorem positive_branch_algebra {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0)
    (hU : 0 < ActualSaddle.U z w) (hC : 0 < C z w) :
    ActualSaddle.E z w = 2 ∧ B z w = R z w - 1 ∧ 1 < R z w ∧
      C z w = Real.sqrt (2 * R z w - 1) ∧
      ActualSaddle.U z w = 2 * (R z w - 1) / Real.sqrt (R z w) ∧ 0 < g (R z w) :=
  ⟨energy_eq_two hz hw hA hV, B_eq_R_sub_one hz hw hA hV, one_lt_R hz hw hA hV hU,
    C_eq_sqrt hz hw hA hV hC, U_eq hz hw hA hV, g_pos (one_lt_R hz hw hA hV hU)⟩

/-- The source initial radius is exactly the scalar inverse at X=h/2. -/
theorem initialRadius_eq_inverse (h : ℝ) : initialRadius h = inverseRadius 1 (h / 2) := by
  unfold initialRadius inverseRadius inverseRadiusRatio
  rw [show (h / 2) ^ 2 + 4 = (h ^ 2 + 16) / 4 by ring,
    Real.sqrt_div (by positivity : 0 ≤ h ^ 2 + 16)]
  have hfour : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hfour]
  norm_num
  ring

theorem one_lt_initialRadius {h : ℝ} (hh : 0 < h) : 1 < initialRadius h := by
  rw [initialRadius_eq_inverse, inverseRadius, one_mul]
  have hq := inverseRadiusRatio_pos (h / 2)
  have hquad := inverseRadiusRatio_quadratic (h / 2)
  nlinarith [mul_pos (show 0 < h / 2 by linarith) hq]

theorem initialState_radius (h θ : ℝ) : R (initialState h θ).1 (initialState h θ).2 = initialRadius h := by
  unfold initialState Reconstruction.fromSaddle
  rw [Reconstruction.intrinsic_R _ _ _ _ (by norm_num) (inverseRadius_pos _ _ (by norm_num))]
  simpa using (initialRadius_eq_inverse h).symm

theorem initialState_collision_free (h θ : ℝ) :
    (initialState h θ).1 ≠ 0 ∧ (initialState h θ).2 ≠ 0 ∧
      (initialState h θ).1 - (initialState h θ).2 ≠ 0 ∧
      (initialState h θ).1 + (initialState h θ).2 ≠ 0 := by
  unfold initialState Reconstruction.fromSaddle
  exact Reconstruction.reconstruction_collision_free _ _ _ _ (by norm_num)
    (inverseRadius_pos _ _ (by norm_num))

/-- The actual reconstructed data satisfy the source's positive-branch hypotheses. -/
theorem initialState_on_branch (h θ : ℝ) (hh : 0 < h) (hhsmall : h < 1 / 16) :
    A (initialState h θ).1 (initialState h θ).2 = 1 ∧
      ActualSaddle.V (initialState h θ).1 (initialState h θ).2 = 0 ∧
      ActualSaddle.U (initialState h θ).1 (initialState h θ).2 = h ∧
      0 < C (initialState h θ).1 (initialState h θ).2 := by
  have hhabs : |h| ≤ 1 / 16 := by rw [abs_of_pos hh]; exact hhsmall.le
  have hzero : |(0 : ℝ)| ≤ 1 / 16 := by norm_num
  have hR := inverseRadius_pos 1 ((h + 0) / 2) (by norm_num)
  have hs := saddle_coordinates_inverse 1 h 0 (by norm_num) hhabs hzero
  have hsin := sin_inverseAngle_pos ((h + 0) / 2) ((0 - h) / 2)
    (small_chart_inverse_domain h 0 hhabs hzero)
  let r := inverseRadius 1 ((h + 0) / 2)
  let φ := inverseAngle ((h + 0) / 2) ((0 - h) / 2)
  let z := Reconstruction.positive 1 r φ θ
  let w := Reconstruction.negative 1 r φ θ
  have ha : A z w = 1 := Reconstruction.intrinsic_A _ _ _ _ (by norm_num) hR
  have hr : R z w = r := Reconstruction.intrinsic_R _ _ _ _ (by norm_num) hR
  have hb : B z w = R z w * Real.cos φ := by
    rw [hr]
    exact Reconstruction.intrinsic_B _ _ _ _ (by norm_num) hR
  have hu := ActualSaddle.U_eq_shapeU z w φ (by rw [ha]; norm_num) (by rw [hr]; exact hR) hb
  have hv := ActualSaddle.V_eq_shapeV z w φ (by rw [ha]; norm_num) (by rw [hr]; exact hR) hb
  rw [ha, hr] at hu hv
  have hc : 0 < C z w := by
    rw [Reconstruction.intrinsic_C _ _ _ _ (by norm_num) hR]
    exact mul_pos hR hsin
  change A z w = 1 ∧ ActualSaddle.V z w = 0 ∧ ActualSaddle.U z w = h ∧ 0 < C z w
  exact ⟨ha, hv.trans hs.2, hu.trans hs.1, hc⟩

theorem pairVector_normSq (z w : Plane) : Complex.normSq (pairVector z w) = S z w - B z w :=
  normSq_sub_eq_S_sub_B z w

theorem pairMidpoint_normSq (z w : Plane) :
    Complex.normSq (pairMidpoint z w) = (S z w + B z w) / 4 := by
  rw [pairMidpoint, Complex.normSq_div, normSq_add_eq_S_add_B]
  norm_num

theorem pair_dot (z w : Plane) : inner ℝ (pairMidpoint z w) (pairVector z w) = A z w / 2 := by
  simp only [pairMidpoint, pairVector, Complex.inner, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, A, Complex.normSq_apply]
  ring

theorem pair_determinant (z w : Plane) : determinant (pairMidpoint z w) (pairVector z w) = C z w / 2 := by
  simp only [determinant, pairMidpoint, pairVector, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, C, Complex.star_def,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- All four exact neutral-pair identities in (2.13). -/
theorem pair_geometry {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0) (hC : 0 < C z w) :
    ‖pairVector z w‖ ^ 2 = Real.sqrt (1 + R z w ^ 2) - R z w + 1 ∧
      ‖pairMidpoint z w‖ ^ 2 = (Real.sqrt (1 + R z w ^ 2) + R z w - 1) / 4 ∧
      inner ℝ (pairMidpoint z w) (pairVector z w) = 1 / 2 ∧
      determinant (pairMidpoint z w) (pairVector z w) = Real.sqrt (2 * R z w - 1) / 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    pairVector_normSq, pairMidpoint_normSq, pair_dot, pair_determinant,
    B_eq_R_sub_one hz hw hA hV, S_eq_sqrt hA, hA, C_eq_sqrt hz hw hA hV hC]
  constructor
  · ring
  constructor
  · ring
  exact ⟨rfl, rfl⟩

theorem one_le_difference_distance_function (r : ℝ) : 1 ≤ Real.sqrt (1 + r ^ 2) - r + 1 := by
  have hs : r ≤ Real.sqrt (1 + r ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  linarith

theorem one_le_sum_distance_function {r : ℝ} (hr : 1 ≤ r) :
    1 ≤ Real.sqrt (1 + r ^ 2) + r - 1 := by
  have hs : (1 : ℝ) ≤ Real.sqrt (1 + r ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg r])
  linarith

/-- The pointwise lower bounds for every interaction distance on the entire branch. -/
theorem branch_separation {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A z w = 1) (hV : ActualSaddle.V z w = 0) (hU : 0 < ActualSaddle.U z w) :
    1 ≤ ‖z - w‖ ^ 2 ∧ 1 ≤ ‖z + w‖ ^ 2 ∧
      2 * (Real.sqrt 2 - 1) ≤ 4 * ‖w‖ ^ 2 ∧
      2 * (Real.sqrt 2 + 1) ≤ 4 * ‖z‖ ^ 2 := by
  have hR := (one_lt_R hz hw hA hV hU).le
  have hB := B_eq_R_sub_one hz hw hA hV
  have hS := S_eq_sqrt hA
  have hs2 : Real.sqrt 2 ≤ S z w := by
    rw [hS]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hwid : 4 * Complex.normSq w = 2 * (S z w - 1) := by
    rw [← hA]
    unfold S A
    ring
  have hzid : 4 * Complex.normSq z = 2 * (S z w + 1) := by
    rw [← hA]
    unfold S A
    ring
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    normSq_sub_eq_S_sub_B, normSq_add_eq_S_add_B,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hwid, hzid]
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · rw [hB, hS]
    have := one_le_difference_distance_function (R z w)
    linarith
  · rw [hB, hS]
    have := one_le_sum_distance_function hR
    linarith

/-- The common mutual velocity cancels exactly from the pair-vector equation. -/
theorem pairVector_velocity (z w : Plane) :
    positiveVelocity z w - negativeVelocity z w =
      kernel (2 * pairMidpoint z w + pairVector z w) - 2 * kernel (2 * pairMidpoint z w) +
        kernel (2 * pairMidpoint z w - pairVector z w) := by
  have hleft : 2 * pairMidpoint z w + pairVector z w = 2 * z := by unfold pairMidpoint pairVector; ring
  have hright : 2 * pairMidpoint z w - pairVector z w = 2 * w := by unfold pairMidpoint pairVector; ring
  have hmiddle : 2 * pairMidpoint z w = z + w := by unfold pairMidpoint; ring
  have hminus : w - z = -(z - w) := by ring
  rw [hleft, hright, hmiddle, positiveVelocity, negativeVelocity, hminus, kernel_neg, add_comm w z]
  ring

/-- The exact midpoint equation retains the pair's common mutual velocity. -/
theorem pairMidpoint_velocity (z w : Plane) :
    (positiveVelocity z w + negativeVelocity z w) / 2 = -kernel (pairVector z w) +
      (kernel (2 * pairMidpoint z w + pairVector z w) -
        kernel (2 * pairMidpoint z w - pairVector z w)) / 2 := by
  have hleft : 2 * pairMidpoint z w + pairVector z w = 2 * z := by unfold pairMidpoint pairVector; ring
  have hright : 2 * pairMidpoint z w - pairVector z w = 2 * w := by unfold pairMidpoint pairVector; ring
  have hminus : w - z = -(z - w) := by ring
  rw [hleft, hright, pairVector, positiveVelocity, negativeVelocity, hminus, kernel_neg, add_comm w z]
  ring

theorem hasDerivAt_pairVector {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t) :
    HasDerivAt (fun s => pairVector (z s) (w s))
      (kernel (2 * pairMidpoint (z t) (w t) + pairVector (z t) (w t)) -
        2 * kernel (2 * pairMidpoint (z t) (w t)) +
        kernel (2 * pairMidpoint (z t) (w t) - pairVector (z t) (w t))) t :=
  (hz.sub hw).congr_deriv (pairVector_velocity (z t) (w t))

theorem hasDerivAt_pairMidpoint {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t) :
    HasDerivAt (fun s => pairMidpoint (z s) (w s))
      (-kernel (pairVector (z t) (w t)) +
        (kernel (2 * pairMidpoint (z t) (w t) + pairVector (z t) (w t)) -
          kernel (2 * pairMidpoint (z t) (w t) - pairVector (z t) (w t))) / 2) t :=
  ((hz.add hw).div_const 2).congr_deriv (pairMidpoint_velocity (z t) (w t))

end EulerLean.Vortex.Outgoing

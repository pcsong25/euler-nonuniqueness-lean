import EulerLean.Vortex.Chart
import EulerLean.Vortex.Intrinsic

/-!
# Reconstruction of the labeled complex vortices

These are exactly the positive-root polar formulas in (2.4), PDF page 12.
The common orientation `θ` is arbitrary. The relative phase is verified by
the actual complex product `z * conjugate(w)`; no global identity between
principal arguments is assumed.
-/

noncomputable section

namespace EulerLean.Vortex.Reconstruction

/-- The positive square root S in (2.4). -/
def radialSum (A R : ℝ) : ℝ := Real.sqrt (A ^ 2 + R ^ 2)

/-- The positive-vortex radius sqrt((S+A)/2). -/
def positiveRadius (A R : ℝ) : ℝ := Real.sqrt ((radialSum A R + A) / 2)

/-- The negative-vortex radius sqrt((S−A)/2). -/
def negativeRadius (A R : ℝ) : ℝ := Real.sqrt ((radialSum A R - A) / 2)

/-- A real angle represented by its actual unit complex exponential. -/
def phase (ψ : ℝ) : Plane := Complex.exp (Complex.I * (ψ : ℂ))

/-- The labeled positive vector, with the source phase θ+φ/2. -/
def positive (A R φ θ : ℝ) : Plane := (positiveRadius A R : ℂ) * phase (θ + φ / 2)

/-- The labeled negative vector, with the source phase θ−φ/2. -/
def negative (A R φ θ : ℝ) : Plane := (negativeRadius A R : ℂ) * phase (θ - φ / 2)

theorem radialSum_sq (A R : ℝ) : radialSum A R ^ 2 = A ^ 2 + R ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem A_lt_radialSum (A R : ℝ) (hR : 0 < R) : A < radialSum A R := by
  exact Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hR])

theorem positiveRadius_pos (A R : ℝ) (hA : 0 < A) : 0 < positiveRadius A R := by
  apply Real.sqrt_pos.mpr
  have hS : 0 ≤ radialSum A R := Real.sqrt_nonneg _
  linarith

theorem negativeRadius_pos (A R : ℝ) (hR : 0 < R) : 0 < negativeRadius A R := by
  apply Real.sqrt_pos.mpr
  have := A_lt_radialSum A R hR
  linarith

theorem positiveRadius_sq (A R : ℝ) (hA : 0 < A) :
    positiveRadius A R ^ 2 = (radialSum A R + A) / 2 := by
  apply Real.sq_sqrt
  have hS : 0 ≤ radialSum A R := Real.sqrt_nonneg _
  linarith

theorem negativeRadius_sq (A R : ℝ) (hR : 0 < R) :
    negativeRadius A R ^ 2 = (radialSum A R - A) / 2 := by
  apply Real.sq_sqrt
  have := A_lt_radialSum A R hR
  linarith

theorem two_mul_radii (A R : ℝ) (hA : 0 < A) (hR : 0 < R) :
    2 * positiveRadius A R * negativeRadius A R = R := by
  have heq : (2 * positiveRadius A R * negativeRadius A R) ^ 2 = R ^ 2 := by
    calc
      _ = 4 * positiveRadius A R ^ 2 * negativeRadius A R ^ 2 := by ring
      _ = (radialSum A R + A) * (radialSum A R - A) := by
        rw [positiveRadius_sq A R hA, negativeRadius_sq A R hR]
        ring
      _ = R ^ 2 := by have := radialSum_sq A R; nlinarith
  exact (sq_eq_sq₀ (mul_nonneg (mul_nonneg (by norm_num) (positiveRadius_pos A R hA).le)
    (negativeRadius_pos A R hR).le) hR.le).mp heq

@[simp] theorem phase_norm (ψ : ℝ) : ‖phase ψ‖ = 1 := Complex.norm_exp_I_mul_ofReal ψ

@[simp] theorem phase_re (ψ : ℝ) : (phase ψ).re = Real.cos ψ := by
  unfold phase
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]

@[simp] theorem phase_im (ψ : ℝ) : (phase ψ).im = Real.sin ψ := by
  unfold phase
  rw [mul_comm, Complex.exp_ofReal_mul_I_im]

theorem phase_mul (ψ χ : ℝ) : phase ψ * phase χ = phase (ψ + χ) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_star (ψ : ℝ) : star (phase ψ) = phase (-ψ) := by
  unfold phase
  simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg]
  congr 1
  ring

theorem positive_norm (A R φ θ : ℝ) : ‖positive A R φ θ‖ = positiveRadius A R := by
  simp only [positive, norm_mul, phase_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  exact abs_of_nonneg (Real.sqrt_nonneg _)

theorem negative_norm (A R φ θ : ℝ) : ‖negative A R φ θ‖ = negativeRadius A R := by
  simp only [negative, norm_mul, phase_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  exact abs_of_nonneg (Real.sqrt_nonneg _)

theorem positive_normSq (A R φ θ : ℝ) :
    Complex.normSq (positive A R φ θ) = positiveRadius A R ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, positive_norm]

theorem negative_normSq (A R φ θ : ℝ) :
    Complex.normSq (negative A R φ θ) = negativeRadius A R ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, negative_norm]

theorem intrinsic_A (A R φ θ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    Intrinsic.A (positive A R φ θ) (negative A R φ θ) = A := by
  rw [Intrinsic.A, positive_normSq, negative_normSq, positiveRadius_sq A R hA,
    negativeRadius_sq A R hR]
  ring

theorem intrinsic_R (A R φ θ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    Intrinsic.R (positive A R φ θ) (negative A R φ θ) = R := by
  rw [Intrinsic.R, positive_norm, negative_norm]
  exact two_mul_radii A R hA hR

theorem intrinsic_S (A R φ θ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    Intrinsic.S (positive A R φ θ) (negative A R φ θ) = Real.sqrt (A ^ 2 + R ^ 2) := by
  rw [Intrinsic.S, positive_normSq, negative_normSq, positiveRadius_sq A R hA,
    negativeRadius_sq A R hR]
  change (radialSum A R + A) / 2 + (radialSum A R - A) / 2 = radialSum A R
  ring

/-- The common rotation cancels in the actual signed complex pairing. -/
theorem cross_product (A R φ θ : ℝ) :
    positive A R φ θ * star (negative A R φ θ) =
      (positiveRadius A R * negativeRadius A R : ℝ) * phase φ := by
  rw [positive, negative, star_mul, phase_star]
  simp only [Complex.star_def, Complex.conj_ofReal]
  calc
    _ = ((positiveRadius A R * negativeRadius A R : ℝ) : ℂ) *
        (phase (θ + φ / 2) * phase (-(θ - φ / 2))) := by push_cast; ring
    _ = _ := by
      rw [phase_mul, show θ + φ / 2 + -(θ - φ / 2) = φ by ring]

theorem two_mul_cross_product (A R φ θ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    2 * (positive A R φ θ * star (negative A R φ θ)) = (R : ℂ) * phase φ := by
  rw [cross_product]
  have hp : ((2 * positiveRadius A R * negativeRadius A R : ℝ) : ℂ) = (R : ℂ) :=
    congrArg Complex.ofReal (two_mul_radii A R hA hR)
  calc
    _ = ((2 * positiveRadius A R * negativeRadius A R : ℝ) : ℂ) * phase φ := by push_cast; ring
    _ = _ := by rw [hp]

theorem intrinsic_B (A R φ θ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    Intrinsic.B (positive A R φ θ) (negative A R φ θ) = R * Real.cos φ := by
  have h := congrArg Complex.re (two_mul_cross_product A R φ θ hA hR)
  simpa [Intrinsic.B, Complex.mul_re] using h

theorem intrinsic_C (A R φ θ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    Intrinsic.C (positive A R φ θ) (negative A R φ θ) = R * Real.sin φ := by
  have h := congrArg Complex.im (two_mul_cross_product A R φ θ hA hR)
  simpa [Intrinsic.C, Complex.mul_im] using h

/-- The source X-coordinate, evaluated directly on the actual complex pair. -/
def intrinsicX (z w : Plane) : ℝ := shapeX (Intrinsic.A z w) (Intrinsic.R z w)

/-- The source Y-coordinate expressed through B/R = cos φ, without a principal argument. -/
def intrinsicY (z w : Plane) : ℝ :=
  -Real.sqrt (Intrinsic.R z w / Intrinsic.A z w) * (Intrinsic.B z w / Intrinsic.R z w)

def intrinsicU (z w : Plane) : ℝ := intrinsicX z w - intrinsicY z w

def intrinsicV (z w : Plane) : ℝ := intrinsicX z w + intrinsicY z w

theorem intrinsicX_reconstruction (A R φ θ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    intrinsicX (positive A R φ θ) (negative A R φ θ) = shapeX A R := by
  rw [intrinsicX, intrinsic_A A R φ θ hA hR, intrinsic_R A R φ θ hA hR]

theorem intrinsicY_reconstruction (A R φ θ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    intrinsicY (positive A R φ θ) (negative A R φ θ) = shapeY A R φ := by
  rw [intrinsicY, intrinsic_A A R φ θ hA hR, intrinsic_R A R φ θ hA hR,
    intrinsic_B A R φ θ hA hR, shapeY_eq_neg_cos]
  field_simp

theorem intrinsicU_reconstruction (A R φ θ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    intrinsicU (positive A R φ θ) (negative A R φ θ) = shapeU A R φ := by
  rw [intrinsicU, intrinsicX_reconstruction A R φ θ hA hR,
    intrinsicY_reconstruction A R φ θ hA hR, shapeU]

theorem intrinsicV_reconstruction (A R φ θ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    intrinsicV (positive A R φ θ) (negative A R φ θ) = shapeV A R φ := by
  rw [intrinsicV, intrinsicX_reconstruction A R φ θ hA hR,
    intrinsicY_reconstruction A R φ θ hA hR, shapeV]

/-- The reconstructed four vortices are genuinely collision-free. -/
theorem reconstruction_collision_free (A R φ θ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    positive A R φ θ ≠ 0 ∧ negative A R φ θ ≠ 0 ∧
      positive A R φ θ - negative A R φ θ ≠ 0 ∧
      positive A R φ θ + negative A R φ θ ≠ 0 := by
  have ha := intrinsic_A A R φ θ hA hR
  refine ⟨norm_pos_iff.mp (by rw [positive_norm]; exact positiveRadius_pos A R hA),
    norm_pos_iff.mp (by rw [negative_norm]; exact negativeRadius_pos A R hR), ?_, ?_⟩
  · intro h
    have heq := sub_eq_zero.mp h
    unfold Intrinsic.A at ha
    rw [heq, sub_self] at ha
    linarith
  · intro h
    have heq := eq_neg_of_add_eq_zero_left h
    unfold Intrinsic.A at ha
    rw [heq, Complex.normSq_neg, sub_self] at ha
    linarith

/-- The complex reconstruction (2.4), composed with the scalar saddle inverse. -/
def fromSaddle (A U V θ : ℝ) : Plane × Plane :=
  let X := (U + V) / 2
  let Y := (V - U) / 2
  let R := inverseRadius A X
  let φ := inverseAngle X Y
  (positive A R φ θ, negative A R φ θ)

/-- Composing (2.4) recovers A,U,V on the source saddle rectangle. -/
theorem fromSaddle_coordinates (A U V θ : ℝ) (hA : 0 < A)
    (hU : |U| ≤ 1 / 16) (hV : |V| ≤ 1 / 16) :
    Intrinsic.A (fromSaddle A U V θ).1 (fromSaddle A U V θ).2 = A ∧
      intrinsicU (fromSaddle A U V θ).1 (fromSaddle A U V θ).2 = U ∧
      intrinsicV (fromSaddle A U V θ).1 (fromSaddle A U V θ).2 = V := by
  have hR := inverseRadius_pos A ((U + V) / 2) hA
  have hs := saddle_coordinates_inverse A U V hA hU hV
  dsimp only [fromSaddle]
  rw [intrinsic_A _ _ _ _ hA hR, intrinsicU_reconstruction _ _ _ _ hA hR,
    intrinsicV_reconstruction _ _ _ _ hA hR]
  exact ⟨rfl, hs⟩

end EulerLean.Vortex.Reconstruction

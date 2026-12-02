import EulerLean.Vortex.ForwardChart
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# A genuine local chart with the two correct unwrapped phase domains

Source: Section 2.1, (2.2)–(2.5), PDF pp. 11–13. Right-half-plane
normalizations and positive oriented pairing select the actual labeled branch.
The parameter domain records both real phase offsets explicitly, preventing
aliases from shifts of the common angle by multiples of `2π`.
-/

noncomputable section

namespace EulerLean.Vortex.LocalChart

open Set Reconstruction FullChartSmooth ForwardChart

/-- Unwrapped relative angle determined by the two correctly normalized labels. -/
def relativeAngle (θ₀ : ℝ) (q : AxesOffset) : ℝ :=
  normalizedAngle (θ₀ + Real.pi / 4) q.1.1 -
    normalizedAngle (θ₀ - Real.pi / 4) q.1.2

def physicalDomain (θ₀ : ℝ) : Set AxesOffset :=
  {q | 0 < Intrinsic.A q.1.1 q.1.2 ∧ 0 < Intrinsic.C q.1.1 q.1.2 ∧
    0 < (phase (-(θ₀ + Real.pi / 4)) * q.1.1).re ∧
      0 < (phase (-(θ₀ - Real.pi / 4)) * q.1.2).re}

def parameterDomain (θ₀ : ℝ) : Set Parameters :=
  {p | p ∈ FullChartSmooth.domain ∧
    p.2.1 + (inverseSaddleShape p.1).2.2 / 2 - (θ₀ + Real.pi / 4) ∈
      Ioo (-Real.pi / 2) (Real.pi / 2) ∧
    p.2.1 - (inverseSaddleShape p.1).2.2 / 2 - (θ₀ - Real.pi / 4) ∈
      Ioo (-Real.pi / 2) (Real.pi / 2)}

/-- The positive quadratic root is unique among positive real solutions. -/
theorem positive_root_unique (X q : ℝ) (hq : 0 < q) (heq : q ^ 2 - X * q = 1) :
    inverseRadiusRatio X = q := by
  have hq₀ := inverseRadiusRatio_pos X
  have heq₀ := inverseRadiusRatio_quadratic X
  have hqx : 0 < q - X := by
    by_contra h
    have hmul := mul_nonpos_of_nonneg_of_nonpos hq.le (le_of_not_gt h)
    nlinarith
  have hfactor : (inverseRadiusRatio X - q) * (inverseRadiusRatio X + q - X) = 0 := by
    nlinarith
  have hsum : 0 < inverseRadiusRatio X + q - X := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hsum))

/-- The radial inverse really inverts the source X coordinate for every positive A,R. -/
theorem inverseRadiusRatio_shapeX (A R : ℝ) (hA : 0 < A) (hR : 0 < R) :
    inverseRadiusRatio (shapeX A R) = Real.sqrt (R / A) := by
  have hq := Real.sqrt_pos.mpr (div_pos hR hA)
  apply positive_root_unique _ _ hq
  rw [sqrt_ratio_eq A R hA hR]
  have hs0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hA hR))
  have hs2 := Real.sq_sqrt (mul_pos hA hR).le
  unfold shapeX
  field_simp
  rw [Real.sq_sqrt (mul_pos hR hA).le]
  ring

theorem inverseRadius_shapeX (A R : ℝ) (hA : 0 < A) (hR : 0 < R) :
    inverseRadius A (shapeX A R) = R := by
  rw [inverseRadius, inverseRadiusRatio_shapeX A R hA hR,
    Real.sq_sqrt (div_pos hR hA).le]
  field_simp

/-- The actual arcsine argument equals sin(φ−π/2), with its sign unchanged. -/
theorem shapeY_div_inverseRadiusRatio (A R φ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    shapeY A R φ / inverseRadiusRatio (shapeX A R) = Real.sin (φ - Real.pi / 2) := by
  rw [shapeY, inverseRadiusRatio_shapeX A R hA hR]
  exact mul_div_cancel_left₀ _ (ne_of_gt (Real.sqrt_pos.mpr (div_pos hR hA)))

theorem inverseAngle_shapeXY (A R φ : ℝ) (hA : 0 < A) (hR : 0 < R)
    (hφ : φ ∈ Ioo (0 : ℝ) Real.pi) :
    inverseAngle (shapeX A R) (shapeY A R φ) = φ := by
  rw [inverseAngle, shapeY_div_inverseRadiusRatio A R φ hA hR,
    Real.arcsin_sin (by linarith [hφ.1]) (by linarith [hφ.2])]
  ring

theorem shapeXY_mem_inverseSaddleDomain (A R φ : ℝ) (hA : 0 < A) (hR : 0 < R)
    (hφ : φ ∈ Ioo (0 : ℝ) Real.pi) :
    |shapeY A R φ| < inverseRadiusRatio (shapeX A R) := by
  have hq := inverseRadiusRatio_pos (shapeX A R)
  have hsin : |Real.sin (φ - Real.pi / 2)| < 1 := by
    rw [abs_lt]
    constructor
    · have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (x := -(Real.pi / 2)) (y := φ - Real.pi / 2)
        (by rfl) (by linarith [hφ.2]) (by linarith [hφ.1])
      simpa using h
    · have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (x := φ - Real.pi / 2) (y := Real.pi / 2)
        (by linarith [hφ.1]) (by rfl) (by linarith [hφ.2])
      simpa using h
  have hratio := shapeY_div_inverseRadiusRatio A R φ hA hR
  rw [← hratio, abs_div, abs_of_pos hq] at hsin
  exact (div_lt_one hq).mp hsin

/-- The positive-root radius formulas recover the actual complex radii. -/
theorem positiveRadius_actual (z w : Plane) :
    positiveRadius (Intrinsic.A z w) (Intrinsic.R z w) = ‖z‖ := by
  unfold positiveRadius radialSum
  rw [← Intrinsic.S_eq_sqrt_A_sq_add_R_sq]
  have hr : (Intrinsic.S z w + Intrinsic.A z w) / 2 = Complex.normSq z := by
    unfold Intrinsic.S Intrinsic.A
    ring
  rw [hr, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem negativeRadius_actual (z w : Plane) :
    negativeRadius (Intrinsic.A z w) (Intrinsic.R z w) = ‖w‖ := by
  unfold negativeRadius radialSum
  rw [← Intrinsic.S_eq_sqrt_A_sq_add_R_sq]
  have hr : (Intrinsic.S z w - Intrinsic.A z w) / 2 = Complex.normSq w := by
    unfold Intrinsic.S Intrinsic.A
    ring
  rw [hr, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Normalized angles give exact polar reconstruction, without a global branch claim. -/
theorem normalizedAngle_reconstruct (α : ℝ) (z : Plane) :
    (‖z‖ : ℂ) * phase (normalizedAngle α z) = z := by
  have hp : (‖z‖ : ℂ) * phase (Complex.arg (phase (-α) * z)) = phase (-α) * z := by
    have h := Complex.norm_mul_exp_arg_mul_I (phase (-α) * z)
    rw [norm_mul, phase_norm, one_mul] at h
    simpa only [phase, mul_comm] using h
  have hunit : phase α * phase (-α) = 1 := by rw [phase_mul]; simp [phase]
  unfold normalizedAngle
  rw [Complex.log_im, ← phase_mul]
  calc
    (‖z‖ : ℂ) * (phase α * phase (Complex.arg (phase (-α) * z))) =
        phase α * ((‖z‖ : ℂ) * phase (Complex.arg (phase (-α) * z))) := by ring
    _ = z := by rw [hp, ← mul_assoc, hunit, one_mul]

theorem reconstruct_axes (θ₀ : ℝ) (q : AxesOffset) :
    (positive (Intrinsic.A q.1.1 q.1.2) (Intrinsic.R q.1.1 q.1.2)
        (relativeAngle θ₀ q) (meanAngle θ₀ q.1.1 q.1.2),
      negative (Intrinsic.A q.1.1 q.1.2) (Intrinsic.R q.1.1 q.1.2)
        (relativeAngle θ₀ q) (meanAngle θ₀ q.1.1 q.1.2)) = q.1 := by
  apply Prod.ext
  · unfold positive
    rw [positiveRadius_actual]
    have hphase : meanAngle θ₀ q.1.1 q.1.2 + relativeAngle θ₀ q / 2 =
        normalizedAngle (θ₀ + Real.pi / 4) q.1.1 := by unfold meanAngle relativeAngle; ring
    rw [hphase]
    exact normalizedAngle_reconstruct _ _
  · unfold negative
    rw [negativeRadius_actual]
    have hphase : meanAngle θ₀ q.1.1 q.1.2 - relativeAngle θ₀ q / 2 =
        normalizedAngle (θ₀ - Real.pi / 4) q.1.2 := by unfold meanAngle relativeAngle; ring
    rw [hphase]
    exact normalizedAngle_reconstruct _ _

theorem normalizedAngle_offset (α : ℝ) (z : Plane)
    (hz : 0 < (phase (-α) * z).re) :
    normalizedAngle α z - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  unfold normalizedAngle
  rw [Complex.log_im]
  constructor <;> linarith [harg.1, harg.2]

theorem physical_nonzero (θ₀ : ℝ) (q : AxesOffset) (hq : q ∈ physicalDomain θ₀) :
    q.1.1 ≠ 0 ∧ q.1.2 ≠ 0 := by
  constructor
  · intro hz
    have h := hq.2.2.1
    rw [hz, mul_zero, Complex.zero_re] at h
    exact (lt_irrefl 0) h
  · intro hw
    have h := hq.2.2.2
    rw [hw, mul_zero, Complex.zero_re] at h
    exact (lt_irrefl 0) h

theorem physical_subset_forwardDomain (θ₀ : ℝ) :
    physicalDomain θ₀ ⊆ ForwardChart.domain θ₀ := by
  intro q hq
  exact ⟨hq.1, Complex.mem_slitPlane_iff.mpr (Or.inl hq.2.2.1),
    Complex.mem_slitPlane_iff.mpr (Or.inl hq.2.2.2)⟩

/-- Actual signed pairings determine the trigonometric functions of the lifted relative angle. -/
theorem lifted_phase_relations (θ₀ : ℝ) (q : AxesOffset)
    (hA : 0 < Intrinsic.A q.1.1 q.1.2) (hR : 0 < Intrinsic.R q.1.1 q.1.2) :
    Intrinsic.B q.1.1 q.1.2 = Intrinsic.R q.1.1 q.1.2 * Real.cos (relativeAngle θ₀ q) ∧
      Intrinsic.C q.1.1 q.1.2 = Intrinsic.R q.1.1 q.1.2 * Real.sin (relativeAngle θ₀ q) := by
  have hrec := reconstruct_axes θ₀ q
  have hz := congrArg Prod.fst hrec
  have hw := congrArg Prod.snd hrec
  dsimp only [Prod.fst, Prod.snd] at hz hw
  have hb := intrinsic_B (Intrinsic.A q.1.1 q.1.2) (Intrinsic.R q.1.1 q.1.2)
    (relativeAngle θ₀ q) (meanAngle θ₀ q.1.1 q.1.2) hA hR
  have hc := intrinsic_C (Intrinsic.A q.1.1 q.1.2) (Intrinsic.R q.1.1 q.1.2)
    (relativeAngle θ₀ q) (meanAngle θ₀ q.1.1 q.1.2) hA hR
  rw [hz, hw] at hb hc
  exact ⟨hb, hc⟩

/-- Right-half-plane label lifts and positive C select φ strictly between zero and π. -/
theorem relativeAngle_mem_Ioo (θ₀ : ℝ) (q : AxesOffset) (hq : q ∈ physicalDomain θ₀) :
    relativeAngle θ₀ q ∈ Ioo (0 : ℝ) Real.pi := by
  have hα := normalizedAngle_offset (θ₀ + Real.pi / 4) q.1.1 hq.2.2.1
  have hβ := normalizedAngle_offset (θ₀ - Real.pi / 4) q.1.2 hq.2.2.2
  have hlo : -Real.pi / 2 < relativeAngle θ₀ q := by
    unfold relativeAngle
    linarith [hα.1, hβ.2]
  have hhi : relativeAngle θ₀ q < 3 * Real.pi / 2 := by
    unfold relativeAngle
    linarith [hα.2, hβ.1]
  obtain ⟨hz0, hw0⟩ := physical_nonzero θ₀ q hq
  have hR := Intrinsic.R_pos hz0 hw0
  have hc := (lifted_phase_relations θ₀ q hq.1 hR).2
  have hsin : 0 < Real.sin (relativeAngle θ₀ q) := by
    have hmul : 0 < Intrinsic.R q.1.1 q.1.2 * Real.sin (relativeAngle θ₀ q) := by
      rw [← hc]
      exact hq.2.1
    exact pos_of_mul_pos_right hmul hR.le
  constructor
  · by_contra h
    have hn := Real.sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt h)
      (show -Real.pi ≤ relativeAngle θ₀ q by linarith [Real.pi_pos])
    linarith
  · by_contra h
    have hπ : Real.pi ≤ relativeAngle θ₀ q := le_of_not_gt h
    have hn : Real.sin (relativeAngle θ₀ q) ≤ 0 := by
      have hs := Real.sin_nonneg_of_mem_Icc
        (show relativeAngle θ₀ q - Real.pi ∈ Icc (0 : ℝ) Real.pi by
          constructor <;> linarith [Real.pi_pos])
      rw [show relativeAngle θ₀ q = (relativeAngle θ₀ q - Real.pi) + Real.pi by ring,
        Real.sin_add_pi]
      linarith
    linarith

theorem inverseSaddleShape_shapeCoordinates (A R φ : ℝ) (hA : 0 < A) (hR : 0 < R)
    (hφ : φ ∈ Ioo (0 : ℝ) Real.pi) :
    inverseSaddleShape (A, shapeU A R φ, shapeV A R φ) = (A, R, φ) := by
  have hx : (shapeU A R φ + shapeV A R φ) / 2 = shapeX A R := by
    unfold shapeU shapeV
    ring
  have hy : (shapeV A R φ - shapeU A R φ) / 2 = shapeY A R φ := by
    unfold shapeU shapeV
    ring
  dsimp [inverseSaddleShape]
  rw [hx, hy, inverseRadius_shapeX A R hA hR, inverseAngle_shapeXY A R φ hA hR hφ]

theorem fromSaddle_shape_inverse (A R φ θ : ℝ) (hA : 0 < A) (hR : 0 < R)
    (hφ : φ ∈ Ioo (0 : ℝ) Real.pi) :
    fromSaddle A (shapeU A R φ) (shapeV A R φ) θ =
      (positive A R φ θ, negative A R φ θ) := by
  have h := inverseSaddleShape_shapeCoordinates A R φ hA hR hφ
  have hr := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have ha := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  dsimp [inverseSaddleShape] at hr ha
  dsimp [fromSaddle]
  rw [hr, ha]

/-- The non-aliasing physical branch has the genuine inverse-on-forward identity. -/
theorem inverseTuple_forward (θ₀ : ℝ) (q : AxesOffset) (hq : q ∈ physicalDomain θ₀) :
    inverseTuple (forward θ₀ q) = q := by
  obtain ⟨hz0, hw0⟩ := physical_nonzero θ₀ q hq
  have hR := Intrinsic.R_pos hz0 hw0
  have hφ := relativeAngle_mem_Ioo θ₀ q hq
  have hb := (lifted_phase_relations θ₀ q hq.1 hR).1
  have hu := ActualSaddle.U_eq_shapeU q.1.1 q.1.2 (relativeAngle θ₀ q) hq.1 hR hb
  have hv := ActualSaddle.V_eq_shapeV q.1.1 q.1.2 (relativeAngle θ₀ q) hq.1 hR hb
  change (fromSaddle (Intrinsic.A q.1.1 q.1.2) (ActualSaddle.U q.1.1 q.1.2)
    (ActualSaddle.V q.1.1 q.1.2) (meanAngle θ₀ q.1.1 q.1.2), q.2) = q
  rw [hu, hv, fromSaddle_shape_inverse _ _ _ _ hq.1 hR hφ]
  exact Prod.ext (reconstruct_axes θ₀ q) rfl

theorem fromSaddle_coordinates_of_domain (A U V θ : ℝ) (hA : 0 < A)
    (harg : |(V - U) / 2| < inverseRadiusRatio ((U + V) / 2)) :
    Intrinsic.A (fromSaddle A U V θ).1 (fromSaddle A U V θ).2 = A ∧
      intrinsicU (fromSaddle A U V θ).1 (fromSaddle A U V θ).2 = U ∧
      intrinsicV (fromSaddle A U V θ).1 (fromSaddle A U V θ).2 = V := by
  have hR := inverseRadius_pos A ((U + V) / 2) hA
  have hy := shapeY_inverse A ((U + V) / 2) ((V - U) / 2) hA harg.le
  dsimp only [fromSaddle]
  rw [intrinsic_A _ _ _ _ hA hR, intrinsicU_reconstruction _ _ _ _ hA hR,
    intrinsicV_reconstruction _ _ _ _ hA hR]
  simp only [shapeU, shapeV, shapeX_inverse _ _ hA, hy]
  exact ⟨trivial, by ring, by ring⟩

theorem meanAngle_fromSaddle_of_offsets (θ₀ : ℝ) (p : Parameters)
    (hp : p ∈ parameterDomain θ₀) :
    meanAngle θ₀ (inverseTuple p).1.1 (inverseTuple p).1.2 = p.2.1 := by
  have hA : 0 < p.1.1 := hp.1.1.1
  have hR : 0 < (inverseSaddleShape p.1).2.1 := inverseRadius_pos _ _ hA
  change (normalizedAngle (θ₀ + Real.pi / 4)
      (positive p.1.1 (inverseSaddleShape p.1).2.1 (inverseSaddleShape p.1).2.2 p.2.1) +
    normalizedAngle (θ₀ - Real.pi / 4)
      (negative p.1.1 (inverseSaddleShape p.1).2.1 (inverseSaddleShape p.1).2.2 p.2.1)) / 2 = _
  unfold positive negative
  rw [normalizedAngle_polar _ _ _ (positiveRadius_pos _ _ hA) hp.2.1,
    normalizedAngle_polar _ _ _ (negativeRadius_pos _ _ hR) hp.2.2]
  ring

/-- Both real offset inequalities remove common-angle aliases in the parameter space. -/
theorem forward_inverseTuple_of_parameterDomain (θ₀ : ℝ) (p : Parameters)
    (hp : p ∈ parameterDomain θ₀) : forward θ₀ (inverseTuple p) = p := by
  have hA₀ : 0 < p.1.1 := hp.1.1.1
  let z := (fromSaddle p.1.1 p.1.2.1 p.1.2.2 p.2.1).1
  let w := (fromSaddle p.1.1 p.1.2.1 p.1.2.2 p.2.1).2
  obtain ⟨ha, hu, hv⟩ := fromSaddle_coordinates_of_domain p.1.1 p.1.2.1 p.1.2.2
    p.2.1 hA₀ hp.1.1.2
  have hA : 0 < Intrinsic.A z w := by rw [ha]; exact hA₀
  have hR : 0 < Intrinsic.R z w := by
    change 0 < Intrinsic.R (positive _ _ _ _) (negative _ _ _ _)
    rw [intrinsic_R _ _ _ _ hA₀ (inverseRadius_pos _ _ hA₀)]
    exact inverseRadius_pos _ _ hA₀
  change ((Intrinsic.A z w, ActualSaddle.U z w, ActualSaddle.V z w),
    (meanAngle θ₀ z w, p.2.2)) = p
  exact Prod.ext
    (Prod.ext ha (Prod.ext ((actualU_eq_intrinsicU z w hA hR).trans hu)
      ((actualV_eq_intrinsicV z w hA hR).trans hv)))
    (Prod.ext (meanAngle_fromSaddle_of_offsets θ₀ p hp) rfl)

theorem normalized_polar_re_pos (α r ψ : ℝ) (hr : 0 < r)
    (hδ : ψ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    0 < (phase (-α) * ((r : ℂ) * phase ψ)).re := by
  rw [normalized_polar, Complex.re_ofReal_mul, phase_re]
  exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [hδ.1], hδ.2⟩)

theorem inverseTuple_mem_physicalDomain (θ₀ : ℝ) (p : Parameters)
    (hp : p ∈ parameterDomain θ₀) : inverseTuple p ∈ physicalDomain θ₀ := by
  have hA : 0 < p.1.1 := hp.1.1.1
  have hR := inverseRadius_pos p.1.1 ((p.1.2.1 + p.1.2.2) / 2) hA
  have hsin := sin_inverseAngle_pos _ _ hp.1.1.2
  dsimp only [physicalDomain, mem_ofPred_eq, inverseTuple, fromSaddle]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [intrinsic_A _ _ _ _ hA hR]
    exact hA
  · rw [intrinsic_C _ _ _ _ hA hR]
    exact mul_pos hR hsin
  · exact normalized_polar_re_pos _ _ _ (positiveRadius_pos _ _ hA) hp.2.1
  · exact normalized_polar_re_pos _ _ _ (negativeRadius_pos _ _ hR) hp.2.2

theorem forward_mem_parameterDomain (θ₀ : ℝ) (q : AxesOffset)
    (hq : q ∈ physicalDomain θ₀) : forward θ₀ q ∈ parameterDomain θ₀ := by
  obtain ⟨hz, hw⟩ := physical_nonzero θ₀ q hq
  have hR := Intrinsic.R_pos hz hw
  have hφ := relativeAngle_mem_Ioo θ₀ q hq
  have hb := (lifted_phase_relations θ₀ q hq.1 hR).1
  have hu := ActualSaddle.U_eq_shapeU q.1.1 q.1.2 (relativeAngle θ₀ q) hq.1 hR hb
  have hv := ActualSaddle.V_eq_shapeV q.1.1 q.1.2 (relativeAngle θ₀ q) hq.1 hR hb
  have hx : (ActualSaddle.U q.1.1 q.1.2 + ActualSaddle.V q.1.1 q.1.2) / 2 =
      shapeX (Intrinsic.A q.1.1 q.1.2) (Intrinsic.R q.1.1 q.1.2) := by
    rw [hu, hv]
    unfold shapeU shapeV
    ring
  have hy : (ActualSaddle.V q.1.1 q.1.2 - ActualSaddle.U q.1.1 q.1.2) / 2 =
      shapeY (Intrinsic.A q.1.1 q.1.2) (Intrinsic.R q.1.1 q.1.2) (relativeAngle θ₀ q) := by
    rw [hu, hv]
    unfold shapeU shapeV
    ring
  have ha : (inverseSaddleShape (forward θ₀ q).1).2.2 = relativeAngle θ₀ q := by
    change inverseAngle
      ((ActualSaddle.U q.1.1 q.1.2 + ActualSaddle.V q.1.1 q.1.2) / 2)
      ((ActualSaddle.V q.1.1 q.1.2 - ActualSaddle.U q.1.1 q.1.2) / 2) = _
    rw [hx, hy, inverseAngle_shapeXY _ _ _ hq.1 hR hφ]
  refine ⟨⟨⟨hq.1, ?_⟩, mem_univ _⟩, ?_, ?_⟩
  · change |(ActualSaddle.V q.1.1 q.1.2 - ActualSaddle.U q.1.1 q.1.2) / 2| <
      inverseRadiusRatio ((ActualSaddle.U q.1.1 q.1.2 + ActualSaddle.V q.1.1 q.1.2) / 2)
    rw [hx, hy]
    exact shapeXY_mem_inverseSaddleDomain _ _ _ hq.1 hR hφ
  · rw [ha]
    change meanAngle θ₀ q.1.1 q.1.2 + relativeAngle θ₀ q / 2 - _ ∈ _
    have heq : meanAngle θ₀ q.1.1 q.1.2 + relativeAngle θ₀ q / 2 =
        normalizedAngle (θ₀ + Real.pi / 4) q.1.1 := by unfold meanAngle relativeAngle; ring
    rw [heq]
    exact normalizedAngle_offset _ _ hq.2.2.1
  · rw [ha]
    change meanAngle θ₀ q.1.1 q.1.2 - relativeAngle θ₀ q / 2 - _ ∈ _
    have heq : meanAngle θ₀ q.1.1 q.1.2 - relativeAngle θ₀ q / 2 =
        normalizedAngle (θ₀ - Real.pi / 4) q.1.2 := by unfold meanAngle relativeAngle; ring
    rw [heq]
    exact normalizedAngle_offset _ _ hq.2.2.2

theorem isOpen_physicalDomain (θ₀ : ℝ) : IsOpen (physicalDomain θ₀) := by
  have hz : Continuous (fun q : AxesOffset => q.1.1) := continuous_fst.comp continuous_fst
  have hw : Continuous (fun q : AxesOffset => q.1.2) := continuous_snd.comp continuous_fst
  have hA : Continuous (fun q : AxesOffset => Intrinsic.A q.1.1 q.1.2) :=
    (Complex.continuous_normSq.comp hz).sub (Complex.continuous_normSq.comp hw)
  have hC : Continuous (fun q : AxesOffset => Intrinsic.C q.1.1 q.1.2) :=
    continuous_const.mul (Complex.continuous_im.comp (hz.mul (Complex.continuous_conj.comp hw)))
  have hp : Continuous (fun q : AxesOffset => (phase (-(θ₀ + Real.pi / 4)) * q.1.1).re) :=
    Complex.continuous_re.comp (continuous_const.mul hz)
  have hm : Continuous (fun q : AxesOffset => (phase (-(θ₀ - Real.pi / 4)) * q.1.2).re) :=
    Complex.continuous_re.comp (continuous_const.mul hw)
  exact (isOpen_lt continuous_const hA).inter ((isOpen_lt continuous_const hC).inter
    ((isOpen_lt continuous_const hp).inter (isOpen_lt continuous_const hm)))

theorem continuous_parameterAngle :
    Continuous (fun p : Parameters => (inverseSaddleShape p.1).2.2) := by
  have hu : Continuous (fun p : Parameters => p.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hv : Continuous (fun p : Parameters => p.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hq := contDiff_inverseRadiusRatio.continuous.comp ((hu.add hv).div_const 2)
  exact continuous_const.add (Real.continuous_arcsin.comp
    (((hv.sub hu).div_const 2).div hq (fun p => (inverseRadiusRatio_pos _).ne')))

theorem isOpen_parameterDomain (θ₀ : ℝ) : IsOpen (parameterDomain θ₀) := by
  have hθ : Continuous (fun p : Parameters => p.2.1) := continuous_fst.comp continuous_snd
  have hplus : Continuous (fun p : Parameters =>
      p.2.1 + (inverseSaddleShape p.1).2.2 / 2 - (θ₀ + Real.pi / 4)) :=
    (hθ.add (continuous_parameterAngle.div_const 2)).sub continuous_const
  have hminus : Continuous (fun p : Parameters =>
      p.2.1 - (inverseSaddleShape p.1).2.2 / 2 - (θ₀ - Real.pi / 4)) :=
    (hθ.sub (continuous_parameterAngle.div_const 2)).sub continuous_const
  have hp := hplus.isOpen_preimage _ (isOpen_Ioo (a := -Real.pi / 2) (b := Real.pi / 2))
  have hm := hminus.isOpen_preimage _ (isOpen_Ioo (a := -Real.pi / 2) (b := Real.pi / 2))
  exact FullChartSmooth.isOpen_domain.inter (hp.inter hm)

theorem contDiffOn_forward_physicalDomain (θ₀ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (forward θ₀) (physicalDomain θ₀) :=
  (contDiffOn_forward θ₀).mono (physical_subset_forwardDomain θ₀)

theorem contDiffOn_inverseTuple_parameterDomain (θ₀ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) inverseTuple (parameterDomain θ₀) :=
  contDiffOn_inverseTuple.mono (fun _ hp => hp.1)

/-- The actual six-real-coordinate local chart, with both angular branches explicit. -/
def chart (θ₀ : ℝ) : OpenPartialHomeomorph AxesOffset Parameters where
  toFun := forward θ₀
  invFun := inverseTuple
  source := physicalDomain θ₀
  target := parameterDomain θ₀
  map_source' := forward_mem_parameterDomain θ₀
  map_target' := inverseTuple_mem_physicalDomain θ₀
  left_inv' := inverseTuple_forward θ₀
  right_inv' := forward_inverseTuple_of_parameterDomain θ₀
  continuousOn_toFun := (contDiffOn_forward_physicalDomain θ₀).continuousOn
  continuousOn_invFun := (contDiffOn_inverseTuple_parameterDomain θ₀).continuousOn
  open_source := isOpen_physicalDomain θ₀
  open_target := isOpen_parameterDomain θ₀

/-- The unchanged source box lies in the genuine unwrapped parameter chart. -/
theorem source_box_mem_parameterDomain (θ₀ : ℝ) (p : Parameters)
    (hp : p.1 ∈ smallSaddleBox) (hθ : |p.2.1 - θ₀| ≤ Real.pi / 8) :
    p ∈ parameterDomain θ₀ := by
  have hd := smallSaddleBox_subset_inverseSaddleDomain hp
  have hφ : (inverseSaddleShape p.1).2.2 ∈ Ioo (0 : ℝ) Real.pi :=
    inverseAngle_mem_Ioo _ _ hd.2
  exact ⟨⟨hd, mem_univ _⟩, source_phase_offsets _ _ _ hθ hφ⟩

end EulerLean.Vortex.LocalChart

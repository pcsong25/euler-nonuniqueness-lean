import EulerLean.Vortex.Chart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Smoothness of the scalar shape chart and its positive-branch inverse

Source: (2.2), (2.4), (2.5), and the saddle rate (2.6), pp. 12–13,
arXiv:2610.40553v1. All smoothness statements are real `C∞`, with the order
explicitly `(⊤ : ℕ∞)`. Square roots and arcsine are the actual functions used
in `Chart.lean`; their strict domains are proved, not assumed away.

Only the scalar shape variables are treated here. The centered six-dimensional
configuration chart, reconstruction of the labeled complex vortices, collision
separation, and the full derivative bound in (2.5) remain separate obligations.
-/

noncomputable section

namespace EulerLean.Vortex

open Set

/-- The positive root `q₀(X)` in (2.4) is globally real smooth. -/
theorem contDiff_inverseRadiusRatio : ContDiff ℝ (⊤ : ℕ∞) inverseRadiusRatio := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun X : ℝ ↦ Real.sqrt (X ^ 2 + 4)) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt (fun X ↦ by positivity)
  exact (contDiff_id.add hs).div_const 2

/-- The algebraic radial inverse is globally real smooth; physical radii use `A>0`. -/
theorem contDiff_inverseRadius :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ inverseRadius p.1 p.2) := by
  exact contDiff_fst.mul ((contDiff_inverseRadiusRatio.comp contDiff_snd).pow 2)

/-- Strict membership in the arcsine domain of (2.4). -/
theorem inverseAngle_argument_mem_Ioo (X Y : ℝ) (hY : |Y| < inverseRadiusRatio X) :
    Y / inverseRadiusRatio X ∈ Ioo (-1 : ℝ) 1 := by
  have hq := inverseRadiusRatio_pos X
  constructor
  · apply (lt_div_iff₀ hq).mpr
    simpa only [neg_one_mul] using (abs_lt.mp hY).1
  · exact (div_lt_one hq).mpr (abs_lt.mp hY).2

/-- The inverse angle is real smooth on its strict, positive-root arcsine branch. -/
theorem contDiffAt_inverseAngle (X Y : ℝ) (hY : |Y| < inverseRadiusRatio X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ inverseAngle p.1 p.2) (X, Y) := by
  have hd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ p.2 / inverseRadiusRatio p.1) (X, Y) :=
    contDiffAt_snd.div (contDiff_inverseRadiusRatio.comp contDiff_fst).contDiffAt
      (inverseRadiusRatio_pos X).ne'
  have harg := inverseAngle_argument_mem_Ioo X Y hY
  have ha : ContDiffAt ℝ (⊤ : ℕ∞) Real.arcsin (Y / inverseRadiusRatio X) :=
    Real.contDiffAt_arcsin (ne_of_gt harg.1) (ne_of_lt harg.2)
  have hc : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ Real.arcsin (p.2 / inverseRadiusRatio p.1)) (X, Y) :=
    ContDiffAt.comp (g := Real.arcsin)
      (f := fun p : ℝ × ℝ ↦ p.2 / inverseRadiusRatio p.1) (X, Y) ha hd
  exact contDiffAt_const.add hc

theorem contDiffOn_inverseAngle :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ inverseAngle p.1 p.2)
      {p | |p.2| < inverseRadiusRatio p.1} := by
  intro p hp
  exact (contDiffAt_inverseAngle p.1 p.2 hp).contDiffWithinAt

/-- The inverse branch stays strictly between `0` and `π`, fixing the sign of its sine. -/
theorem inverseAngle_mem_Ioo (X Y : ℝ) (hY : |Y| < inverseRadiusRatio X) :
    inverseAngle X Y ∈ Ioo (0 : ℝ) Real.pi := by
  have harg := inverseAngle_argument_mem_Ioo X Y hY
  have hlo := Real.neg_pi_div_two_lt_arcsin.mpr harg.1
  have hhi := Real.arcsin_lt_pi_div_two.mpr harg.2
  unfold inverseAngle
  constructor <;> linarith

theorem sin_inverseAngle_pos (X Y : ℝ) (hY : |Y| < inverseRadiusRatio X) :
    0 < Real.sin (inverseAngle X Y) := by
  have hφ := inverseAngle_mem_Ioo X Y hY
  exact Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2

/-- Smoothness of the actual radial shape coordinate on the physical domain. -/
theorem contDiffAt_shapeX (A R : ℝ) (hA : 0 < A) (hR : 0 < R) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ shapeX p.1 p.2) (A, R) := by
  have hden : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 * p.2)) (A, R) :=
    (contDiffAt_fst.mul contDiffAt_snd).sqrt (mul_pos hA hR).ne'
  exact (contDiffAt_snd.sub contDiffAt_fst).div hden
    (Real.sqrt_pos.mpr (mul_pos hA hR)).ne'

theorem contDiffOn_shapeX :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ shapeX p.1 p.2)
      {p | 0 < p.1 ∧ 0 < p.2} := by
  intro p hp
  exact (contDiffAt_shapeX p.1 p.2 hp.1 hp.2).contDiffWithinAt

/-- Smoothness of the angular shape coordinate in the actual three real variables. -/
theorem contDiffAt_shapeY (A R φ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ × ℝ ↦ shapeY p.1 p.2.1 p.2.2) (A, R, φ) := by
  have ha : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ p.1) (A, R, φ) :=
    contDiffAt_fst
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (A, R, φ) :=
    contDiffAt_fst.comp (A, R, φ) contDiffAt_snd
  have hφ : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (A, R, φ) :=
    contDiffAt_snd.comp (A, R, φ) contDiffAt_snd
  exact ((hr.div ha hA.ne').sqrt (div_pos hR hA).ne').mul
    (hφ.sub contDiffAt_const).sin

theorem contDiffOn_shapeY :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ shapeY p.1 p.2.1 p.2.2)
      {p | 0 < p.1 ∧ 0 < p.2.1} := by
  intro p hp
  exact (contDiffAt_shapeY p.1 p.2.1 p.2.2 hp.1 hp.2).contDiffWithinAt

/-- The energy expression is real smooth at every physical shape. -/
theorem contDiffAt_shapeEnergy (A R φ : ℝ) (hR : 0 < R) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ × ℝ ↦ shapeEnergy p.1 p.2.1 p.2.2) (A, R, φ) := by
  have ha : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ p.1) (A, R, φ) :=
    contDiffAt_fst
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (A, R, φ) :=
    contDiffAt_fst.comp (A, R, φ) contDiffAt_snd
  have hφ : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (A, R, φ) :=
    contDiffAt_snd.comp (A, R, φ) contDiffAt_snd
  exact ((ha.pow 2).add ((hr.pow 2).mul (hφ.sin.pow 2))).div hr hR.ne'

theorem contDiffOn_shapeEnergy :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ shapeEnergy p.1 p.2.1 p.2.2)
      {p | 0 < p.2.1} := by
  intro p hp
  exact (contDiffAt_shapeEnergy p.1 p.2.1 p.2.2 hp).contDiffWithinAt

/-- The exact saddle coefficient is smooth for all angles when `A,R>0`.
Its strict positivity when `sin φ>0` is proved in `saddleRate_pos`. -/
theorem contDiffAt_saddleRate (A R φ : ℝ) (hA : 0 < A) (hR : 0 < R) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ × ℝ ↦ saddleRate p.1 p.2.1 p.2.2) (A, R, φ) := by
  have ha : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ p.1) (A, R, φ) :=
    contDiffAt_fst
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (A, R, φ) :=
    contDiffAt_fst.comp (A, R, φ) contDiffAt_snd
  have hφ : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (A, R, φ) :=
    contDiffAt_snd.comp (A, R, φ) contDiffAt_snd
  have hs := ((ha.pow 2).add (hr.pow 2)).sqrt
    (add_pos (sq_pos_of_pos hA) (sq_pos_of_pos hR)).ne'
  have he := contDiffAt_shapeEnergy A R φ hR
  exact (((contDiffAt_const.mul (hr.add ha)).mul hs).mul hφ.sin).div
    ((hr.pow 2).mul he) (mul_pos (sq_pos_of_pos hR) (shapeEnergy_pos A R φ hA hR)).ne'

theorem contDiffOn_saddleRate :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ saddleRate p.1 p.2.1 p.2.2)
      {p | 0 < p.1 ∧ 0 < p.2.1} := by
  intro p hp
  exact (contDiffAt_saddleRate p.1 p.2.1 p.2.2 hp.1 hp.2).contDiffWithinAt

/-- The actual scalar inverse `(A,U,V) ↦ (A,R,φ)` from (2.4). This does not
reconstruct the complex vortex positions or the other centered coordinates. -/
def inverseSaddleShape (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, inverseRadius p.1 ((p.2.1 + p.2.2) / 2),
    inverseAngle ((p.2.1 + p.2.2) / 2) ((p.2.2 - p.2.1) / 2))

/-- The physical positive-radius and strict arcsine domain of the scalar inverse. -/
def inverseSaddleDomain : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ |(p.2.2 - p.2.1) / 2| < inverseRadiusRatio ((p.2.1 + p.2.2) / 2)}

/-- The three scalar coordinates of the explicit source box (2.5). -/
def smallSaddleBox : Set (ℝ × ℝ × ℝ) :=
  Icc ((15 : ℝ) / 16) (17 / 16) ×ˢ
    (Icc (-(1 : ℝ) / 16) (1 / 16) ×ˢ Icc (-(1 : ℝ) / 16) (1 / 16))

theorem contDiffAt_inverseSaddleShape (A U V : ℝ)
    (h : |(V - U) / 2| < inverseRadiusRatio ((U + V) / 2)) :
    ContDiffAt ℝ (⊤ : ℕ∞) inverseSaddleShape (A, U, V) := by
  have ha : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ p.1) (A, U, V) :=
    contDiffAt_fst
  have hu : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (A, U, V) :=
    contDiffAt_fst.comp (A, U, V) contDiffAt_snd
  have hv : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (A, U, V) :=
    contDiffAt_snd.comp (A, U, V) contDiffAt_snd
  have hx := (hu.add hv).div_const 2
  have hy := (hv.sub hu).div_const 2
  have hr : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ × ℝ ↦ inverseRadius p.1 ((p.2.1 + p.2.2) / 2)) (A, U, V) :=
    ContDiffAt.comp (g := fun q : ℝ × ℝ ↦ inverseRadius q.1 q.2)
      (f := fun p : ℝ × ℝ × ℝ ↦ (p.1, (p.2.1 + p.2.2) / 2)) (A, U, V)
      contDiff_inverseRadius.contDiffAt (ha.prodMk hx)
  have hφ : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ × ℝ ↦ inverseAngle ((p.2.1 + p.2.2) / 2)
        ((p.2.2 - p.2.1) / 2)) (A, U, V) :=
    ContDiffAt.comp (g := fun q : ℝ × ℝ ↦ inverseAngle q.1 q.2)
      (f := fun p : ℝ × ℝ × ℝ ↦ ((p.2.1 + p.2.2) / 2, (p.2.2 - p.2.1) / 2))
      (A, U, V) (contDiffAt_inverseAngle ((U + V) / 2) ((V - U) / 2) h) (hx.prodMk hy)
  exact ha.prodMk (hr.prodMk hφ)

theorem contDiffOn_inverseSaddleShape :
    ContDiffOn ℝ (⊤ : ℕ∞) inverseSaddleShape inverseSaddleDomain := by
  intro p hp
  exact (contDiffAt_inverseSaddleShape p.1 p.2.1 p.2.2 hp.2).contDiffWithinAt

theorem isOpen_inverseSaddleDomain : IsOpen inverseSaddleDomain := by
  have hu : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have hv : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
  exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt ((hv.sub hu).div_const 2).abs
      (contDiff_inverseRadiusRatio.continuous.comp ((hu.add hv).div_const 2)))

theorem isCompact_smallSaddleBox : IsCompact smallSaddleBox :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem smallSaddleBox_subset_inverseSaddleDomain : smallSaddleBox ⊆ inverseSaddleDomain := by
  intro p hp
  rcases hp with ⟨hA, hU, hV⟩
  refine ⟨by linarith [hA.1], ?_⟩
  apply small_chart_inverse_domain p.2.1 p.2.2
  · exact abs_le.mpr ⟨by linarith [hU.1], hU.2⟩
  · exact abs_le.mpr ⟨by linarith [hV.1], hV.2⟩

/-- Actual first and second Fréchet derivatives of the scalar inverse are bounded
on its source box. This is not the six-dimensional centered-chart bound in (2.5). -/
theorem exists_inverseSaddleShape_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ smallSaddleBox,
      ‖fderiv ℝ inverseSaddleShape p‖ + ‖fderiv ℝ (fderiv ℝ inverseSaddleShape) p‖ ≤ C := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ inverseSaddleShape) inverseSaddleDomain :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_inverseSaddleDomain).mp
      contDiffOn_inverseSaddleShape).2
  have hdd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ inverseSaddleShape))
      inverseSaddleDomain :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_inverseSaddleDomain).mp hd).2
  obtain ⟨C₁, hC₁⟩ := isCompact_smallSaddleBox.exists_bound_of_continuousOn
    (f := fderiv ℝ inverseSaddleShape)
    (hd.continuousOn.mono smallSaddleBox_subset_inverseSaddleDomain)
  obtain ⟨C₂, hC₂⟩ := isCompact_smallSaddleBox.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ inverseSaddleShape))
    (hdd.continuousOn.mono smallSaddleBox_subset_inverseSaddleDomain)
  refine ⟨max (C₁ + C₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro p hp
  exact (add_le_add (hC₁ p hp) (hC₂ p hp)).trans (le_max_left _ _)

/-- The positive-root/arcsine branch gives the positive saddle rate required in (2.6). -/
theorem saddleRate_inverse_pos (A X Y : ℝ) (hA : 0 < A)
    (hY : |Y| < inverseRadiusRatio X) :
    0 < saddleRate A (inverseRadius A X) (inverseAngle X Y) :=
  saddleRate_pos A (inverseRadius A X) (inverseAngle X Y) hA
    (inverseRadius_pos A X hA) (sin_inverseAngle_pos X Y hY)

/-- The rate in (2.6), expressed in the actual inverse saddle coordinates, is smooth. -/
theorem contDiffAt_saddleRate_inverse (A U V : ℝ) (hA : 0 < A)
    (h : |(V - U) / 2| < inverseRadiusRatio ((U + V) / 2)) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ × ℝ ↦ saddleRate p.1
        (inverseRadius p.1 ((p.2.1 + p.2.2) / 2))
        (inverseAngle ((p.2.1 + p.2.2) / 2) ((p.2.2 - p.2.1) / 2))) (A, U, V) := by
  exact ContDiffAt.comp (g := fun r : ℝ × ℝ × ℝ ↦ saddleRate r.1 r.2.1 r.2.2)
    (f := inverseSaddleShape) (A, U, V)
    (contDiffAt_saddleRate A (inverseRadius A ((U + V) / 2))
      (inverseAngle ((U + V) / 2) ((V - U) / 2)) hA
      (inverseRadius_pos A ((U + V) / 2) hA))
    (contDiffAt_inverseSaddleShape A U V h)

/-- Smoothness and positivity of the scalar rate on the exact source box (2.5). -/
theorem saddleRate_smallChart_smooth_pos (A U V : ℝ) (hA : |A - 1| ≤ 1 / 16)
    (hU : |U| ≤ 1 / 16) (hV : |V| ≤ 1 / 16) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ × ℝ ↦ saddleRate p.1
        (inverseRadius p.1 ((p.2.1 + p.2.2) / 2))
        (inverseAngle ((p.2.1 + p.2.2) / 2) ((p.2.2 - p.2.1) / 2))) (A, U, V) ∧
      0 < saddleRate A (inverseRadius A ((U + V) / 2))
        (inverseAngle ((U + V) / 2) ((V - U) / 2)) := by
  have hApos : 0 < A := by linarith [(abs_le.mp hA).1]
  have hdomain := small_chart_inverse_domain U V hU hV
  exact ⟨contDiffAt_saddleRate_inverse A U V hApos hdomain,
    saddleRate_inverse_pos A ((U + V) / 2) ((V - U) / 2) hApos hdomain⟩

end EulerLean.Vortex

import EulerLean.Vortex.CenteredGeometry
import EulerLean.Vortex.ChartSmooth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The actual centered six-real-variable inverse chart

Source: the positive-root reconstruction (2.4) and centered coordinates of
Section 2.1, PDF pp. 11–13. The real product norm is used on the parameter and
configuration spaces. All smoothness orders are explicitly real C∞.
-/

noncomputable section

namespace EulerLean.Vortex.FullChartSmooth

open Set Reconstruction CenteredGeometry

/-- Six real coordinates: `((A,U,V),(θ,ξ))`, with `ξ` complex. -/
abbrev Parameters := (ℝ × ℝ × ℝ) × (ℝ × Plane)

/-- Six real output coordinates before the fixed centered-point linear map. -/
abbrev AxesOffset := (Plane × Plane) × Plane

def inverseTuple (p : Parameters) : AxesOffset :=
  (Reconstruction.fromSaddle p.1.1 p.1.2.1 p.1.2.2 p.2.1, p.2.2)

/-- The actual four labeled normalized points, with no suppressed offset. -/
def inverseConfiguration (p : Parameters) : Fin 4 → Plane :=
  CenteredGeometry.configuration p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2

def domain : Set Parameters := inverseSaddleDomain ×ˢ univ

def baseBox : Set Parameters :=
  smallSaddleBox ×ˢ
    (Icc (-Real.pi / 8) (Real.pi / 8) ×ˢ Metric.closedBall (0 : Plane) (1 / 16))

/-- The fixed real linear conversion from the two axes and offset to four points. -/
def pointsLinear : AxesOffset →ₗ[ℝ] (Fin 4 → Plane) where
  toFun p := CenteredGeometry.points p.2 p.1.1 p.1.2
  map_add' p q := by
    funext i
    fin_cases i <;> simp [CenteredGeometry.points] <;> ring
  map_smul' r p := by
    funext i
    fin_cases i <;> simp [CenteredGeometry.points, Complex.real_smul] <;> ring

def pointsCLM : AxesOffset →L[ℝ] (Fin 4 → Plane) :=
  pointsLinear.toContinuousLinearMap

theorem inverseConfiguration_eq_pointsCLM :
    inverseConfiguration = pointsCLM ∘ inverseTuple := rfl

/-- The output lies in the actual centered configuration space. -/
theorem inverseConfiguration_centered (p : Parameters) :
    (∑ i : Fin 4, inverseConfiguration p i) = 0 :=
  CenteredGeometry.points_sum _ _ _

/-- Real C∞ smoothness of the actual complex reconstruction on the physical domain. -/
theorem contDiffAt_inverseTuple (p : Parameters) (hp : p ∈ domain) :
    ContDiffAt ℝ (⊤ : ℕ∞) inverseTuple p := by
  have hApos : 0 < p.1.1 := hp.1.1
  have harg := hp.1.2
  have hscalar : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : Parameters => inverseSaddleShape q.1) p :=
    (contDiffAt_inverseSaddleShape p.1.1 p.1.2.1 p.1.2.2 harg).comp p contDiffAt_fst
  have hA : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Parameters => q.1.1) p :=
    contDiffAt_fst.comp p contDiffAt_fst
  have hR : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : Parameters => inverseRadius q.1.1 ((q.1.2.1 + q.1.2.2) / 2)) p :=
    contDiffAt_fst.comp p (contDiffAt_snd.comp p hscalar)
  have hφ : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : Parameters => inverseAngle ((q.1.2.1 + q.1.2.2) / 2)
        ((q.1.2.2 - q.1.2.1) / 2)) p :=
    contDiffAt_snd.comp p (contDiffAt_snd.comp p hscalar)
  have hθ : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Parameters => q.2.1) p :=
    contDiffAt_fst.comp p contDiffAt_snd
  have hξ : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Parameters => q.2.2) p :=
    contDiffAt_snd.comp p contDiffAt_snd
  let R₀ := inverseRadius p.1.1 ((p.1.2.1 + p.1.2.2) / 2)
  have hRpos : 0 < R₀ := inverseRadius_pos _ _ hApos
  have hS := ((hA.pow 2).add (hR.pow 2)).sqrt
    (ne_of_gt (add_pos (sq_pos_of_pos hApos) (sq_pos_of_pos hRpos)))
  have hrz := ((hS.add hA).div_const 2).sqrt
    (ne_of_gt (Real.sqrt_pos.mp (positiveRadius_pos p.1.1 R₀ hApos)))
  have hrw := ((hS.sub hA).div_const 2).sqrt
    (ne_of_gt (Real.sqrt_pos.mp (negativeRadius_pos p.1.1 R₀ hRpos)))
  have hrzC := Complex.ofRealCLM.contDiff.contDiffAt.comp p hrz
  have hrwC := Complex.ofRealCLM.contDiff.contDiffAt.comp p hrw
  have hphasez := ((contDiffAt_const (c := Complex.I)).mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp p (hθ.add (hφ.div_const 2)))).cexp
  have hphasew := ((contDiffAt_const (c := Complex.I)).mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp p (hθ.sub (hφ.div_const 2)))).cexp
  exact ((hrzC.mul hphasez).prodMk (hrwC.mul hphasew)).prodMk hξ

theorem contDiffOn_inverseTuple :
    ContDiffOn ℝ (⊤ : ℕ∞) inverseTuple domain :=
  fun p hp => (contDiffAt_inverseTuple p hp).contDiffWithinAt

theorem contDiffAt_inverseConfiguration (p : Parameters) (hp : p ∈ domain) :
    ContDiffAt ℝ (⊤ : ℕ∞) inverseConfiguration p := by
  rw [inverseConfiguration_eq_pointsCLM]
  exact pointsCLM.contDiff.contDiffAt.comp p (contDiffAt_inverseTuple p hp)

theorem contDiffOn_inverseConfiguration :
    ContDiffOn ℝ (⊤ : ℕ∞) inverseConfiguration domain :=
  fun p hp => (contDiffAt_inverseConfiguration p hp).contDiffWithinAt

theorem isOpen_domain : IsOpen domain := isOpen_inverseSaddleDomain.prod isOpen_univ

theorem isCompact_baseBox : IsCompact baseBox :=
  isCompact_smallSaddleBox.prod (isCompact_Icc.prod (isCompact_closedBall _ _))

theorem baseBox_subset_domain : baseBox ⊆ domain := by
  intro p hp
  exact ⟨smallSaddleBox_subset_inverseSaddleDomain hp.1, mem_univ _⟩

/-- Actual first and second inverse-tuple derivatives have one bound on the compact
source box at orientation center zero. Uniformity in the center is handled below. -/
theorem exists_inverseTuple_base_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ baseBox,
      ‖fderiv ℝ inverseTuple p‖ + ‖fderiv ℝ (fderiv ℝ inverseTuple) p‖ ≤ C := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ inverseTuple) domain :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_domain).mp contDiffOn_inverseTuple).2
  have hdd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ inverseTuple)) domain :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_domain).mp hd).2
  obtain ⟨C₁, hC₁⟩ := isCompact_baseBox.exists_bound_of_continuousOn
    (f := fderiv ℝ inverseTuple) (hd.continuousOn.mono baseBox_subset_domain)
  obtain ⟨C₂, hC₂⟩ := isCompact_baseBox.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ inverseTuple)) (hdd.continuousOn.mono baseBox_subset_domain)
  refine ⟨max (C₁ + C₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro p hp
  exact (add_le_add (hC₁ p hp) (hC₂ p hp)).trans (le_max_left _ _)

/-- Common rotation of the axes, leaving the independent midpoint offset fixed. -/
def axesRotation (θ : ℝ) : AxesOffset ≃ₗᵢ[ℝ] AxesOffset where
  toLinearEquiv :=
    (((rotation (Circle.exp θ)).toLinearEquiv).prodCongr
      (rotation (Circle.exp θ)).toLinearEquiv).prodCongr (LinearEquiv.refl ℝ Plane)
  norm_map' p := by
    change max (max ‖(Circle.exp θ : ℂ) * p.1.1‖ ‖(Circle.exp θ : ℂ) * p.1.2‖) ‖p.2‖ =
      max (max ‖p.1.1‖ ‖p.1.2‖) ‖p.2‖
    simp only [norm_mul, Circle.norm_coe, one_mul]

theorem axesRotation_apply (θ : ℝ) (p : AxesOffset) :
    axesRotation θ p = ((phase θ * p.1.1, phase θ * p.1.2), p.2) := by
  change (((Circle.exp θ : ℂ) * p.1.1, (Circle.exp θ : ℂ) * p.1.2), p.2) = _
  have hphase : (Circle.exp θ : ℂ) = phase θ := by
    simp only [Circle.coe_exp, phase, mul_comm]
  rw [hphase]

def orientationShift (θ : ℝ) : Parameters := (0, (θ, 0))

theorem positive_orientation_shift (A R φ θ δ : ℝ) :
    positive A R φ (θ + δ) = phase δ * positive A R φ θ := by
  unfold positive
  rw [show θ + δ + φ / 2 = δ + (θ + φ / 2) by ring, ← phase_mul]
  ring

theorem negative_orientation_shift (A R φ θ δ : ℝ) :
    negative A R φ (θ + δ) = phase δ * negative A R φ θ := by
  unfold negative
  rw [show θ + δ - φ / 2 = δ + (θ - φ / 2) by ring, ← phase_mul]
  ring

theorem fromSaddle_orientation_shift (A U V θ δ : ℝ) :
    fromSaddle A U V (θ + δ) =
      (phase δ * (fromSaddle A U V θ).1, phase δ * (fromSaddle A U V θ).2) := by
  dsimp [fromSaddle]
  rw [positive_orientation_shift, negative_orientation_shift]

/-- Exact rotation equivariance of the actual inverse, without an orientation restriction. -/
theorem inverseTuple_orientation_shift (p : Parameters) (δ : ℝ) :
    inverseTuple (p + orientationShift δ) = axesRotation δ (inverseTuple p) := by
  simp only [inverseTuple, orientationShift, Prod.fst_add, Prod.snd_add,
    add_zero, axesRotation_apply,
    fromSaddle_orientation_shift]

/-- Every iterated derivative norm is unchanged under a common orientation shift. -/
theorem norm_iteratedFDeriv_inverseTuple_shift (p : Parameters) (δ : ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n inverseTuple (p + orientationShift δ)‖ =
      ‖iteratedFDeriv ℝ n inverseTuple p‖ := by
  have heq : (fun q => inverseTuple (q + orientationShift δ)) = axesRotation δ ∘ inverseTuple :=
    funext fun q => inverseTuple_orientation_shift q δ
  calc
    ‖iteratedFDeriv ℝ n inverseTuple (p + orientationShift δ)‖ =
        ‖iteratedFDeriv ℝ n (fun q => inverseTuple (q + orientationShift δ)) p‖ :=
      congrArg norm (iteratedFDeriv_comp_add_right n (orientationShift δ) p).symm
    _ = ‖iteratedFDeriv ℝ n (axesRotation δ ∘ inverseTuple) p‖ := by rw [heq]
    _ = ‖iteratedFDeriv ℝ n inverseTuple p‖ :=
      (axesRotation δ).norm_iteratedFDeriv_comp_left inverseTuple p n

theorem inverseTuple_derivative_norm_shift (p : Parameters) (δ : ℝ) :
    ‖fderiv ℝ inverseTuple (p + orientationShift δ)‖ +
        ‖fderiv ℝ (fderiv ℝ inverseTuple) (p + orientationShift δ)‖ =
      ‖fderiv ℝ inverseTuple p‖ + ‖fderiv ℝ (fderiv ℝ inverseTuple) p‖ := by
  have h₁ := norm_iteratedFDeriv_inverseTuple_shift p δ 1
  simp only [norm_iteratedFDeriv_one] at h₁
  have h₂ := norm_iteratedFDeriv_inverseTuple_shift p δ 2
  simp only [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h₂
  exact congrArg₂ (· + ·) h₁ h₂

/-- One inverse-tuple derivative bound works for every common orientation, hence
is independent of the center `θ₀` of the source chart. -/
theorem exists_inverseTuple_uniform_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Parameters, p.1 ∈ smallSaddleBox → ‖p.2.2‖ ≤ 1 / 16 →
      ‖fderiv ℝ inverseTuple p‖ + ‖fderiv ℝ (fderiv ℝ inverseTuple) p‖ ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := exists_inverseTuple_base_derivative_bound
  refine ⟨C, hCpos, ?_⟩
  intro p hp hξ
  let q : Parameters := (p.1, (0, p.2.2))
  have hq : q ∈ baseBox := by
    refine ⟨hp, ?_, ?_⟩
    · constructor <;> linarith [Real.pi_pos]
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hξ
  have heq : q + orientationShift p.2.1 = p := by
    ext <;> simp [q, orientationShift]
  calc
    ‖fderiv ℝ inverseTuple p‖ + ‖fderiv ℝ (fderiv ℝ inverseTuple) p‖ =
        ‖fderiv ℝ inverseTuple (q + orientationShift p.2.1)‖ +
          ‖fderiv ℝ (fderiv ℝ inverseTuple) (q + orientationShift p.2.1)‖ := by rw [heq]
    _ = ‖fderiv ℝ inverseTuple q‖ + ‖fderiv ℝ (fderiv ℝ inverseTuple) q‖ :=
      inverseTuple_derivative_norm_shift q p.2.1
    _ ≤ C := hC q hq

/-- The fixed centered-point linear map controls every inverse-configuration derivative. -/
theorem norm_iteratedFDeriv_inverseConfiguration_le (p : Parameters) (hp : p ∈ domain) (n : ℕ) :
    ‖iteratedFDeriv ℝ n inverseConfiguration p‖ ≤
      ‖pointsCLM‖ * ‖iteratedFDeriv ℝ n inverseTuple p‖ := by
  rw [inverseConfiguration_eq_pointsCLM]
  exact pointsCLM.norm_iteratedFDeriv_comp_left (contDiffAt_inverseTuple p hp)
    (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top))

/-- The actual centered six-dimensional inverse has one first/second derivative
bound on the entire source shape/offset box, uniformly in every common orientation. -/
theorem exists_inverseConfiguration_uniform_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Parameters, p.1 ∈ smallSaddleBox → ‖p.2.2‖ ≤ 1 / 16 →
      ‖fderiv ℝ inverseConfiguration p‖ +
        ‖fderiv ℝ (fderiv ℝ inverseConfiguration) p‖ ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := exists_inverseTuple_uniform_derivative_bound
  refine ⟨max (‖pointsCLM‖ * C) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro p hp hξ
  have hdomain : p ∈ domain :=
    ⟨smallSaddleBox_subset_inverseSaddleDomain hp, mem_univ _⟩
  have h₁ := norm_iteratedFDeriv_inverseConfiguration_le p hdomain 1
  simp only [norm_iteratedFDeriv_one] at h₁
  have h₂ := norm_iteratedFDeriv_inverseConfiguration_le p hdomain 2
  simp only [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h₂
  calc
    ‖fderiv ℝ inverseConfiguration p‖ + ‖fderiv ℝ (fderiv ℝ inverseConfiguration) p‖ ≤
        ‖pointsCLM‖ * ‖fderiv ℝ inverseTuple p‖ +
          ‖pointsCLM‖ * ‖fderiv ℝ (fderiv ℝ inverseTuple) p‖ := add_le_add h₁ h₂
    _ = ‖pointsCLM‖ * (‖fderiv ℝ inverseTuple p‖ +
        ‖fderiv ℝ (fderiv ℝ inverseTuple) p‖) := by ring
    _ ≤ ‖pointsCLM‖ * C := mul_le_mul_of_nonneg_left (hC p hp hξ) (norm_nonneg _)
    _ ≤ max (‖pointsCLM‖ * C) 1 := le_max_left _ _

/-- The inverse-derivative part of (2.5), directly on the paper's A/U/V/ξ box.
There is no orientation-center parameter in the constant: all real θ are covered. -/
theorem source_box_inverse_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ A U V θ : ℝ, ∀ ξ : Plane,
      |A - 1| ≤ 1 / 16 → |U| ≤ 1 / 16 → |V| ≤ 1 / 16 → ‖ξ‖ ≤ 1 / 16 →
        ‖fderiv ℝ inverseConfiguration ((A, U, V), (θ, ξ))‖ +
          ‖fderiv ℝ (fderiv ℝ inverseConfiguration) ((A, U, V), (θ, ξ))‖ ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := exists_inverseConfiguration_uniform_derivative_bound
  refine ⟨C, hCpos, ?_⟩
  intro A U V θ ξ hA hU hV hξ
  have hbox : (A, U, V) ∈ smallSaddleBox := by
    refine ⟨?_, ?_, ?_⟩
    · constructor <;> linarith [(abs_le.mp hA).1, (abs_le.mp hA).2]
    · constructor <;> linarith [(abs_le.mp hU).1, (abs_le.mp hU).2]
    · constructor <;> linarith [(abs_le.mp hV).1, (abs_le.mp hV).2]
  exact hC ((A, U, V), (θ, ξ)) hbox hξ

end EulerLean.Vortex.FullChartSmooth

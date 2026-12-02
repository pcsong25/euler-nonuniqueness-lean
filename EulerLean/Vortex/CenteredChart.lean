import EulerLean.Vortex.LocalChart

/-!
# The local chart on the actual centered four-vortex configuration space

The fixed real linear identification uses the two labeled half separations
and the same-sign midpoint offset. The centered space carries the inherited
finite-product norm; the physical plane remains `ℂ` with its Euclidean norm.
-/

noncomputable section

namespace EulerLean.Vortex.CenteredChart

open Set FullChartSmooth ForwardChart LocalChart

/-- The actual zero-centroid subspace of labeled four-point configurations. -/
def centeredSubspace : Submodule ℝ (Fin 4 → Plane) where
  carrier := {y | ∑ i : Fin 4, y i = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ∑ i : Fin 4, (a + b) i = 0
    change (∑ i : Fin 4, a i) = 0 at ha
    change (∑ i : Fin 4, b i) = 0 at hb
    simp only [Pi.add_apply, Finset.sum_add_distrib, ha, hb, add_zero]
  smul_mem' r y hy := by
    change ∑ i : Fin 4, (r • y) i = 0
    change (∑ i : Fin 4, y i) = 0 at hy
    simp only [Pi.smul_apply, ← Finset.smul_sum, hy, smul_zero]

abbrev CenteredConfigurations := ↥centeredSubspace

-- Fix the inherited normed structures explicitly for nested operator spaces.
instance centeredNormedAddCommGroup : NormedAddCommGroup CenteredConfigurations := inferInstance
instance centeredNormedSpace : NormedSpace ℝ CenteredConfigurations := inferInstance

/-- The genuine affine inverse of the normalized centered-point formula. -/
def axesLinear : (Fin 4 → Plane) →ₗ[ℝ] AxesOffset where
  toFun y := (((y 0 - y 1) / 2, (y 2 - y 3) / 2),
    midpointOffset (y 0) (y 1) (y 2) (y 3))
  map_add' y z := by
    apply Prod.ext
    · apply Prod.ext <;> simp [midpointOffset] <;> ring
    · simp [midpointOffset]
      ring
  map_smul' r y := by
    apply Prod.ext
    · apply Prod.ext <;> simp [Complex.real_smul] <;> ring
    · simp [midpointOffset, Complex.real_smul]
      ring

def axesCLM : (Fin 4 → Plane) →L[ℝ] AxesOffset := axesLinear.toContinuousLinearMap

def pointsCenteredLinear : AxesOffset →ₗ[ℝ] centeredSubspace :=
  pointsLinear.codRestrict centeredSubspace (fun _p => CenteredGeometry.points_sum _ _ _)

def pointsCenteredCLM : AxesOffset →L[ℝ] CenteredConfigurations :=
  pointsCenteredLinear.toContinuousLinearMap

def centeredAxesCLM : CenteredConfigurations →L[ℝ] AxesOffset :=
  axesCLM.comp centeredSubspace.subtypeL

theorem axes_points (q : AxesOffset) : axesCLM (pointsCLM q) = q := by
  exact Prod.ext
    (Prod.ext (CenteredGeometry.points_positive_half_separation q.2 q.1.1 q.1.2)
      (CenteredGeometry.points_negative_half_separation q.2 q.1.1 q.1.2))
    (CenteredGeometry.points_midpointOffset q.2 q.1.1 q.1.2)

theorem points_axes_centered (y : CenteredConfigurations) :
    pointsCenteredCLM (centeredAxesCLM y) = y := by
  apply Subtype.ext
  apply CenteredGeometry.points_recover_centered y.val
  have hy := y.property
  change (∑ i : Fin 4, y.val i) = 0 at hy
  simpa [Fin.sum_univ_succ, add_assoc] using hy

/-- The six-real-variable linear identification is an actual continuous linear equivalence. -/
def axesEquiv : CenteredConfigurations ≃L[ℝ] AxesOffset where
  toLinearMap := centeredAxesCLM.toLinearMap
  invFun := pointsCenteredCLM
  left_inv := points_axes_centered
  right_inv := axes_points
  continuous_toFun := centeredAxesCLM.continuous
  continuous_invFun := pointsCenteredCLM.continuous

def forwardCentered (θ₀ : ℝ) (y : CenteredConfigurations) : Parameters :=
  forward θ₀ (axesEquiv y)

def inverseCentered (p : Parameters) : CenteredConfigurations :=
  pointsCenteredCLM (inverseTuple p)

theorem inverseCentered_val (p : Parameters) :
    (inverseCentered p).val = inverseConfiguration p := rfl

def physicalDomain (θ₀ : ℝ) : Set CenteredConfigurations :=
  axesEquiv ⁻¹' LocalChart.physicalDomain θ₀

theorem isOpen_physicalDomain (θ₀ : ℝ) : IsOpen (physicalDomain θ₀) :=
  axesEquiv.continuous.isOpen_preimage _ (LocalChart.isOpen_physicalDomain θ₀)

theorem forwardCentered_mem (θ₀ : ℝ) (y : CenteredConfigurations)
    (hy : y ∈ physicalDomain θ₀) : forwardCentered θ₀ y ∈ parameterDomain θ₀ :=
  forward_mem_parameterDomain θ₀ (axesEquiv y) hy

theorem inverseCentered_mem (θ₀ : ℝ) (p : Parameters)
    (hp : p ∈ parameterDomain θ₀) : inverseCentered p ∈ physicalDomain θ₀ := by
  change axesEquiv (pointsCenteredCLM (inverseTuple p)) ∈ LocalChart.physicalDomain θ₀
  change axesCLM (pointsCLM (inverseTuple p)) ∈ LocalChart.physicalDomain θ₀
  rw [axes_points]
  exact inverseTuple_mem_physicalDomain θ₀ p hp

theorem inverseCentered_forwardCentered (θ₀ : ℝ) (y : CenteredConfigurations)
    (hy : y ∈ physicalDomain θ₀) : inverseCentered (forwardCentered θ₀ y) = y := by
  change pointsCenteredCLM (inverseTuple (forward θ₀ (axesEquiv y))) = y
  rw [inverseTuple_forward θ₀ (axesEquiv y) hy]
  exact points_axes_centered y

theorem forwardCentered_inverseCentered (θ₀ : ℝ) (p : Parameters)
    (hp : p ∈ parameterDomain θ₀) : forwardCentered θ₀ (inverseCentered p) = p := by
  change forward θ₀ (axesEquiv (pointsCenteredCLM (inverseTuple p))) = p
  change forward θ₀ (axesCLM (pointsCLM (inverseTuple p))) = p
  rw [axes_points]
  exact forward_inverseTuple_of_parameterDomain θ₀ p hp

theorem contDiffOn_forwardCentered (θ₀ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (forwardCentered θ₀) (physicalDomain θ₀) :=
  (contDiffOn_forward_physicalDomain θ₀).comp axesEquiv.contDiff.contDiffOn
    (fun _ hy => hy)

theorem contDiffOn_inverseCentered (θ₀ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) inverseCentered (parameterDomain θ₀) :=
  pointsCenteredCLM.contDiff.comp_contDiffOn (contDiffOn_inverseTuple_parameterDomain θ₀)

/-- The source chart on the actual six-dimensional centered configuration subspace. -/
def chart (θ₀ : ℝ) : OpenPartialHomeomorph CenteredConfigurations Parameters where
  toFun := forwardCentered θ₀
  invFun := inverseCentered
  source := physicalDomain θ₀
  target := parameterDomain θ₀
  map_source' := forwardCentered_mem θ₀
  map_target' := inverseCentered_mem θ₀
  left_inv' := inverseCentered_forwardCentered θ₀
  right_inv' := forwardCentered_inverseCentered θ₀
  continuousOn_toFun := (contDiffOn_forwardCentered θ₀).continuousOn
  continuousOn_invFun := (contDiffOn_inverseCentered θ₀).continuousOn
  open_source := isOpen_physicalDomain θ₀
  open_target := isOpen_parameterDomain θ₀

/-- The fixed identification controls every forward derivative by its operator norm. -/
theorem norm_iteratedFDeriv_forwardCentered_le (θ₀ : ℝ) (y : CenteredConfigurations) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (forwardCentered θ₀) y‖ ≤
      ‖iteratedFDeriv ℝ n (forward θ₀) (axesEquiv y)‖ * ‖centeredAxesCLM‖ ^ n := by
  have h := axesEquiv.iteratedFDerivWithin_comp_right (forward θ₀)
    uniqueDiffOn_univ (mem_univ (axesEquiv y)) n
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ n (forwardCentered θ₀) y = _ at h
  rw [h]
  have heq : axesEquiv.toContinuousLinearMap = centeredAxesCLM := by
    apply ContinuousLinearMap.ext
    intro y
    rfl
  rw [heq]
  simpa using ((iteratedFDeriv ℝ n (forward θ₀) (axesEquiv y)).norm_compContinuousLinearMap_le
    (fun _ => centeredAxesCLM))

theorem norm_iteratedFDeriv_inverseCentered_le (p : Parameters)
    (hp : p ∈ FullChartSmooth.domain) (n : ℕ) :
    ‖iteratedFDeriv ℝ n inverseCentered p‖ ≤
      ‖pointsCenteredCLM‖ * ‖iteratedFDeriv ℝ n inverseTuple p‖ :=
  pointsCenteredCLM.norm_iteratedFDeriv_comp_left (contDiffAt_inverseTuple p hp)
    (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top))

/-- The actual forward first/second derivative bound after the fixed centered identification,
with one constant for every real orientation center. -/
theorem source_box_forwardCentered_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ θ₀ : ℝ, ∀ p : Parameters,
      p.1 ∈ smallSaddleBox → |p.2.1 - θ₀| ≤ Real.pi / 8 → ‖p.2.2‖ ≤ 1 / 16 →
        ‖fderiv ℝ (forwardCentered θ₀) (inverseCentered p)‖ +
          ‖fderiv ℝ (fderiv ℝ (forwardCentered θ₀)) (inverseCentered p)‖ ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := source_box_forward_derivative_bound
  let K := max ‖centeredAxesCLM‖ (‖centeredAxesCLM‖ ^ 2)
  have hK : 0 ≤ K := le_trans (norm_nonneg centeredAxesCLM) (le_max_left _ _)
  refine ⟨max (C * K) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro θ₀ p hp hθ hξ
  have h₁ := norm_iteratedFDeriv_forwardCentered_le θ₀ (inverseCentered p) 1
  have h₂ := norm_iteratedFDeriv_forwardCentered_le θ₀ (inverseCentered p) 2
  have heq : axesEquiv (inverseCentered p) = inverseTuple p := axes_points _
  rw [heq] at h₁ h₂
  simp only [norm_iteratedFDeriv_one, pow_one] at h₁
  simp only [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h₂
  calc
    _ ≤ ‖fderiv ℝ (forward θ₀) (inverseTuple p)‖ * K +
        ‖fderiv ℝ (fderiv ℝ (forward θ₀)) (inverseTuple p)‖ * K :=
      add_le_add (h₁.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)))
        (h₂.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)))
    _ = (‖fderiv ℝ (forward θ₀) (inverseTuple p)‖ +
        ‖fderiv ℝ (fderiv ℝ (forward θ₀)) (inverseTuple p)‖) * K := by ring
    _ ≤ C * K := mul_le_mul_of_nonneg_right (hC θ₀ p hp hθ hξ) hK
    _ ≤ max (C * K) 1 := le_max_left _ _

theorem source_box_inverseCentered_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Parameters,
      p.1 ∈ smallSaddleBox → ‖p.2.2‖ ≤ 1 / 16 →
        ‖fderiv ℝ inverseCentered p‖ ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := exists_inverseTuple_uniform_derivative_bound
  refine ⟨max (‖pointsCenteredCLM‖ * C) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro p hp hξ
  have hd : p ∈ FullChartSmooth.domain :=
    ⟨smallSaddleBox_subset_inverseSaddleDomain hp, mem_univ _⟩
  have h₁ := norm_iteratedFDeriv_inverseCentered_le p hd 1
  simp only [norm_iteratedFDeriv_one] at h₁
  have hbound : ‖fderiv ℝ inverseTuple p‖ ≤ C :=
    (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ inverseTuple) p))).trans (hC p hp hξ)
  exact h₁.trans ((mul_le_mul_of_nonneg_left hbound (norm_nonneg pointsCenteredCLM)).trans
    (le_max_left _ _))

/-- The source (2.5) chart, inverse, and three derivative estimates share one constant
independent of `θ₀`, on the unchanged closed source box. -/
theorem source_box_chart_bounds :
    ∃ Cch : ℝ, 0 < Cch ∧ ∀ θ₀ : ℝ, ∀ p : Parameters,
      p.1 ∈ smallSaddleBox → |p.2.1 - θ₀| ≤ Real.pi / 8 → ‖p.2.2‖ ≤ 1 / 16 →
        inverseCentered p ∈ physicalDomain θ₀ ∧
        forwardCentered θ₀ (inverseCentered p) = p ∧
        ‖fderiv ℝ (forwardCentered θ₀) (inverseCentered p)‖ +
          ‖fderiv ℝ (fderiv ℝ (forwardCentered θ₀)) (inverseCentered p)‖ +
          ‖fderiv ℝ inverseCentered p‖ ≤ Cch := by
  obtain ⟨Cf, hCfpos, hCf⟩ := source_box_forwardCentered_derivative_bound
  obtain ⟨Ci, hCipos, hCi⟩ := source_box_inverseCentered_derivative_bound
  refine ⟨Cf + Ci, add_pos hCfpos hCipos, ?_⟩
  intro θ₀ p hp hθ hξ
  have hd := source_box_mem_parameterDomain θ₀ p hp hθ
  exact ⟨inverseCentered_mem θ₀ p hd, forwardCentered_inverseCentered θ₀ p hd,
    add_le_add (hCf θ₀ p hp hθ hξ) (hCi p hp hξ)⟩

end EulerLean.Vortex.CenteredChart

import EulerLean.Euler.CanonicalLogLipschitz
import EulerLean.Vortex.Conservation
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Actual internal-kernel cancellations for bounded patch densities

Source: Section 7.1, PDF pp.75,77,80, in the proof of Lemma 3.2
(statement pp.24–25). Absolute joint integrability is proved before Fubini
and kernel symmetrization. The real densities need not be smooth or positive;
the results therefore apply to nonnegative bounded compactly supported patch
densities. The kernel is exactly x⊥/|x|², extended by zero at the origin.

These are fixed-time spatial integral identities. Differentiating transported
moments, the corrected logarithmic energy, the adapted 24th moment, and the
support comparison remain separate obligations.
-/

noncomputable section

namespace EulerLean.Patch.KernelMoment

open Set Filter MeasureTheory EulerLean.Euler

/-- The genuine joint density of the canonical internal interaction. -/
def interactionDensity (μ ν : Plane → ℝ) (p : Plane × Plane) : Plane :=
  (μ p.1 * ν p.2) • kernel (p.1 - p.2)

/-- Absolute Fubini integrability follows from L1/L∞ density and the actual
locally integrable singular kernel; it is not a cancellation hypothesis. -/
theorem integrable_interactionDensity {μ ν : Plane → ℝ}
    (hμ : MemLp μ 1 volume) (hμtop : MemLp μ ⊤ volume) (hν : MemLp ν 1 volume) :
    Integrable (interactionDensity μ ν)
      ((volume : Measure Plane).prod (volume : Measure Plane)) := by
  let nearKernel : Plane → Plane := (Metric.ball (0 : Plane) 1).indicator kernel
  let C : ℝ := (eLpNorm μ ⊤ volume).toReal
  have hμint := memLp_one_iff_integrable.mp hμ
  have hνint := memLp_one_iff_integrable.mp hν
  have hnear : Integrable nearKernel volume :=
    (integrableOn_kernel_ball 1).integrable_indicator Metric.isOpen_ball.measurableSet
  have hnear_prod : Integrable
      (fun p : Plane × Plane => C * (‖nearKernel (p.1 - p.2)‖ * ‖ν p.2‖))
      ((volume : Measure Plane).prod (volume : Measure Plane)) :=
    ((measurePreserving_sub_prod (volume : Measure Plane) (volume : Measure Plane)).integrable_comp_of_integrable
      (hnear.norm.mul_prod hνint.norm)).const_mul C
  have hfar_prod : Integrable (fun p : Plane × Plane => ‖μ p.1‖ * ‖ν p.2‖)
      ((volume : Measure Plane).prod (volume : Measure Plane)) := hμint.norm.mul_prod hνint.norm
  have hmeas : AEStronglyMeasurable (interactionDensity μ ν)
      ((volume : Measure Plane).prod (volume : Measure Plane)) :=
    (hμ.aestronglyMeasurable.comp_fst.mul hν.aestronglyMeasurable.comp_snd).smul
      (measurable_kernel.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hbound : ∀ᵐ p ∂((volume : Measure Plane).prod (volume : Measure Plane)), ‖μ p.1‖ ≤ C :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Plane))
      (ν := (volume : Measure Plane))).ae (norm_ae_le_eLpNorm_top_toReal hμtop)
  apply (hnear_prod.add hfar_prod).mono' hmeas
  filter_upwards [hbound] with p hp
  rw [interactionDensity, norm_smul, norm_mul]
  change ‖μ p.1‖ * ‖ν p.2‖ * ‖kernel (p.1 - p.2)‖ ≤
    C * (‖nearKernel (p.1 - p.2)‖ * ‖ν p.2‖) + ‖μ p.1‖ * ‖ν p.2‖
  by_cases hk : p.1 - p.2 ∈ Metric.ball (0 : Plane) 1
  · have hv : nearKernel (p.1 - p.2) = kernel (p.1 - p.2) := indicator_of_mem hk kernel
    calc
      _ ≤ C * ‖ν p.2‖ * ‖kernel (p.1 - p.2)‖ := by gcongr
      _ = C * (‖nearKernel (p.1 - p.2)‖ * ‖ν p.2‖) := by rw [hv]; ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hv : nearKernel (p.1 - p.2) = 0 := indicator_of_notMem hk kernel
    have hK : ‖kernel (p.1 - p.2)‖ ≤ 1 :=
      norm_kernel_le_one_of_one_le (le_of_not_gt (fun h => hk (by
        simpa only [Metric.mem_ball, dist_zero_right] using h)))
    calc
      _ ≤ ‖μ p.1‖ * ‖ν p.2‖ * 1 := by gcongr
      _ = _ := by rw [hv, norm_zero, zero_mul, mul_zero, zero_add, mul_one]

theorem interactionDensity_swap (μ ν : Plane → ℝ) (p : Plane × Plane) :
    interactionDensity ν μ p.swap = -interactionDensity μ ν p := by
  change (ν p.2 * μ p.1) • kernel (p.2 - p.1) = -((μ p.1 * ν p.2) • kernel (p.1 - p.2))
  rw [show p.2 - p.1 = -(p.1 - p.2) by abel, kernel_neg, smul_neg]
  rw [mul_comm]

/-- The two actual mutual averages are negatives of each other. In a
neutral pair their opposite circulation signs make the centroid velocities
agree. The double integrals have the preceding absolute-integrability proof. -/
theorem integral_interactionDensity_swap {μ ν : Plane → ℝ}
    (hμ : MemLp μ 1 volume) (hμtop : MemLp μ ⊤ volume)
    (hν : MemLp ν 1 volume) (hνtop : MemLp ν ⊤ volume) :
    (∫ p : Plane × Plane, interactionDensity ν μ p ∂volume.prod volume) =
      -(∫ p : Plane × Plane, interactionDensity μ ν p ∂volume.prod volume) := by
  have hμν := integrable_interactionDensity hμ hμtop hν
  have hνμ := integrable_interactionDensity hν hνtop hμ
  calc
    _ = ∫ p : Plane × Plane, interactionDensity ν μ p.swap ∂volume.prod volume :=
      (integral_prod_swap (interactionDensity ν μ)).symm
    _ = ∫ p : Plane × Plane, -interactionDensity μ ν p ∂volume.prod volume := by
      apply integral_congr_ae
      exact Eventually.of_forall (interactionDensity_swap μ ν)
    _ = _ := integral_neg _

/-- The self-induced centroid average is genuinely zero, with no regularity
assumption on the density beyond L1/L∞. -/
theorem integral_self_interactionDensity_eq_zero {μ : Plane → ℝ}
    (hμ : MemLp μ 1 volume) (hμtop : MemLp μ ⊤ volume) :
    (∫ p : Plane × Plane, interactionDensity μ μ p ∂volume.prod volume) = 0 := by
  have h := integral_interactionDensity_swap hμ hμtop hμ hμtop
  linear_combination (1 / 2 : ℂ) * h

theorem integral_interactionDensity_right (μ ν : Plane → ℝ) (x : Plane) :
    (∫ y : Plane, interactionDensity μ ν (x, y)) = μ x • canonicalVelocity ν x := by
  simp only [interactionDensity, ← smul_smul, integral_smul, canonicalVelocity]

/-- The actual canonical convolution has no internal contribution to the
centroid velocity. Integrability of this outer average is also a conclusion. -/
theorem canonical_self_centroid_cancellation {μ : Plane → ℝ}
    (hμ : MemLp μ 1 volume) (hμtop : MemLp μ ⊤ volume) :
    Integrable (fun x : Plane => μ x • canonicalVelocity μ x) volume ∧
      (∫ x : Plane, μ x • canonicalVelocity μ x) = 0 := by
  have hprod := integrable_interactionDensity hμ hμtop hμ
  have heq : (fun x : Plane => ∫ y : Plane, interactionDensity μ μ (x, y)) =
      (fun x : Plane => μ x • canonicalVelocity μ x) := by
    funext x
    exact integral_interactionDensity_right μ μ x
  refine ⟨by rw [← heq]; exact hprod.integral_prod_left, ?_⟩
  rw [← heq, ← integral_prod _ hprod]
  exact integral_self_interactionDensity_eq_zero hμ hμtop

/-- The true centered quadratic-moment integrand before symmetrization. -/
def quadraticDensity (μ : Plane → ℝ) (b : Plane) (p : Plane × Plane) : ℝ :=
  inner ℝ (p.1 - b) (interactionDensity μ μ p)

/-- Radial orthogonality cancels the symmetrized quadratic kernel exactly,
including the zero-extended value on the diagonal. -/
theorem quadraticDensity_swap (μ : Plane → ℝ) (b : Plane) (p : Plane × Plane) :
    quadraticDensity μ b p.swap = -quadraticDensity μ b p := by
  change inner ℝ (p.2 - b) (interactionDensity μ μ p.swap) =
    -inner ℝ (p.1 - b) (interactionDensity μ μ p)
  rw [interactionDensity_swap, inner_neg_right]
  have horth : inner ℝ (p.1 - p.2) (interactionDensity μ μ p) = 0 := by
    simp only [interactionDensity, real_inner_smul_right, Vortex.inner_self_kernel, mul_zero]
  have hdiff : inner ℝ (p.1 - b) (interactionDensity μ μ p) -
      inner ℝ (p.2 - b) (interactionDensity μ μ p) = 0 := by
    rw [← inner_sub_left, show (p.1 - b) - (p.2 - b) = p.1 - p.2 by abel]
    exact horth
  linarith

/-- Compact support makes the additional centered linear weight bounded on
the density support. Thus the unsymmetrized singular quadratic integrand is
absolutely integrable, not merely its algebraically canceled version. -/
theorem integrable_quadraticDensity {μ : Plane → ℝ}
    (hμ : MemLp μ 1 volume) (hμtop : MemLp μ ⊤ volume)
    (hc : HasCompactSupport μ) (b : Plane) :
    Integrable (quadraticDensity μ b)
      ((volume : Measure Plane).prod (volume : Measure Plane)) := by
  have hprod := integrable_interactionDensity hμ hμtop hμ
  obtain ⟨R, hR, hsupport⟩ := hc.isCompact.isBounded.subset_ball_lt (0 : ℝ) b
  have hmeas : AEStronglyMeasurable (quadraticDensity μ b)
      ((volume : Measure Plane).prod (volume : Measure Plane)) :=
    ((measurable_fst.sub measurable_const).aestronglyMeasurable).inner
      hprod.aestronglyMeasurable
  apply (hprod.norm.const_mul R).mono' hmeas
  exact Eventually.of_forall fun p => by
    by_cases hp : μ p.1 = 0
    · simp only [quadraticDensity, interactionDensity, hp, zero_mul, zero_smul,
        inner_zero_right, norm_zero, mul_zero, le_refl]
    · have hmem : p.1 ∈ tsupport μ := subset_tsupport μ hp
      have hxb' : ‖p.1 - b‖ < R := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hsupport hmem
      have hxb : ‖p.1 - b‖ ≤ R := hxb'.le
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hxb (norm_nonneg _))

theorem integral_quadraticDensity_eq_zero {μ : Plane → ℝ}
    (hμ : MemLp μ 1 volume) (hμtop : MemLp μ ⊤ volume)
    (hc : HasCompactSupport μ) (b : Plane) :
    (∫ p : Plane × Plane, quadraticDensity μ b p ∂volume.prod volume) = 0 := by
  have hint := integrable_quadraticDensity hμ hμtop hc b
  have hneg : (∫ p : Plane × Plane, quadraticDensity μ b p ∂volume.prod volume) =
      -(∫ p : Plane × Plane, quadraticDensity μ b p ∂volume.prod volume) := by
    calc
      _ = ∫ p : Plane × Plane, quadraticDensity μ b p.swap ∂volume.prod volume :=
        (integral_prod_swap (quadraticDensity μ b)).symm
      _ = ∫ p : Plane × Plane, -quadraticDensity μ b p ∂volume.prod volume := by
        exact integral_congr_ae (Eventually.of_forall (quadraticDensity_swap μ b))
      _ = _ := integral_neg _
  linarith

theorem integral_quadraticDensity_right {μ : Plane → ℝ}
    (hμ : MemLp μ 1 volume) (hμtop : MemLp μ ⊤ volume) (b x : Plane) :
    (∫ y : Plane, quadraticDensity μ b (x, y)) =
      μ x * inner ℝ (x - b) (canonicalVelocity μ x) := by
  have hrow : Integrable (fun y : Plane => interactionDensity μ μ (x, y)) volume := by
    apply ((integrable_vorticity_smul_kernel_of_memLp_one_top hμ hμtop x).smul (μ x)).congr
    exact Eventually.of_forall fun y => by
      simp only [Pi.smul_apply, interactionDensity, smul_smul]
  change (∫ y : Plane, inner ℝ (x - b) (interactionDensity μ μ (x, y))) = _
  rw [integral_inner hrow, integral_interactionDensity_right, real_inner_smul_right]

/-- The actual self-induced canonical velocity has zero centered quadratic
moment contribution, about every fixed center b. Together with the preceding
centroid cancellation this is the internal variance cancellation used by
Section 7.1. No material differentiation or concentration bound is assumed. -/
theorem canonical_self_quadratic_cancellation {μ : Plane → ℝ}
    (hμ : MemLp μ 1 volume) (hμtop : MemLp μ ⊤ volume)
    (hc : HasCompactSupport μ) (b : Plane) :
    Integrable (fun x : Plane => μ x * inner ℝ (x - b) (canonicalVelocity μ x)) volume ∧
      (∫ x : Plane, μ x * inner ℝ (x - b) (canonicalVelocity μ x)) = 0 := by
  have hprod := integrable_quadraticDensity hμ hμtop hc b
  have heq : (fun x : Plane => ∫ y : Plane, quadraticDensity μ b (x, y)) =
      (fun x : Plane => μ x * inner ℝ (x - b) (canonicalVelocity μ x)) := by
    funext x
    exact integral_quadraticDensity_right hμ hμtop b x
  refine ⟨by rw [← heq]; exact hprod.integral_prod_left, ?_⟩
  rw [← heq, ← integral_prod _ hprod]
  exact integral_quadraticDensity_eq_zero hμ hμtop hc b

end EulerLean.Patch.KernelMoment

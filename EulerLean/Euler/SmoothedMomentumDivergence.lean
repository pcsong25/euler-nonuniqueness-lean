import EulerLean.Euler.SmoothedTimeMomentum
import EulerLean.Euler.ConvolutionDirectionalDerivative
import EulerLean.Euler.TensorMomentumTests
import EulerLean.Euler.PoissonTimeTesting
import EulerLean.Euler.BoundedEulerWeakTransport
import EulerLean.Euler.SmoothedResidualDifferentiation
import EulerLean.Euler.ResidualTensorPairing

/-!
# Genuine zero divergence of the constructed smoothed momentum residual

Reflected smooth tests retain their actual Hessian and Laplacian. The
two physical coordinate momentum tests combine to the exact linear
divergence pairing and the pressure/velocity Poisson pairing.
-/

noncomputable section

namespace EulerLean.Euler.SmoothedMomentumDivergence

open Set Filter MeasureTheory WeakEquation BoundedEulerTimeAverages
open TensorMomentumTests ConvolutionDirectionalDerivative
open scoped ENNReal Topology

theorem hessian_reflectedKernel {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (x y v w : Plane) :
    fderiv ℝ (fderiv ℝ (reflectedKernel ρ x)) y v w =
      fderiv ℝ (fderiv ℝ ρ) (x - y) v w := by
  have heq : fderiv ℝ (reflectedKernel ρ x) = fun z => -(fderiv ℝ ρ (x - z)) :=
    funext (fderiv_reflectedKernel hρ x)
  have hD : Differentiable ℝ (fderiv ℝ ρ) :=
    (contDiff_infty_iff_fderiv.mp hρ).2.differentiable (by simp)
  have hd := ((hD (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id y))).neg
  rw [heq]
  have hd' : HasFDerivAt (fun z : Plane => -(fderiv ℝ ρ (x - z)))
      (-((fderiv ℝ (fderiv ℝ ρ) (x - y)).comp
        (0 - ContinuousLinearMap.id ℝ Plane))) y := by convert! hd using 1
  rw [hd'.fderiv]
  simp

theorem laplacian_reflectedKernel {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (x y : Plane) : Laplacian.laplacian (reflectedKernel ρ x) y = Laplacian.laplacian ρ (x - y) := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hessian_reflectedKernel hρ, hessian_reflectedKernel hρ]

/-- The sum of the two actual coordinate tensor-test densities, with the
physical reflection signs and the actual second derivative of rho. -/
theorem sum_coordinate_tensor_densities (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x : Plane) (z : ℝ × Plane) :
    momentumDensity u P (vectorTest h (directionalKernel ρ 1) x 1) z +
      momentumDensity u P (vectorTest h (directionalKernel ρ Complex.I) x Complex.I) z =
        deriv h z.1 * fderiv ℝ ρ (x - z.2) (u z.1 z.2) -
          h z.1 * (P z.1 z.2 * Laplacian.laplacian ρ (x - z.2) +
            fderiv ℝ (fderiv ℝ ρ) (x - z.2) (u z.1 z.2) (u z.1 z.2)) := by
  rw [momentumDensity_vectorTest u P hh (contDiff_directionalKernel hρ 1),
    momentumDensity_vectorTest u P hh (contDiff_directionalKernel hρ Complex.I)]
  have hD (v y w : Plane) : fderiv ℝ (directionalKernel ρ v) y w =
      fderiv ℝ (fderiv ℝ ρ) y w v := by
    convert! SmoothedResidualDifferentiation.fderiv_directionalKernel_apply hρ y v w using 1
  simp only [hD, directionalKernel]
  have hv : u z.1 z.2 = (u z.1 z.2).re • (1 : Plane) + (u z.1 z.2).im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hlin : fderiv ℝ ρ (x - z.2) (u z.1 z.2) =
      (u z.1 z.2).re * fderiv ℝ ρ (x - z.2) 1 +
        (u z.1 z.2).im * fderiv ℝ ρ (x - z.2) Complex.I :=
    ConvectionIntegration.fderiv_apply_coordinates _ _ _
  have hquad : fderiv ℝ (fderiv ℝ ρ) (x - z.2) (u z.1 z.2) (u z.1 z.2) =
      (u z.1 z.2).re * fderiv ℝ (fderiv ℝ ρ) (x - z.2) (u z.1 z.2) 1 +
        (u z.1 z.2).im * fderiv ℝ (fderiv ℝ ρ) (x - z.2) (u z.1 z.2) Complex.I := by
    simpa only [map_add, map_smul, smul_eq_mul] using
      congrArg (fun v => fderiv ℝ (fderiv ℝ ρ) (x - z.2) (u z.1 z.2) v) hv
  rw [hlin, hquad, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp [Complex.inner]
  ring

section Construction

variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
  {X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))

include h1 hTop hsupport hX

theorem linear_pairing_zero {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hhs : tsupport h ⊆ Ioo (0 : ℝ) 1)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun z : ℝ × Plane => deriv h z.1 * fderiv ℝ ρ (x - z.2)
      (BoundedEulerFlow.field w₀ R X z.1 z.2)) spacetimeVolume ∧
      (∫ z : ℝ × Plane, deriv h z.1 * fderiv ℝ ρ (x - z.2)
        (BoundedEulerFlow.field w₀ R X z.1 z.2) ∂spacetimeVolume) = 0 := by
  have hdh : ContDiff ℝ (⊤ : ℕ∞) (deriv h) := hh.deriv'
  have htst := isInteriorTest_scalarTest hdh hhc.deriv (tsupport_deriv_subset.trans hhs) hρ hc x
  have hdiv := BoundedEulerWeakTransport.isWeaklyDivergenceFree h1 hTop hsupport hX
  have heq : divergenceDensity (BoundedEulerFlow.field w₀ R X) (scalarTest (deriv h) ρ x) =
      fun z => -(deriv h z.1 * fderiv ℝ ρ (x - z.2) (BoundedEulerFlow.field w₀ R X z.1 z.2)) :=
    funext fun z => spatial_derivative_scalarTest hdh hρ x z _
  have hi := hdiv.tested_integrable _ htst
  have hz := hdiv.divergence_eq _ htst
  rw [heq] at hi hz
  refine ⟨hi.neg.congr (Eventually.of_forall fun z => neg_neg _), ?_⟩
  rw [integral_neg] at hz
  linarith

theorem nonlinear_pairing_zero {P : ℝ → Plane → ℝ}
    (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P)
    {h : ℝ → ℝ} (hh : Integrable h timeMeasure)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun z : ℝ × Plane => h z.1 *
      (P z.1 z.2 * Laplacian.laplacian ρ (x - z.2) + fderiv ℝ (fderiv ℝ ρ) (x - z.2)
        (BoundedEulerFlow.field w₀ R X z.1 z.2) (BoundedEulerFlow.field w₀ R X z.1 z.2))) spacetimeVolume ∧
      (∫ z : ℝ × Plane, h z.1 *
        (P z.1 z.2 * Laplacian.laplacian ρ (x - z.2) + fderiv ℝ (fderiv ℝ ρ) (x - z.2)
          (BoundedEulerFlow.field w₀ R X z.1 z.2) (BoundedEulerFlow.field w₀ R X z.1 z.2))
        ∂spacetimeVolume) = 0 := by
  let M := (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal 3) volume).toReal
  have h4 := memLp_four_field_and_bound h1 hTop hsupport hX (q := 3) (by norm_num) (le_refl M)
  have hU : AEStronglyMeasurable (Function.uncurry (BoundedEulerFlow.field w₀ R X))
      (timeMeasure.prod volume) := by
    rw [← Flow.spacetimeVolume_eq_restrictedTime_prod]
    exact BoundedEulerTransport.velocity_measurable h1 hTop hsupport hX
  have hp := PoissonTimeTesting.weighted_poisson hP hU
    (CanonicalFarIntegrability.l4Bound_pos _ _ _).le h4
    (contDiff_reflectedKernel hρ x) (hasCompactSupport_reflectedKernel hc x) hh
  simp_rw [laplacian_reflectedKernel hρ, hessian_reflectedKernel hρ] at hp
  refine ⟨?_, ?_⟩
  · rw [Flow.spacetimeVolume_eq_restrictedTime_prod]
    convert! hp.1.add hp.2.1 using 1
    funext z
    simp only [Pi.add_apply, mul_add]
  · simpa only [Flow.spacetimeVolume_eq_restrictedTime_prod] using hp.2.2.2

theorem integral_sum_coordinate_tensor_densities_eq_zero {P : ℝ → Plane → ℝ}
    (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hhs : tsupport h ⊆ Ioo (0 : ℝ) 1)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    (∫ z : ℝ × Plane,
      (momentumDensity (BoundedEulerFlow.field w₀ R X) P (vectorTest h (directionalKernel ρ 1) x 1) z +
        momentumDensity (BoundedEulerFlow.field w₀ R X) P
          (vectorTest h (directionalKernel ρ Complex.I) x Complex.I) z) ∂spacetimeVolume) = 0 := by
  have hl := linear_pairing_zero h1 hTop hsupport hX hh hhc hhs hρ hc x
  have hn := nonlinear_pairing_zero h1 hTop hsupport hX hP
    ((hh.continuous.integrable_of_hasCompactSupport hhc).mono_measure Measure.restrict_le_self) hρ hc x
  simp_rw [sum_coordinate_tensor_densities _ _ hh hρ]
  rw [integral_sub hl.1 hn.1, hl.2, hn.2, sub_self]

/-- The constructed residual has zero actual classical divergence, obtained
from the genuine derivative/test pairing and the tested Poisson equation. -/
theorem divergence_residual_eq_zero {P : ℝ → Plane → ℝ}
    (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hhs : tsupport h ⊆ Ioo (0 : ℝ) 1)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    LinearMap.trace ℝ Plane
      (fderiv ℝ (SmoothedTimeMomentum.residual (BoundedEulerFlow.field w₀ R X) P h ρ) x) = 0 := by
  have h₁ := ResidualTensorPairing.inner_fderiv_residual_eq_momentum
    h1 hTop hsupport hX hP hh hhc hρ hc x 1 1
  have hI := ResidualTensorPairing.inner_fderiv_residual_eq_momentum
    h1 hTop hsupport hX hP hh hhc hρ hc x Complex.I Complex.I
  have hzero := integral_sum_coordinate_tensor_densities_eq_zero
    h1 hTop hsupport hX hP hh hhc hhs hρ hc x
  rw [JacobianArea.trace_coordinates]
  have he₁ := h₁.2
  have heI := hI.2
  simp [Complex.inner] at he₁ heI
  rw [he₁, heI, ← integral_add h₁.1 hI.1]
  exact hzero

end Construction

end EulerLean.Euler.SmoothedMomentumDivergence

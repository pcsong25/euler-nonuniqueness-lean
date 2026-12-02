import EulerLean.Euler.L2PressurePoisson
import EulerLean.Foundation.PlaneMeasure
import EulerLean.Euler.CanonicalFarIntegrability
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The actual L2 pressure in the physical Euclidean plane

The audited real linear isometry carries complex-plane volume to Euclidean
two-dimensional volume. Actual C∞ chain rules identify both the scalar
Laplacian and the quadratic Hessian test after this change of coordinates.
All tested integrabilities are transferred along the measure-preserving
isometry before the integral identities are used.

This is a spatial L2 weak-Poisson construction from actual L4 velocity.
There is no 2π factor in this pressure equation. No momentum equation,
source L3 pressure estimate, or general-q singular-integral estimate is claimed.
-/

noncomputable section

namespace EulerLean.Euler.CanonicalL2Pressure

open MeasureTheory PlaneMeasure
open scoped ENNReal

abbrev Space := EuclideanSpace ℝ (Fin 2)

def coordinateVelocity (u : Plane → Plane) (y : Space) : Space :=
  euclideanCoordinates (u (euclideanCoordinates.symm y))

theorem memLp_coordinateVelocity {u : Plane → Plane} (hu : MemLp u 4 volume) :
    MemLp (coordinateVelocity u) 4 volume :=
  euclideanCoordinates.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
    (hu.comp_measurePreserving euclideanCoordinates_symm_measurePreserving)

theorem eLpNorm_coordinateVelocity {u : Plane → Plane} (hu : MemLp u 4 volume) :
    eLpNorm (coordinateVelocity u) 4 volume = eLpNorm u 4 volume := by
  calc
    eLpNorm (coordinateVelocity u) 4 volume =
        eLpNorm (u ∘ euclideanCoordinates.symm) 4 volume :=
      eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun _ => euclideanCoordinates.norm_map _)
    _ = _ := eLpNorm_comp_measurePreserving hu.aestronglyMeasurable
      euclideanCoordinates_symm_measurePreserving

def pressure {u : Plane → Plane} (hu : MemLp u 4 volume) (x : Plane) : ℝ :=
  L2PressurePoisson.pressure (memLp_coordinateVelocity hu) (euclideanCoordinates x)

theorem memLp_pressure {u : Plane → Plane} (hu : MemLp u 4 volume) :
    MemLp (pressure hu) 2 volume :=
  (L2PressurePoisson.memLp_pressure (memLp_coordinateVelocity hu)).comp_measurePreserving
    euclideanCoordinates_measurePreserving

theorem norm_pressure_le {u : Plane → Plane} (hu : MemLp u 4 volume) :
    (eLpNorm (pressure hu) 2 volume).toReal ≤ 4 * (eLpNorm u 4 volume).toReal ^ 2 := by
  have heq : eLpNorm (pressure hu) 2 volume =
      eLpNorm (L2PressurePoisson.pressure (memLp_coordinateVelocity hu)) 2 volume :=
    eLpNorm_comp_measurePreserving (L2PressurePoisson.memLp_pressure
      (memLp_coordinateVelocity hu)).aestronglyMeasurable euclideanCoordinates_measurePreserving
  rw [heq, ← eLpNorm_coordinateVelocity hu]
  exact L2PressurePoisson.norm_pressure_le _

def coordinateTest (ψ : Plane → ℝ) : Space → ℝ := ψ ∘ euclideanCoordinates.symm

theorem contDiff_coordinateTest {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (coordinateTest ψ) := hψ.comp euclideanCoordinates.symm.contDiff

theorem hasCompactSupport_coordinateTest {ψ : Plane → ℝ} (hc : HasCompactSupport ψ) :
    HasCompactSupport (coordinateTest ψ) := hc.comp_homeomorph euclideanCoordinates.symm.toHomeomorph

/-- Coordinate derivative words are genuine second Fréchet derivatives
under the supplied actual smoothness, rather than totalized expressions. -/
theorem second_partial_eq_hessian {χ : Space → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (y : Space) (i j : Fin 2) :
    PDE.iteratedPartialDeriv [i, j] χ y =
      fderiv ℝ (fderiv ℝ χ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hd := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp y
    (((contDiff_infty_iff_fderiv.mp hχ).2.differentiable (by simp)) y).hasFDerivAt
  simpa only [PDE.iteratedPartialDeriv, PDE.partialDeriv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, Function.comp_def] using
      congrArg (fun A : Space →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) hd.fderiv

theorem hessian_symmetric {χ : Space → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (y v w : Space) : fderiv ℝ (fderiv ℝ χ) y v w = fderiv ℝ (fderiv ℝ χ) y w v :=
  (hχ.contDiffAt (x := y)).isSymmSndFDerivAt (by
    rw [show minSmoothness ℝ 2 = 2 by norm_num]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) v w

/-- The actual C∞ chain rule for the Hessian under the fixed real isometry. -/
theorem hessian_coordinateTest {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (x v w : Plane) :
    fderiv ℝ (fderiv ℝ (coordinateTest ψ)) (euclideanCoordinates x)
      (euclideanCoordinates v) (euclideanCoordinates w) = fderiv ℝ (fderiv ℝ ψ) x v w := by
  have hd := euclideanCoordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right
    hψ (euclideanCoordinates x) (i := 2) (by
      exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have ht := congrArg (fun A : (Space [×2]→L[ℝ] ℝ) =>
    A ![euclideanCoordinates v, euclideanCoordinates w]) hd
  simpa [coordinateTest, iteratedFDeriv_two_apply] using ht

/-- Expansion of a true bilinear form in the Euclidean coordinate basis. -/
theorem bilinear_quadratic_sum (B : Space →L[ℝ] Space →L[ℝ] ℝ)
    (hB : ∀ v w, B v w = B w v) (v : Space) :
    (∑ i : Fin 2, ∑ j : Fin 2, v i * v j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      B v v := by
  have hv : v = ∑ i : Fin 2, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    fin_cases k <;> simp
  have heq := congrArg (fun z => B z z) hv
  rw [heq]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hB (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
  ring

/-- The source quadratic velocity test is the actual Hessian evaluated
twice on the physical velocity, with genuine mixed-derivative symmetry. -/
theorem quadratic_test_coordinates {u : Plane → Plane} {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : Plane) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      coordinateVelocity u (euclideanCoordinates x) i * coordinateVelocity u (euclideanCoordinates x) j *
        PDE.iteratedPartialDeriv [i, j] (coordinateTest ψ) (euclideanCoordinates x)) =
      fderiv ℝ (fderiv ℝ ψ) x (u x) (u x) := by
  simp only [coordinateVelocity, LinearIsometryEquiv.symm_apply_apply]
  simp_rw [second_partial_eq_hessian (contDiff_coordinateTest hψ)]
  rw [bilinear_quadratic_sum _ (hessian_symmetric (contDiff_coordinateTest hψ) _)]
  exact hessian_coordinateTest hψ _ _ _

theorem laplacian_coordinateTest {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : Plane) :
    PDE.laplacian (coordinateTest ψ) (euclideanCoordinates x) = Laplacian.laplacian ψ x := by
  have he₀ : euclideanCoordinates (1 : Plane) = EuclideanSpace.single (0 : Fin 2) 1 := by
    ext i
    fin_cases i <;> simp
  have he₁ : euclideanCoordinates Complex.I = EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i
    fin_cases i <;> simp
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  change (∑ i : Fin 2, PDE.iteratedPartialDeriv [i, i] (coordinateTest ψ) (euclideanCoordinates x)) = _
  rw [Fin.sum_univ_two]
  rw [second_partial_eq_hessian (contDiff_coordinateTest hψ),
    second_partial_eq_hessian (contDiff_coordinateTest hψ), ← he₀, ← he₁,
    hessian_coordinateTest hψ, hessian_coordinateTest hψ]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem weak_poisson {u : Plane → Plane} (hu : MemLp u 4 volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x => pressure hu x * Laplacian.laplacian ψ x) volume ∧
      Integrable (fun x => fderiv ℝ (fderiv ℝ ψ) x (u x) (u x)) volume ∧
      (∫ x : Plane, pressure hu x * Laplacian.laplacian ψ x) =
        -(∫ x : Plane, fderiv ℝ (fderiv ℝ ψ) x (u x) (u x)) := by
  have h := L2PressurePoisson.weak_poisson (memLp_coordinateVelocity hu)
    (contDiff_coordinateTest hψ) (hasCompactSupport_coordinateTest hc)
  have hi₁ := (integrable_euclideanCoordinates_iff _).mpr h.1
  have hi₂ := (integrable_euclideanCoordinates_iff _).mpr h.2.1
  have heq₁ : (fun x : Plane => L2PressurePoisson.pressure (memLp_coordinateVelocity hu)
      (euclideanCoordinates x) * PDE.laplacian (coordinateTest ψ) (euclideanCoordinates x)) =
      (fun x => pressure hu x * Laplacian.laplacian ψ x) := by
    funext x
    rw [laplacian_coordinateTest hψ]
    rfl
  have heq₂ : (fun x : Plane => ∑ i : Fin 2, ∑ j : Fin 2,
      coordinateVelocity u (euclideanCoordinates x) i * coordinateVelocity u (euclideanCoordinates x) j *
        PDE.iteratedPartialDeriv [i, j] (coordinateTest ψ) (euclideanCoordinates x)) =
      (fun x => fderiv ℝ (fderiv ℝ ψ) x (u x) (u x)) := funext (quadratic_test_coordinates hψ)
  rw [heq₁] at hi₁
  rw [heq₂] at hi₂
  refine ⟨hi₁, hi₂, ?_⟩
  rw [← heq₁, ← heq₂]
  calc
    _ = ∫ y : Space, L2PressurePoisson.pressure (memLp_coordinateVelocity hu) y *
        PDE.laplacian (coordinateTest ψ) y :=
      integral_euclideanCoordinates (fun y => L2PressurePoisson.pressure (memLp_coordinateVelocity hu) y *
        PDE.laplacian (coordinateTest ψ) y)
    _ = _ := h.2.2
    _ = _ := congrArg Neg.neg (integral_euclideanCoordinates (fun y : Space => ∑ i : Fin 2, ∑ j : Fin 2,
      coordinateVelocity u y i * coordinateVelocity u y j * PDE.iteratedPartialDeriv [i, j] (coordinateTest ψ) y)).symm

theorem exists_pressure {u : Plane → Plane} (hu : MemLp u 4 volume) :
    ∃ P : Plane → ℝ, MemLp P 2 volume ∧
      (eLpNorm P 2 volume).toReal ≤ 4 * (eLpNorm u 4 volume).toReal ^ 2 ∧
      ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        Integrable (fun x => P x * Laplacian.laplacian ψ x) volume ∧
        Integrable (fun x => fderiv ℝ (fderiv ℝ ψ) x (u x) (u x)) volume ∧
        (∫ x : Plane, P x * Laplacian.laplacian ψ x) =
          -(∫ x : Plane, fderiv ℝ (fderiv ℝ ψ) x (u x) (u x)) :=
  ⟨pressure hu, memLp_pressure hu, norm_pressure_le hu, fun _ hψ hc => weak_poisson hu hψ hc⟩

/-- The canonical velocity's actual L4 estimate discharges the pressure
construction. Its norm bound depends only on q, the true L1+Lq bound and
the essential support radius; no vorticity L-infinity norm is used. -/
theorem exists_canonical_pressure {q : ℝ} (hq : 2 < q) {ω : Plane → ℝ}
    (hω1 : MemLp ω 1 volume) (hωq : MemLp ω (ENNReal.ofReal q) volume) {M R : ℝ}
    (hM : (eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal ≤ M)
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall 0 R → ω y = 0) :
    ∃ P : Plane → ℝ, MemLp P 2 volume ∧
      (eLpNorm P 2 volume).toReal ≤ 4 * CanonicalFarIntegrability.l4Bound q M R ^ 2 ∧
      ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        Integrable (fun x => P x * Laplacian.laplacian ψ x) volume ∧
        Integrable (fun x => fderiv ℝ (fderiv ℝ ψ) x (canonicalVelocity ω x) (canonicalVelocity ω x)) volume ∧
        (∫ x : Plane, P x * Laplacian.laplacian ψ x) =
          -(∫ x : Plane, fderiv ℝ (fderiv ℝ ψ) x (canonicalVelocity ω x) (canonicalVelocity ω x)) := by
  have hu := CanonicalFarIntegrability.memLp_four_canonicalVelocity hq hω1 hωq hsupport
  have hb := CanonicalFarIntegrability.eLpNorm_four_canonicalVelocity_toReal_le hq hω1 hωq hM hsupport
  obtain ⟨P, hP, hnorm, htest⟩ := exists_pressure hu
  refine ⟨P, hP, hnorm.trans ?_, htest⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hb 2) (by norm_num)

end EulerLean.Euler.CanonicalL2Pressure

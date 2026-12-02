import EulerLean.Foundation.Plane
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Standard real-plane Lebesgue measure on the complex plane

Source: the whole-plane Lebesgue integrals and Euclidean norm in Definition 1.1,
Theorem 1.2, and equation (1.1), p. 3 of arXiv:2610.40553v1.

Mathlib proves that complex volume is carried to ordinary product Lebesgue measure
by `(re,im)`, with no normalization factor. Its proof uses the orthonormal real basis
`(1,i)` and the unit volume of its parallelepiped.

`ℝ × ℝ` is used only as a measurable coordinate space: its default product norm is
not the Euclidean norm. The separate real linear isometry `euclideanCoordinates`
identifies `ℂ` with `EuclideanSpace ℝ (Fin 2)` and preserves its standard volume.
-/

namespace EulerLean.PlaneMeasure

open MeasureTheory
open scoped ENNReal

/-- Real and imaginary coordinates as a measurable equivalence. -/
noncomputable def coordinates : Plane ≃ᵐ ℝ × ℝ := Complex.measurableEquivRealProd

@[simp] theorem coordinates_apply (z : Plane) : coordinates z = (z.re, z.im) := rfl

@[simp] theorem coordinates_symm_apply (p : ℝ × ℝ) :
    coordinates.symm p = ({ re := p.1, im := p.2 } : ℂ) := rfl

/-- The coordinate map preserves standard Lebesgue measure, with no scalar factor. -/
theorem coordinates_measurePreserving :
    MeasurePreserving coordinates (volume : Measure Plane)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  Complex.volume_preserving_equiv_real_prod

/-- Coordinate push-forward of complex volume is precisely product Lebesgue measure. -/
theorem map_coordinates_volume :
    Measure.map coordinates (volume : Measure Plane) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) :=
  coordinates_measurePreserving.map_eq

/-- Reconstruction from real coordinates also preserves Lebesgue measure. -/
theorem coordinates_symm_measurePreserving :
    MeasurePreserving coordinates.symm
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) (volume : Measure Plane) :=
  coordinates_measurePreserving.symm coordinates

/-- Real-coordinate change of variables preserves genuine integrability in both directions. -/
theorem integrable_coordinates_iff (f : ℝ × ℝ → ℝ) :
    Integrable (fun z : Plane ↦ f (z.re, z.im)) volume ↔
      Integrable f ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  coordinates_measurePreserving.integrable_comp_emb coordinates.measurableEmbedding

/-- Change of variables from complex volume to the standard real-coordinate integral.
The accompanying integrability equivalence above prevents reliance on totalized integrals. -/
theorem integral_coordinates (f : ℝ × ℝ → ℝ) :
    (∫ z : Plane, f (z.re, z.im)) =
      ∫ p : ℝ × ℝ, f p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  coordinates_measurePreserving.integral_comp' f

/-- Integrability of a real-valued planar function can be checked in real coordinates. -/
theorem integrable_coordinates_symm_iff (f : Plane → ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ f (coordinates.symm p))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) ↔ Integrable f volume :=
  coordinates_symm_measurePreserving.integrable_comp_emb coordinates.symm.measurableEmbedding

/-- The reverse real-coordinate change of variables. -/
theorem integral_coordinates_symm (f : Plane → ℝ) :
    (∫ p : ℝ × ℝ, f (coordinates.symm p)
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) = ∫ z : Plane, f z :=
  coordinates_symm_measurePreserving.integral_comp' f

/-- Every extended real `Lʳ` seminorm agrees with its standard coordinate integral. -/
theorem eLpNorm_coordinates (f : ℝ × ℝ → ℝ) (r : ℝ≥0∞) :
    eLpNorm (fun z : Plane ↦ f (z.re, z.im)) r volume =
      eLpNorm f r ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rw [← coordinates_measurePreserving.map_eq]
  exact coordinates.measurableEmbedding.eLpNorm_map_measure.symm

/-- Membership in real `Lʳ` is unchanged under real coordinates, including `r = ∞`. -/
theorem memLp_coordinates_iff (f : ℝ × ℝ → ℝ) (r : ℝ≥0∞) :
    MemLp (fun z : Plane ↦ f (z.re, z.im)) r volume ↔
      MemLp f r ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rw [← coordinates_measurePreserving.map_eq]
  exact coordinates.memLp_map_measure_iff.symm

/-- A genuine real Euclidean isometry, unlike the default norm on `ℝ × ℝ`. -/
noncomputable def euclideanCoordinates : Plane ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

@[simp] theorem euclideanCoordinates_zero (z : Plane) : euclideanCoordinates z 0 = z.re := rfl

@[simp] theorem euclideanCoordinates_one (z : Plane) : euclideanCoordinates z 1 = z.im := rfl

/-- The Euclidean coordinate map preserves the actual Euclidean norm. -/
theorem norm_euclideanCoordinates (z : Plane) : ‖euclideanCoordinates z‖ = ‖z‖ :=
  euclideanCoordinates.norm_map z

/-- The Euclidean isometry preserves the standard orthonormal-basis volume. -/
theorem euclideanCoordinates_measurePreserving :
    MeasurePreserving euclideanCoordinates (volume : Measure Plane)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  Complex.orthonormalBasisOneI.measurePreserving_repr

/-- The inverse Euclidean isometry preserves the same standard volume. -/
theorem euclideanCoordinates_symm_measurePreserving :
    MeasurePreserving euclideanCoordinates.symm
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure Plane) :=
  Complex.orthonormalBasisOneI.measurePreserving_repr_symm

/-- Genuine integrability is also preserved by the Euclidean isometry. -/
theorem integrable_euclideanCoordinates_iff (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Integrable (fun z : Plane ↦ f (euclideanCoordinates z)) volume ↔
      Integrable f volume :=
  euclideanCoordinates_measurePreserving.integrable_comp_emb
    euclideanCoordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding

/-- Real integrals also agree under the genuine Euclidean isometry. -/
theorem integral_euclideanCoordinates (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∫ z : Plane, f (euclideanCoordinates z)) =
      ∫ x : EuclideanSpace ℝ (Fin 2), f x :=
  euclideanCoordinates_measurePreserving.integral_comp
    euclideanCoordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding f

/-- The coordinate norm formula uses the Euclidean norm, not the product max norm. -/
theorem norm_sq_eq_coordinates (z : Plane) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 :=
  (EulerLean.normSq_eq_norm_sq z).symm.trans (EulerLean.normSq_eq_coordinates z)

end EulerLean.PlaneMeasure

import EulerLean.Euler.StreamTestDerivatives
import EulerLean.Euler.CanonicalCurl
import EulerLean.Euler.Incompressibility

/-!
# The actual linear momentum pairing for a scalar stream test

Genuine mixed derivatives identify the vector test time derivative.
The origin-including canonical curl identity then gives exactly −2π times
the vorticity/time-test pairing, with both genuine spatial integrabilities.
This is a fixed-time identity; no momentum or spacetime passage is assumed.
-/

noncomputable section

namespace EulerLean.Euler.CanonicalLinearPairing

open Set Filter MeasureTheory
open scoped Topology

theorem linear_stream_pairing {ω : ℝ → Plane → ℝ} {u : ℝ → Plane → Plane}
    (hcanonical : IsCanonicalVelocity ω u)
    (hω : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) 1 volume)
    {ψ : ℝ × Plane → ℝ} (hψ : WeakEquation.IsInteriorTest ψ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x : Plane => inner ℝ (u t x)
      (WeakEquation.timeTestDerivative (StreamTestDerivatives.streamTest ψ) (t, x))) volume ∧
      Integrable (fun x : Plane => ω t x * fderiv ℝ ψ (t, x) (1, 0)) volume ∧
      (∫ x : Plane, inner ℝ (u t x)
        (WeakEquation.timeTestDerivative (StreamTestDerivatives.streamTest ψ) (t, x))) =
        -(2 * Real.pi) * ∫ x : Plane, ω t x * fderiv ℝ ψ (t, x) (1, 0) := by
  let χ : Plane → ℝ := fun x => fderiv ℝ ψ (t, x) (1, 0)
  have htime := StreamTestDerivatives.isInteriorTest_scalarTimeDerivative hψ
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_spatialSlice htime.smooth t
  have hcχ : HasCompactSupport χ := hasCompactSupport_spatialSlice htime.compactSupport t
  have hcurl := hcanonical.spatial_distributional_curl hω t ht hχ hcχ
  have heq (x : Plane) : inner ℝ (u t x)
      (WeakEquation.timeTestDerivative (StreamTestDerivatives.streamTest ψ) (t, x)) =
      -(fderiv ℝ χ x (perp (u t x))) := by
    rw [StreamTestDerivatives.timeTestDerivative_streamTest_apply hψ t x]
    change inner ℝ (u t x) (perp (gradient χ x)) = -(fderiv ℝ χ x (perp (u t x)))
    have hrotate (v w : Plane) : inner ℝ v (perp w) = -inner ℝ w (perp v) := by
      simp [Complex.inner, perp_re, perp_im]
      ring
    rw [hrotate]
    congr 1
    change (InnerProductSpace.toDual ℝ Plane (gradient χ x)) (perp (u t x)) = _
    rw [toDual_gradient]
  refine ⟨hcurl.1.neg.congr (Eventually.of_forall fun x => (heq x).symm), hcurl.2.1, ?_⟩
  calc
    _ = ∫ x : Plane, -(fderiv ℝ χ x (perp (u t x))) :=
      integral_congr_ae (Eventually.of_forall heq)
    _ = -(∫ x : Plane, fderiv ℝ χ x (perp (u t x))) := integral_neg _
    _ = -(2 * Real.pi * ∫ x : Plane, ω t x * χ x) := congrArg Neg.neg hcurl.2.2
    _ = _ := by ring

end EulerLean.Euler.CanonicalLinearPairing

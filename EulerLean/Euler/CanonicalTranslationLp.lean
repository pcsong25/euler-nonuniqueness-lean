import EulerLean.Euler.SmoothTranslationLp
import EulerLean.Euler.MollifiedWeakGradient
import EulerLean.Euler.CanonicalHolderModulus
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Actual finite-Lq translations of the original canonical velocity

Source PDF p.65, the spatial approximation step preceding (6.7).
Genuine smooth normalized bumps converge pointwise to the actual continuous
canonical velocity. Their actual derivatives have one common Lq bound.
The smooth translation theorem and raw ENNReal Fatou prove finite norm of
the ORIGINAL velocity increment before any real norm is taken.

No global velocity Lq or L2 assumption, vorticity infinity bound, compact
support, assigned derivative or increment-membership assumption is used.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalTranslationLp

open Set Filter MeasureTheory
open scoped ENNReal Topology Convolution
open CompactConvolutionLp

/-- Raw Fatou proves limit membership before converting the finite norm to real. -/
theorem memLp_and_bound_of_pointwise_limit {p : ℝ≥0∞}
    {f : ℕ → Plane → Plane} {g : Plane → Plane} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, MemLp (f n) p volume ∧ (eLpNorm (f n) p volume).toReal ≤ C)
    (hg : AEStronglyMeasurable g volume)
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    MemLp g p volume ∧ (eLpNorm g p volume).toReal ≤ C := by
  have hb : ∀ᶠ n in atTop, eLpNorm (f n) p volume ≤ ENNReal.ofReal C :=
    Eventually.of_forall fun n => by
      rw [← ENNReal.ofReal_toReal (hf n).1.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal (hf n).2
  have hraw := Lp.eLpNorm_le_of_ae_tendsto hb (fun n => (hf n).1.aestronglyMeasurable)
    (Eventually.of_forall ht)
  have hmem : MemLp g p volume := ⟨hg, hraw.trans_lt ENNReal.ofReal_lt_top⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hraw
  rw [ENNReal.toReal_ofReal hC] at hreal
  exact ⟨hmem, hreal⟩

/-- Finite-Lq spatial increments of the ORIGINAL canonical convolution. -/
theorem translation_memLp_and_bound {q : ℝ} (hq : 3 ≤ q) {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hqq : MemLp ω (ENNReal.ofReal q) volume) (h : Plane) :
    MemLp (fun x => canonicalVelocity ω (x + h) - canonicalVelocity ω x)
        (ENNReal.ofReal q) volume ∧
      (eLpNorm (fun x => canonicalVelocity ω (x + h) - canonicalVelocity ω x)
        (ENNReal.ofReal q) volume).toReal ≤
        ‖h‖ * (RieszLpBounds.largeQConstant * q *
          (eLpNorm ω (ENNReal.ofReal q) volume).toReal) := by
  let u : Plane → Plane := canonicalVelocity ω
  let f : ℕ → Plane → Plane := fun n => convolve (MollifierApproximation.mollifier n) u
  have hu : Continuous u :=
    (CanonicalHolderModulus.uniformContinuous_canonicalVelocity (by linarith : 2 < q) h1 hqq).continuous
  have hup := memLp_top_canonicalVelocity (by linarith : 2 < q) h1 hqq
  have hfs (n : ℕ) : ContDiff ℝ 1 (f n) :=
    (contDiff_convolve le_top hup (MollifierApproximation.contDiff_mollifier n)
      (MollifierApproximation.hasCompactSupport_mollifier n)).of_le (by simp)
  have hgrad (n : ℕ) : MemLp (fderiv ℝ (f n)) (ENNReal.ofReal q) volume ∧
      (eLpNorm (fderiv ℝ (f n)) (ENNReal.ofReal q) volume).toReal ≤
        RieszLpBounds.largeQConstant * q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal := by
    have hn : (eLpNorm (MollifierApproximation.mollifier n) 1 volume).toReal = 1 := by
      rw [eLpNorm_one_eq_lintegral_enorm,
        ← integral_norm_eq_lintegral_enorm (MollifierApproximation.integrable_mollifier n).aestronglyMeasurable]
      exact MollifierApproximation.integral_norm_mollifier n
    simpa only [hn, one_mul] using MollifiedWeakGradient.canonical_gradient_bound hq h1 hqq
      (MollifierApproximation.contDiff_mollifier n) (MollifierApproximation.hasCompactSupport_mollifier n)
  have hseq (x : Plane) : Tendsto (fun n => f n x) atTop (𝓝 (u x)) := by
    exact ContDiffBump.convolution_tendsto_right_of_continuous
      (φ := MollifierApproximation.bump) (μ := volume) MollifierApproximation.radius_tendsto_zero hu x
  apply memLp_and_bound_of_pointwise_limit
    (f := fun n x => f n (x + h) - f n x)
    (mul_nonneg (norm_nonneg _) (mul_nonneg
      (mul_nonneg RieszLpBounds.largeQConstant_pos.le (by linarith)) ENNReal.toReal_nonneg))
  · intro n
    have hs := SmoothTranslationLp.translation_memLp_and_bound (hfs n)
      (by linarith : 1 ≤ q) (hgrad n).1 h
    exact ⟨hs.1, hs.2.trans (mul_le_mul_of_nonneg_left (hgrad n).2 (norm_nonneg h))⟩
  · exact ((hu.comp (continuous_id.add continuous_const)).sub hu).aestronglyMeasurable
  · intro x
    exact (hseq (x + h)).sub (hseq x)

end EulerLean.Euler.CanonicalTranslationLp

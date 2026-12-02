import EulerLean.Euler.CanonicalTranslationLp

/-!
# Genuine spatial epsilon approximation of the canonical velocity

Source PDF p.65, the spatial error preceding (6.7). The actual nonnegative
normalized kernel is supported in the closed epsilon ball. Joint continuity,
true translation-section Lq membership and integral Minkowski give finite
norm of the actual averaged increment before its identification with
rho*u-u. No global velocity Lq/L2 or vorticity infinity bound is used.

The canonical corollary discharges every translation and averaging input
from the actual L1/Lq vorticity and the proved normalized scaled mollifier.
The optimized time estimate and inverse-flow compactness are separate.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalSpatialApproximation

open Set Filter MeasureTheory CompactConvolutionLp
open scoped ENNReal Topology Convolution

/-- A genuine normalized compact average of increments controlled by their shifts. -/
theorem normalized_average_error {u : Plane → Plane} {q A ε : ℝ}
    (hq : 1 ≤ q) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hu : Continuous u)
    (hut : MemLp u ⊤ volume)
    (hinc : ∀ h : Plane, MemLp (fun x => u (x + h) - u x) (ENNReal.ofReal q) volume ∧
      (eLpNorm (fun x => u (x + h) - u x) (ENNReal.ofReal q) volume).toReal ≤ ‖h‖ * A)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hpos : ∀ y, 0 ≤ ρ y) (hmass : (∫ y, ρ y) = 1)
    (hs : tsupport ρ ⊆ Metric.closedBall (0 : Plane) ε) :
    MemLp (fun x => convolve ρ u x - u x) (ENNReal.ofReal q) volume ∧
      (eLpNorm (fun x => convolve ρ u x - u x) (ENNReal.ofReal q) volume).toReal ≤ ε * A := by
  let μ : Measure Plane := volume.restrict (Metric.closedBall (0 : Plane) ε)
  let F : Plane → Plane → Plane := fun y x => u (x - y) - u x
  have hj : AEStronglyMeasurable (Function.uncurry F) (μ.prod volume) :=
    ((hu.comp (continuous_snd.sub continuous_fst)).sub
      (hu.comp continuous_snd)).aestronglyMeasurable
  have hsections : ∀ᵐ y ∂μ, MemLp (F y) (ENNReal.ofReal q) volume ∧
      (eLpNorm (F y) (ENNReal.ofReal q) volume).toReal ≤ ε * A := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    have hi := hinc (-y)
    have hn : ‖y‖ ≤ ε := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    refine ⟨by simpa only [F, sub_eq_add_neg] using hi.1, ?_⟩
    have hb : (eLpNorm (F y) (ENNReal.ofReal q) volume).toReal ≤ ‖y‖ * A := by
      simpa only [F, sub_eq_add_neg, norm_neg] using hi.2
    exact hb.trans (mul_le_mul_of_nonneg_right hn hA)
  have hr : Integrable ρ volume := hρ.continuous.integrable_of_hasCompactSupport hc
  have hz (y : Plane) (hy : y ∉ Metric.closedBall (0 : Plane) ε) : ρ y = 0 := by
    by_contra hn
    exact hy (hs (subset_tsupport ρ (Function.mem_support.mpr hn)))
  have hcost : (∫ y, ‖ρ y‖ ∂μ) = 1 := by
    calc
      _ = ∫ y, ‖ρ y‖ := setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hz y hy, norm_zero]
      _ = ∫ y, ρ y := integral_congr_ae (Eventually.of_forall fun y => Real.norm_of_nonneg (hpos y))
      _ = 1 := hmass
  have havg := TimeAveragedLp.weighted_average_memLp hq hj hr.restrict (mul_nonneg hε hA) hsections
  have heq (x : Plane) : (∫ y, ρ y • F y x ∂μ) = convolve ρ u x - u x := by
    have hi := integrable_integrand le_top hut hρ hc x
    have hi0 : Integrable (fun y => ρ y • u x) volume := hr.smul_const (u x)
    calc
      _ = ∫ y, ρ y • (u (x - y) - u x) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hz y hy, zero_smul]
      _ = (∫ y, ρ y • u (x - y)) - ∫ y, ρ y • u x := by
        simp_rw [smul_sub]
        exact integral_sub hi hi0
      _ = convolve ρ u x - u x := by
        rw [integral_smul_const, hmass, one_smul]
        rfl
  refine ⟨havg.2.1.ae_eq (Eventually.of_forall heq), ?_⟩
  rw [← eLpNorm_congr_ae (Eventually.of_forall heq)]
  simpa only [hcost, one_mul] using havg.2.2

/-- Actual original-canonical spatial approximation, uniform in the mollifier radius. -/
theorem canonical_mollifier_error {q : ℝ} (hq : 3 ≤ q) {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hqq : MemLp ω (ENNReal.ofReal q) volume)
    {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun x => convolve (ScaledSpatialMollifier.mollifier ε) (canonicalVelocity ω) x -
      canonicalVelocity ω x) (ENNReal.ofReal q) volume ∧
      (eLpNorm (fun x => convolve (ScaledSpatialMollifier.mollifier ε) (canonicalVelocity ω) x -
        canonicalVelocity ω x) (ENNReal.ofReal q) volume).toReal ≤
        ε * (RieszLpBounds.largeQConstant * q * (eLpNorm ω (ENNReal.ofReal q) volume).toReal) := by
  have hp := ScaledSpatialMollifier.mollifier_properties hε
  apply normalized_average_error (by linarith : 1 ≤ q)
    (mul_nonneg (mul_nonneg RieszLpBounds.largeQConstant_pos.le (by linarith)) ENNReal.toReal_nonneg)
    hε.le (CanonicalHolderModulus.uniformContinuous_canonicalVelocity (by linarith : 2 < q) h1 hqq).continuous
    (memLp_top_canonicalVelocity (by linarith : 2 < q) h1 hqq)
    (CanonicalTranslationLp.translation_memLp_and_bound hq h1 hqq)
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2

end EulerLean.Euler.CanonicalSpatialApproximation

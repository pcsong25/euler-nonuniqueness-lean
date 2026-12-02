import EulerLean.Euler.SpatialTestMollification
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Actual first-order convergence of spatially mollified interior tests

The normalized shrinking kernels approximate the actual test and its true
spacetime derivative uniformly. Compact smoothness supplies genuine global
Lipschitz bounds. Common support and derivative bounds then justify tested
momentum limits from local Euler integrability, without a PDE hypothesis.
-/

noncomputable section

namespace EulerLean.Euler.SpatialTestMollificationLimit

open Set Filter MeasureTheory SpatialTestMollification MollifierApproximation
open scoped Topology ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_mollify_le [CompleteSpace E] {φ : SpaceTime → E}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {C : ℝ} (hC : ∀ p, ‖φ p‖ ≤ C) (n : ℕ) (p : SpaceTime) :
    ‖mollify φ n p‖ ≤ C := by
  calc
    _ ≤ ∫ z : Plane, ‖integrand φ n (p, z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : Plane, mollifier n z * C := by
      apply integral_mono (SpatialTestMollification.integrable_integrand hφ n p).norm
        ((integrable_mollifier n).mul_const C)
      intro z
      change ‖integrand φ n (p, z)‖ ≤ mollifier n z * C
      simp only [integrand, norm_smul, Real.norm_of_nonneg (mollifier_nonneg n z)]
      exact mul_le_mul_of_nonneg_left (hC _) (mollifier_nonneg n z)
    _ = C := by rw [integral_mul_const, integral_mollifier, one_mul]

theorem norm_mollify_sub_le [CompleteSpace E] {φ : SpaceTime → E}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {C : ℝ≥0} (hLip : LipschitzWith C φ) (n : ℕ) (p : SpaceTime) :
    ‖mollify φ n p - φ p‖ ≤ (C : ℝ) * radius n := by
  have hconst : Integrable (fun z : Plane => mollifier n z • φ p) volume :=
    (integrable_mollifier n).smul_const _
  have heq : mollify φ n p - φ p =
      ∫ z : Plane, integrand φ n (p, z) - mollifier n z • φ p := by
    rw [integral_sub (SpatialTestMollification.integrable_integrand hφ n p) hconst,
      integral_smul_const, integral_mollifier, one_smul]
    rfl
  rw [heq]
  calc
    _ ≤ ∫ z : Plane, mollifier n z * ((C : ℝ) * radius n) := by
      apply norm_integral_le_of_norm_le ((integrable_mollifier n).mul_const _)
      exact Eventually.of_forall fun z => by
        by_cases hz : mollifier n z = 0
        · simp only [integrand, hz, zero_smul, sub_self, norm_zero, zero_mul, le_refl]
        · have hzr : ‖z‖ ≤ radius n := by
            have hs : z ∈ Function.support (mollifier n) := hz
            rw [support_mollifier] at hs
            exact (by simpa only [Metric.mem_ball, dist_zero_right] using hs : ‖z‖ < radius n).le
          have hdist : dist (p - (0, z)) p = ‖z‖ := by
            rw [dist_eq_norm, show p - (0, z) - p = -(0, z) by abel_nf,
              norm_neg, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
          have hgap : ‖φ (p - (0, z)) - φ p‖ ≤ (C : ℝ) * radius n := by
            have h := hLip.dist_le_mul (p - (0, z)) p
            rw [dist_eq_norm, hdist] at h
            exact h.trans (mul_le_mul_of_nonneg_left hzr C.coe_nonneg)
          simp only [integrand, ← smul_sub, norm_smul, Real.norm_of_nonneg (mollifier_nonneg n z)]
          exact mul_le_mul_of_nonneg_left hgap (mollifier_nonneg n z)
    _ = _ := by rw [integral_mul_const, integral_mollifier, one_mul]

theorem exists_lipschitz [CompleteSpace E] {φ : SpaceTime → E}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ≥0, LipschitzWith C φ := by
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0))
  refine ⟨⟨C, hC0⟩, lipschitzWith_of_nnnorm_fderiv_le (hφ.differentiable (by simp)) ?_⟩
  intro p
  exact_mod_cast hC p

theorem tendstoUniformly_mollify [CompleteSpace E] {φ : SpaceTime → E}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    TendstoUniformly (fun n => mollify φ n) φ atTop := by
  obtain ⟨C, hLip⟩ := exists_lipschitz hφ hc
  have ht : Tendsto (fun n : ℕ => (C : ℝ) * radius n) atTop (𝓝 0) := by
    simpa only [mul_zero] using radius_tendsto_zero.const_mul (C : ℝ)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro p
  rw [dist_comm, dist_eq_norm]
  exact (norm_mollify_sub_le hφ hLip n p).trans_lt hn

theorem tendstoUniformly_fderiv_mollify [CompleteSpace E] {φ : SpaceTime → E}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    TendstoUniformly (fun n => fderiv ℝ (mollify φ n)) (fderiv ℝ φ) atTop := by
  have hD := (contDiff_infty_iff_fderiv.mp hφ).2
  simpa only [fderiv_mollify hφ] using tendstoUniformly_mollify hD (hc.fderiv ℝ)

theorem exists_common_fderiv_bound [CompleteSpace E] {φ : SpaceTime → E}
    (hφ : WeakEquation.IsInteriorTest φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ p : SpaceTime, ‖fderiv ℝ (mollify φ n) p‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hφ.exists_fderiv_bound
  refine ⟨C, hC0, fun n p => ?_⟩
  rw [fderiv_mollify hφ.smooth]
  exact norm_mollify_le ((contDiff_infty_iff_fderiv.mp hφ.smooth).2) hC n p

open WeakEquation

theorem norm_momentumDensity_le {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    {φ : SpaceTime → Plane} {C : ℝ} (_hC : 0 ≤ C) (p : SpaceTime)
    (hD : ‖fderiv ℝ φ p‖ ≤ C) :
    ‖momentumDensity u P φ p‖ ≤
      C * (‖u p.1 p.2‖ + ‖u p.1 p.2‖ ^ 2 + 2 * ‖P p.1 p.2‖) := by
  have hDb (v : SpaceTime) : ‖fderiv ℝ φ p v‖ ≤ C * ‖v‖ :=
    ((fderiv ℝ φ p).le_opNorm v).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have ht : ‖timeTestDerivative φ p‖ ≤ C := by
    simpa only [timeTestDerivative, Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, mul_one] using hDb (1, 0)
  have hs (v : Plane) : ‖spatialTestDerivative φ p v‖ ≤ C * ‖v‖ := by
    simpa only [spatialTestDerivative, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] using hDb (0, v)
  have hdiv : |spatialTestDivergence φ p| ≤ 2 * C := by
    calc
      _ ≤ |(spatialTestDerivative φ p 1).re| + |(spatialTestDerivative φ p Complex.I).im| := abs_add_le _ _
      _ ≤ ‖spatialTestDerivative φ p 1‖ + ‖spatialTestDerivative φ p Complex.I‖ :=
        add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
      _ ≤ C * ‖(1 : Plane)‖ + C * ‖Complex.I‖ := add_le_add (hs 1) (hs Complex.I)
      _ = 2 * C := by simp; ring
  have htime : ‖inner ℝ (u p.1 p.2) (timeTestDerivative φ p)‖ ≤ C * ‖u p.1 p.2‖ := by
    calc
      _ ≤ ‖u p.1 p.2‖ * ‖timeTestDerivative φ p‖ := norm_inner_le_norm _ _
      _ ≤ ‖u p.1 p.2‖ * C := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hspace : ‖inner ℝ (u p.1 p.2) (spatialTestDerivative φ p (u p.1 p.2))‖ ≤ C * ‖u p.1 p.2‖ ^ 2 := by
    calc
      _ ≤ ‖u p.1 p.2‖ * ‖spatialTestDerivative φ p (u p.1 p.2)‖ := norm_inner_le_norm _ _
      _ ≤ ‖u p.1 p.2‖ * (C * ‖u p.1 p.2‖) := mul_le_mul_of_nonneg_left (hs _) (norm_nonneg _)
      _ = _ := by ring
  have hpressure : ‖P p.1 p.2 * spatialTestDivergence φ p‖ ≤ 2 * C * ‖P p.1 p.2‖ := by
    rw [norm_mul, Real.norm_eq_abs (spatialTestDivergence φ p)]
    exact (mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)).trans_eq (by ring)
  have htri := (norm_add_le
    (inner ℝ (u p.1 p.2) (timeTestDerivative φ p) + inner ℝ (u p.1 p.2) (spatialTestDerivative φ p (u p.1 p.2)))
    (P p.1 p.2 * spatialTestDivergence φ p))
  have htri' := norm_add_le (inner ℝ (u p.1 p.2) (timeTestDerivative φ p))
    (inner ℝ (u p.1 p.2) (spatialTestDerivative φ p (u p.1 p.2)))
  change ‖inner ℝ (u p.1 p.2) (timeTestDerivative φ p) +
    inner ℝ (u p.1 p.2) (spatialTestDerivative φ p (u p.1 p.2)) +
    P p.1 p.2 * spatialTestDivergence φ p‖ ≤ _
  nlinarith

theorem momentumDensity_tendsto {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    {φ : SpaceTime → Plane} {φn : ℕ → SpaceTime → Plane} (p : SpaceTime)
    (hD : Tendsto (fun n => fderiv ℝ (φn n) p) atTop (𝓝 (fderiv ℝ φ p))) :
    Tendsto (fun n => momentumDensity u P (φn n) p) atTop (𝓝 (momentumDensity u P φ p)) := by
  have heval (v : SpaceTime) : Tendsto (fun n => fderiv ℝ (φn n) p v) atTop (𝓝 (fderiv ℝ φ p v)) :=
    ((ContinuousLinearMap.apply ℝ Plane v).continuous.tendsto _).comp hD
  have ht : Tendsto (fun n => inner ℝ (u p.1 p.2) (fderiv ℝ (φn n) p (1, 0))) atTop
      (𝓝 (inner ℝ (u p.1 p.2) (fderiv ℝ φ p (1, 0)))) := tendsto_const_nhds.inner (heval (1, 0))
  have hs : Tendsto (fun n => inner ℝ (u p.1 p.2) (fderiv ℝ (φn n) p (0, u p.1 p.2))) atTop
      (𝓝 (inner ℝ (u p.1 p.2) (fderiv ℝ φ p (0, u p.1 p.2)))) := tendsto_const_nhds.inner (heval (0, u p.1 p.2))
  have hp := (((Complex.continuous_re.tendsto _).comp (heval (0, 1))).add
    ((Complex.continuous_im.tendsto _).comp (heval (0, Complex.I)))).const_mul (P p.1 p.2)
  exact (ht.add hs).add hp

/-- The momentum pairing converges using only actual local Euler
integrability. The common compact support and derivative bound are derived
from the one given test before all mollifier indices. No PDE is assumed. -/
theorem momentum_pairing_tendsto {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (hlocal : LocalEulerIntegrability u P) {φ : SpaceTime → Plane} (hφ : IsInteriorTest φ) :
    Tendsto (fun n => ∫ p, momentumDensity u P (mollify φ n) p ∂spacetimeVolume)
      atTop (𝓝 (∫ p, momentumDensity u P φ p ∂spacetimeVolume)) := by
  let K := commonSupport φ
  have hK : IsCompact K := commonSupport_isCompact hφ.compactSupport
  have hKsub : K ⊆ spacetimeSlab := commonSupport_subset_slab hφ
  obtain ⟨C, hC0, hC⟩ := exists_common_fderiv_bound hφ
  let B : SpaceTime → ℝ := fun p => C * (‖u p.1 p.2‖ + ‖u p.1 p.2‖ ^ 2 + 2 * ‖P p.1 p.2‖)
  have huK := hlocal.velocity.integrableOn_compact_subset hKsub hK
  have hu2K := hlocal.velocity_sq.integrableOn_compact_subset hKsub hK
  have hPK := hlocal.pressure.integrableOn_compact_subset hKsub hK
  have hB : IntegrableOn B K volume := ((huK.norm.add hu2K).add (hPK.norm.const_mul 2)).const_mul C
  have hb : Integrable (K.indicator B) spacetimeVolume :=
    (hB.integrable_indicator hK.measurableSet).mono_measure Measure.restrict_le_self
  apply tendsto_integral_of_dominated_convergence (K.indicator B)
    (fun n => (momentumDensity_integrable hlocal (isInteriorTest_mollify hφ n)).aestronglyMeasurable) hb
  · intro n
    exact Eventually.of_forall fun p => by
      by_cases hp : p ∈ K
      · rw [indicator_of_mem hp]
        exact norm_momentumDensity_le hC0 p (hC n p)
      · have hnot : p ∉ tsupport (mollify φ n) := fun hs => hp (tsupport_mollify_subset hφ.compactSupport n hs)
        have hz : fderiv ℝ (mollify φ n) p = 0 := fderiv_of_notMem_tsupport ℝ hnot
        simp [momentumDensity, timeTestDerivative, spatialTestDerivative, spatialTestDivergence, hz, hp]
  · exact Eventually.of_forall fun p => momentumDensity_tendsto p
      ((tendstoUniformly_fderiv_mollify hφ.smooth hφ.compactSupport).tendsto_at p)

/-- A separate transfer of already proved mollified identities. The main
approximation and integrability results above assume no momentum identity. -/
theorem momentum_pairing_eq_zero_of_mollified {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (hlocal : LocalEulerIntegrability u P) {φ : SpaceTime → Plane} (hφ : IsInteriorTest φ)
    (hzero : ∀ n : ℕ, (∫ p, momentumDensity u P (mollify φ n) p ∂spacetimeVolume) = 0) :
    (∫ p, momentumDensity u P φ p ∂spacetimeVolume) = 0 := by
  have hz : Tendsto (fun n => ∫ p, momentumDensity u P (mollify φ n) p ∂spacetimeVolume) atTop (𝓝 0) := by
    simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact tendsto_nhds_unique (momentum_pairing_tendsto hlocal hφ) hz

end EulerLean.Euler.SpatialTestMollificationLimit

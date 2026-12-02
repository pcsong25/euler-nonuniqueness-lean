import EulerLean.Euler.RegularFlowStrongTransport
import EulerLean.Patch.CenteredDensityEstimate
import EulerLean.Euler.Transport

/-!
# Actual centroid continuity without an original velocity bound

For unit-mass real densities f,g carried by radius-R balls about their
ACTUAL centroids, write d for their centroid distance and e for their
genuine L1 distance. Centered integration on the union of the two balls
proves d <= (R+d)e, hence d <= 2Re whenever e <= 1/2. First moments are
proved integrable before these identities are used.

An actual regular flow gives strong L1 density classes from initial L1
alone. Initial boundedness and the stated stopped carriers supply current
first-moment integrability. The quantitative estimate then proves actual
centroid continuity on the original closed interval. No original speed,
spatial flow continuity, centroid-continuity hypothesis or concentration
conclusion is assumed. Positivity is unnecessary for this analytic bridge;
the unit-mass assumptions are explicit.
-/

noncomputable section
namespace EulerLean.Patch.TransportedCentroidContinuity

open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Genuine centered integration gives a quantitative estimate BEFORE
any closeness or continuity of the actual centroids has been established. -/
theorem centroid_gap_le {f g : Plane → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hff : Integrable (fun x : Plane => f x • x) volume)
    (hgf : Integrable (fun x : Plane => g x • x) volume)
    (hmf : (∫ x : Plane, f x) = 1) (hmg : (∫ x : Plane, g x) = 1)
    (hsf : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, f y • y) R → f x = 0)
    (hsg : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, g y • y) R → g x = 0) :
    ‖(∫ y : Plane, f y • y) - ∫ y : Plane, g y • y‖ ≤
      (R + ‖(∫ y : Plane, f y • y) - ∫ y : Plane, g y • y‖) * ∫ x : Plane, ‖f x - g x‖ := by
  let b := ∫ y : Plane, f y • y
  let c := ∫ y : Plane, g y • y
  have hshift_f : Integrable (fun x : Plane => f x • (x - c)) volume := by
    simpa only [smul_sub, Pi.sub_def] using hff.sub (hf.smul_const c)
  have hshift_g : Integrable (fun x : Plane => g x • (x - c)) volume := by
    simpa only [smul_sub, Pi.sub_def] using hgf.sub (hg.smul_const c)
  have hshift : Integrable (fun x : Plane => (f x - g x) • (x - c)) volume := by
    simpa only [sub_smul, Pi.sub_def] using hshift_f.sub hshift_g
  have hcentered : (∫ x : Plane, (f x - g x) • (x - c)) = b - c := by
    simp_rw [sub_smul]
    rw [integral_sub hshift_f hshift_g]
    simp_rw [smul_sub]
    rw [integral_sub hff (hf.smul_const c), integral_sub hgf (hg.smul_const c),
      integral_smul_const, integral_smul_const, hmf, hmg, one_smul]
    dsimp only [b, c]
    abel
  have hbound : ∀ᵐ x ∂(volume : Measure Plane),
      ‖(f x - g x) • (x - c)‖ ≤ (R + ‖b - c‖) * ‖f x - g x‖ := by
    filter_upwards [hsf, hsg] with x hfx hgx
    by_cases hxb : x ∈ Metric.closedBall b R
    · have hdist : ‖x - c‖ ≤ R + ‖b - c‖ := by
        calc
          ‖x - c‖ ≤ ‖x - b‖ + ‖b - c‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le (x - b) (b - c)
          _ ≤ R + ‖b - c‖ := by
            have hx : ‖x - b‖ ≤ R := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hxb
            linarith
      simpa only [norm_smul, mul_comm] using
        mul_le_mul_of_nonneg_left hdist (norm_nonneg (f x - g x))
    · by_cases hxc : x ∈ Metric.closedBall c R
      · have hdist : ‖x - c‖ ≤ R + ‖b - c‖ := by
          have hx : ‖x - c‖ ≤ R := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hxc
          linarith [norm_nonneg (b - c)]
        simpa only [norm_smul, mul_comm] using
          mul_le_mul_of_nonneg_left hdist (norm_nonneg (f x - g x))
      · rw [hfx hxb, hgx hxc, sub_self, zero_smul, norm_zero]
        positivity
  calc
    ‖b - c‖ = ‖∫ x : Plane, (f x - g x) • (x - c)‖ := congrArg norm hcentered.symm
    _ ≤ ∫ x : Plane, (R + ‖b - c‖) * ‖f x - g x‖ :=
      norm_integral_le_of_norm_le (((hf.sub hg).norm).const_mul _) hbound
    _ = _ := integral_const_mul _ _

/-- A small genuine L1 distance absorbs the centroid distance on the
right; no support ball common to both centroids is postulated. -/
theorem centroid_gap_le_of_small {f g : Plane → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hff : Integrable (fun x : Plane => f x • x) volume)
    (hgf : Integrable (fun x : Plane => g x • x) volume)
    (hmf : (∫ x : Plane, f x) = 1) (hmg : (∫ x : Plane, g x) = 1)
    (hsf : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, f y • y) R → f x = 0)
    (hsg : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, g y • y) R → g x = 0)
    (hsmall : (∫ x : Plane, ‖f x - g x‖) ≤ 1 / 2) :
    ‖(∫ y : Plane, f y • y) - ∫ y : Plane, g y • y‖ ≤
      2 * R * ∫ x : Plane, ‖f x - g x‖ := by
  have h := centroid_gap_le hR hf hg hff hgf hmf hmg hsf hsg
  have hd := norm_nonneg ((∫ y : Plane, f y • y) - ∫ y : Plane, g y • y)
  nlinarith [mul_le_mul_of_nonneg_left hsmall hd]

/-- The SAME actual transported density has a continuous actual centroid
under a stopped own-centroid carrier, with all current certificates derived. -/
theorem continuous_centroid {T R : ℝ} (hR : 0 ≤ R) {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume) (hmass : (∫ x : Plane, μ₀ x) = 1)
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, μ t y • y) R → μ t x = 0) :
    Continuous (fun t : Icc (0 : ℝ) T => ∫ y : Plane, μ t y • y) := by
  have m1 (t : Icc (0 : ℝ) T) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htransport h1 t t.property).1
  have mTop (t : Icc (0 : ℝ) T) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htransport hTop t t.property).1
  have hfirst (t : Icc (0 : ℝ) T) : Integrable (fun x : Plane => μ t x • x) volume :=
    CenteredDensityEstimate.integrable_weighted (mTop t) (hsupport t t.property) continuousOn_id
  have hmassCurrent (t : Icc (0 : ℝ) T) : (∫ x : Plane, μ t x) = 1 := by
    have hi := hflow.inverse_at t t.property
    have hh := Transport.casimir_conserved_of_inverse (B := fun r : ℝ => r)
      hi.measurePreserving hi.inverse_measurePreserving hi.right_inverse_ae
      (htransport t t.property) (memLp_one_iff_integrable.mp h1)
    exact hh.2.trans hmass
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto _ (𝓝 t) (𝓝 _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hL1 : Tendsto (fun s : Icc (0 : ℝ) T => ∫ x : Plane, ‖μ s x - μ t x‖) (𝓝 t) (𝓝 0) := by
    have heq (s : Icc (0 : ℝ) T) : ‖(m1 s).toLp (μ s) - (m1 t).toLp (μ t)‖ =
        ∫ x : Plane, ‖μ s x - μ t x‖ := by
      rw [← MemLp.toLp_sub]
      simpa only [Integrable.toL1, Pi.sub_apply] using L1.norm_of_fun_eq_integral_norm
        (memLp_one_iff_integrable.mp ((m1 s).sub (m1 t)))
    have h := (((Flow.RegularFlowStrongTransport.continuous_toLp_one hflow htransport h1).tendsto t).sub_const
      ((m1 t).toLp (μ t))).norm
    simpa only [Pi.sub_apply, heq, sub_self, norm_zero] using h
  have hsmall : ∀ᶠ s : Icc (0 : ℝ) T in 𝓝 t, (∫ x : Plane, ‖μ s x - μ t x‖) ≤ 1 / 2 :=
    hL1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hbound : ∀ᶠ s : Icc (0 : ℝ) T in 𝓝 t,
      ‖(∫ y : Plane, μ s y • y) - ∫ y : Plane, μ t y • y‖ ≤
        2 * R * ∫ x : Plane, ‖μ s x - μ t x‖ := by
    filter_upwards [hsmall] with s hs
    exact centroid_gap_le_of_small hR
      (memLp_one_iff_integrable.mp (m1 s)) (memLp_one_iff_integrable.mp (m1 t))
      (hfirst s) (hfirst t) (hmassCurrent s) (hmassCurrent t)
      (hsupport s s.property) (hsupport t t.property) hs
  have hlim := hL1.const_mul (2 * R)
  simp only [mul_zero] at hlim
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

end EulerLean.Patch.TransportedCentroidContinuity

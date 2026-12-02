import EulerLean.Patch.AdaptedSelfMomentKernel
import EulerLean.Patch.RadialSelfMomentKernel

/-!
# Genuine adapted-correction self-interaction integrals

Source: PDF page 79, the correction following the radial symmetrization.
Only local C2 regularity on the provided ball is required. A measurable
zero extension of the actual derivative is used solely to prove weighted
measurability; every conclusion retains the ORIGINAL derivative. Absolute
pair, row and point-kernel integrability precede Fubini and variable exchange.
Unit mass supplies the subtracted point velocity at both variables.
These are fixed-time spatial identities and estimates, not moment dynamics.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedSelfMomentIntegral

open Set Filter MeasureTheory Euler KernelMoment AdaptedSelfMomentKernel RadialSelfMomentKernel
open scoped ENNReal Topology

def rawDensity (μ F : Plane → ℝ) (q : Plane × Plane) : ℝ :=
  fderiv ℝ F q.1 (interactionDensity μ μ q)

def pointDensity (μ F : Plane → ℝ) (x : Plane) : ℝ := μ x * fderiv ℝ F x (kernel x)

def pointProductDensity (μ F : Plane → ℝ) (q : Plane × Plane) : ℝ :=
  pointDensity μ F q.1 * μ q.2

def symmetricDensity (μ F : Plane → ℝ) (q : Plane × Plane) : ℝ :=
  (μ q.1 * μ q.2) * symmetricKernel F q.1 q.2

/-- Actual local C2 regularity makes the derivative continuous on the
whole essential support, without any regularity assumption outside it. -/
theorem continuousOn_fderiv {F : Plane → ℝ} {R r : ℝ} (hRr : R < r)
    (hF : ∀ x : Plane, ‖x‖ < r → ContDiffAt ℝ 2 F x) :
    ContinuousOn (fderiv ℝ F) (Metric.closedBall (0 : Plane) R) := by
  intro x hx
  have hxr : ‖x‖ < r :=
    (show ‖x‖ ≤ R by simpa only [Metric.mem_closedBall, dist_zero_right] using hx).trans_lt hRr
  exact (hF x hxr).continuousAt_fderiv (by norm_num) |>.continuousWithinAt

/-- The derivative's actual continuous restriction has a genuine
measurable zero extension; no global derivative measurability is assumed. -/
theorem aestronglyMeasurable_supported_fderiv {F : Plane → ℝ} {R r : ℝ} (hRr : R < r)
    (hF : ∀ x : Plane, ‖x‖ < r → ContDiffAt ℝ 2 F x) :
    AEStronglyMeasurable ((Metric.closedBall (0 : Plane) R).indicator (fderiv ℝ F)) volume :=
  (aestronglyMeasurable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
    ((continuousOn_fderiv hRr hF).aestronglyMeasurable Metric.isClosed_closedBall.measurableSet)

/-- The ORIGINAL singular pair density is absolutely integrable before
any variable exchange. The actual derivative is bounded on the support. -/
theorem integrable_rawDensity {μ F : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume) {R r : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    (hRr : R < r) (hF : ∀ x : Plane, ‖x‖ < r → ContDiffAt ℝ 2 F x) :
    Integrable (rawDensity μ F) (volume.prod volume) := by
  have hi := integrable_interactionDensity h1 hTop h1
  let D := (Metric.closedBall (0 : Plane) R).indicator (fderiv ℝ F)
  have hD := aestronglyMeasurable_supported_fderiv hRr hF
  have hm : AEStronglyMeasurable (fun q : Plane × Plane => D q.1 (interactionDensity μ μ q))
      (volume.prod volume) := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hD.comp_fst).prodMk hi.aestronglyMeasurable)
  have he : (fun q : Plane × Plane => D q.1 (interactionDensity μ μ q)) =ᵐ[volume.prod volume]
      rawDensity μ F := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with q hq
    by_cases hx : q.1 ∈ Metric.closedBall (0 : Plane) R
    · simp only [D, indicator_of_mem hx, rawDensity]
    · simp only [interactionDensity, hq hx, zero_mul, zero_smul, map_zero, rawDensity]
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Plane) R).exists_bound_of_continuousOn
    (continuousOn_fderiv hRr hF)
  apply (hi.norm.const_mul B).mono' (hm.congr he)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with q hq
  by_cases hx : q.1 ∈ Metric.closedBall (0 : Plane) R
  · exact ((fderiv ℝ F q.1).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hB _ hx) (norm_nonneg _))
  · simp only [rawDensity, interactionDensity, hq hx, zero_mul, zero_smul, map_zero,
      norm_zero, mul_zero, le_refl]

/-- The point-kernel term is genuinely integrable as well. Its singular
vector factor is controlled BEFORE pairing it with the local derivative. -/
theorem integrable_pointDensity {μ F : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume) {R r : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    (hRr : R < r) (hF : ∀ x : Plane, ‖x‖ < r → ContDiffAt ℝ 2 F x) :
    Integrable (pointDensity μ F) volume := by
  have hi : Integrable (fun x : Plane => μ x • kernel x) volume := by
    apply (integrable_vorticity_smul_kernel_of_memLp_one_top h1 hTop 0).neg.congr
    exact Eventually.of_forall fun x => by simp only [Pi.neg_apply, zero_sub, kernel_neg, smul_neg, neg_neg]
  let D := (Metric.closedBall (0 : Plane) R).indicator (fderiv ℝ F)
  have hm : AEStronglyMeasurable (fun x : Plane => D x (μ x • kernel x)) volume :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((aestronglyMeasurable_supported_fderiv hRr hF).prodMk hi.aestronglyMeasurable)
  have he : (fun x : Plane => D x (μ x • kernel x)) =ᵐ[volume] pointDensity μ F := by
    filter_upwards [hs] with x hx
    by_cases hm : x ∈ Metric.closedBall (0 : Plane) R
    · simp only [D, indicator_of_mem hm, map_smul, smul_eq_mul, pointDensity]
    · simp only [hx hm, zero_smul, map_zero, pointDensity, zero_mul]
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Plane) R).exists_bound_of_continuousOn
    (continuousOn_fderiv hRr hF)
  apply (hi.norm.const_mul B).mono' (hm.congr he)
  filter_upwards [hs] with x hx
  by_cases hm : x ∈ Metric.closedBall (0 : Plane) R
  · change ‖μ x * fderiv ℝ F x (kernel x)‖ ≤ _
    rw [← smul_eq_mul, ← map_smul]
    exact ((fderiv ℝ F x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hB _ hm) (norm_nonneg _))
  · simp only [pointDensity, hx hm, zero_mul, zero_smul, norm_zero, mul_zero, le_refl]

/-- Every canonical row exists as a genuine Bochner integral, so the
fixed actual derivative can be passed through it. -/
theorem raw_row_integral {μ F : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume) (x : Plane) :
    Integrable (fun y : Plane => rawDensity μ F (x, y)) volume ∧
      (∫ y : Plane, rawDensity μ F (x, y)) = μ x * fderiv ℝ F x (canonicalVelocity μ x) := by
  have hi : Integrable (fun y : Plane => interactionDensity μ μ (x, y)) volume := by
    apply ((integrable_vorticity_smul_kernel_of_memLp_one_top h1 hTop x).smul (μ x)).congr
    exact Eventually.of_forall fun y => by simp only [interactionDensity, Pi.smul_apply, smul_smul]
  refine ⟨(fderiv ℝ F x).integrable_comp hi, ?_⟩
  change (∫ y : Plane, fderiv ℝ F x (interactionDensity μ μ (x, y))) = _
  rw [(fderiv ℝ F x).integral_comp_comm hi, integral_interactionDensity_right,
    map_smul, smul_eq_mul]

/-- Exact finite algebra retains both subtracted point velocities. -/
theorem symmetricDensity_eq (μ F : Plane → ℝ) (q : Plane × Plane) :
    symmetricDensity μ F q = (1 / 2 : ℝ) *
      (rawDensity μ F q + rawDensity μ F q.swap -
        pointProductDensity μ F q - pointProductDensity μ F q.swap) := by
  have hswap : q.2 - q.1 = -(q.1 - q.2) := by abel
  simp only [symmetricDensity, symmetricKernel, rawDensity, interactionDensity,
    pointProductDensity, pointDensity, Prod.fst_swap, Prod.snd_swap, hswap, kernel_neg,
    smul_neg, map_neg, map_smul, smul_eq_mul, _root_.sub_apply]
  ring

/-- Actual Fubini and exchange of variables prove the source identity.
Unit mass is used for the point subtraction, rather than silently dropped. -/
theorem correction_integral_eq {μ F : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume) {R r : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    (hRr : R < r) (hF : ∀ x : Plane, ‖x‖ < r → ContDiffAt ℝ 2 F x)
    (hmass : (∫ x : Plane, μ x) = 1) :
    Integrable (fun x : Plane => μ x * fderiv ℝ F x (canonicalVelocity μ x - kernel x)) volume ∧
      Integrable (symmetricDensity μ F) (volume.prod volume) ∧
      (∫ x : Plane, μ x * fderiv ℝ F x (canonicalVelocity μ x - kernel x)) =
        ∫ q : Plane × Plane, symmetricDensity μ F q ∂volume.prod volume := by
  have hi := integrable_rawDensity h1 hTop hs hRr hF
  have hp := integrable_pointDensity h1 hTop hs hRr hF
  have hμ := memLp_one_iff_integrable.mp h1
  have hpp : Integrable (pointProductDensity μ F) (volume.prod volume) := hp.mul_prod hμ
  have his := hi.swap
  have hpps := hpp.swap
  have heq : symmetricDensity μ F = fun q => (1 / 2 : ℝ) *
      (rawDensity μ F q + rawDensity μ F q.swap -
        pointProductDensity μ F q - pointProductDensity μ F q.swap) :=
    funext (symmetricDensity_eq μ F)
  have hsym : Integrable (symmetricDensity μ F) (volume.prod volume) := by
    rw [heq]
    exact (((hi.add his).sub hpp).sub hpps).const_mul _
  have houter : Integrable (fun x : Plane => μ x * fderiv ℝ F x (canonicalVelocity μ x)) volume :=
    hi.integral_prod_left.congr (Eventually.of_forall fun x => (raw_row_integral h1 hTop x).2)
  have hraw : (∫ q : Plane × Plane, rawDensity μ F q ∂volume.prod volume) =
      ∫ x : Plane, μ x * fderiv ℝ F x (canonicalVelocity μ x) :=
    (integral_prod _ hi).trans (integral_congr_ae (Eventually.of_forall fun x => (raw_row_integral h1 hTop x).2))
  have hpoint : (∫ q : Plane × Plane, pointProductDensity μ F q ∂volume.prod volume) =
      ∫ x : Plane, pointDensity μ F x := by
    change (∫ q : Plane × Plane, pointDensity μ F q.1 * μ q.2 ∂volume.prod volume) = _
    rw [integral_prod_mul, hmass, mul_one]
  have hself : (fun x : Plane => μ x * fderiv ℝ F x (canonicalVelocity μ x - kernel x)) =
      fun x => μ x * fderiv ℝ F x (canonicalVelocity μ x) - pointDensity μ F x := by
    funext x
    simp only [map_sub, pointDensity]
    ring
  refine ⟨by rw [hself]; exact houter.sub hp, hsym, ?_⟩
  have hlin1 := integral_sub ((hi.add his).sub hpp) hpps
  have hlin2 := integral_sub (hi.add his) hpp
  have hlin3 := integral_add hi his
  dsimp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply] at hlin1 hlin2 hlin3
  rw [hself, integral_sub houter hp, heq, integral_const_mul]
  rw [hlin1, hlin2, hlin3, integral_prod_swap (rawDensity μ F),
    integral_prod_swap (pointProductDensity μ F), hpoint, hraw]
  ring

/-- Integrating the actual pointwise nu24 bound gives the source
correction estimate 6 C M1 M23, with genuine integrability already proved. -/
theorem correction_integral_bound {μ F : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) {R r C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    (hRr : R < r) (hF : ∀ x : Plane, ‖x‖ < r → ContDiffAt ℝ 2 F x)
    (hD : ∀ x : Plane, ‖x‖ < r → ‖fderiv ℝ F x‖ ≤ C * ‖x‖ ^ 25)
    (hH : ∀ x : Plane, ‖x‖ < r → ‖iteratedFDeriv ℝ 2 F x‖ ≤ C * ‖x‖ ^ 24)
    (hmass : (∫ x : Plane, μ x) = 1) :
    |∫ x : Plane, μ x * fderiv ℝ F x (canonicalVelocity μ x - kernel x)| ≤
      6 * C * radialMoment μ 1 * radialMoment μ 23 := by
  have hId := correction_integral_eq h1 hTop hs hRr hF hmass
  have hM := integral_minmax_le hTop hpos hs 23
  rw [hId.2.2, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ q : Plane × Plane, (3 * C) * minmaxDensity μ 23 q ∂volume.prod volume := by
      apply norm_integral_le_of_norm_le (hM.1.const_mul (3 * C))
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpos,
        Measure.quasiMeasurePreserving_snd.ae hpos, Measure.quasiMeasurePreserving_fst.ae hs,
        Measure.quasiMeasurePreserving_snd.ae hs] with q hx hy hsx hsy
      by_cases hμx : μ q.1 = 0
      · simp only [symmetricDensity, minmaxDensity, hμx, zero_mul, norm_zero, mul_zero, le_refl]
      by_cases hμy : μ q.2 = 0
      · simp only [symmetricDensity, minmaxDensity, hμy, mul_zero, zero_mul, norm_zero, le_refl]
      have hxr : ‖q.1‖ < r := (show ‖q.1‖ ≤ R by
        have hm : q.1 ∈ Metric.closedBall (0 : Plane) R := by_contra fun hn => hμx (hsx hn)
        simpa only [Metric.mem_closedBall, dist_zero_right] using hm).trans_lt hRr
      have hyr : ‖q.2‖ < r := (show ‖q.2‖ ≤ R by
        have hm : q.2 ∈ Metric.closedBall (0 : Plane) R := by_contra fun hn => hμy (hsy hn)
        simpa only [Metric.mem_closedBall, dist_zero_right] using hm).trans_lt hRr
      have hw : 0 ≤ μ q.1 * μ q.2 := mul_nonneg hx hy
      rw [symmetricDensity, norm_mul, Real.norm_of_nonneg hw, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (abs_symmetricKernel_twentyFour hC hF hD hH hxr hyr) hw).trans_eq
        (by dsimp only [minmaxDensity]; ring)
    _ = 3 * C * ∫ q : Plane × Plane, minmaxDensity μ 23 q ∂volume.prod volume := integral_const_mul _ _
    _ ≤ (3 * C) * (2 * radialMoment μ 1 * radialMoment μ 23) :=
      mul_le_mul_of_nonneg_left hM.2 (by positivity)
    _ = _ := by ring

/-- The fixed support radius gives the exact two-power moment reduction. -/
theorem radialMoment_twentyThree_le {μ : Plane → ℝ} (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) :
    radialMoment μ 23 ≤ R ^ 2 * radialMoment μ 21 := by
  have h23 := integrable_radial_moment hTop hs 23
  have h21 := integrable_radial_moment hTop hs 21
  calc
    _ ≤ ∫ x : Plane, R ^ 2 * (μ x * ‖x‖ ^ 21) := by
      apply integral_mono_ae h23 (h21.const_mul (R ^ 2))
      filter_upwards [hpos, hs] with x hx hsx
      by_cases hm : x ∈ Metric.closedBall (0 : Plane) R
      · have hn : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hm
        have hp : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hn 2
        calc
          _ = (μ x * ‖x‖ ^ 21) * ‖x‖ ^ 2 := by rw [show (23 : ℕ) = 21 + 2 by norm_num, pow_add]; ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)
      · simp only [hsx hm, zero_mul, mul_zero, le_refl]
    _ = _ := integral_const_mul _ _

/-- The same correction contribution has the source radial-rate scale
after the actual support bound maxnorm^2 <= R^2 is applied. -/
theorem correction_integral_bound_radius {μ F : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) {R r C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    (hRr : R < r) (hF : ∀ x : Plane, ‖x‖ < r → ContDiffAt ℝ 2 F x)
    (hD : ∀ x : Plane, ‖x‖ < r → ‖fderiv ℝ F x‖ ≤ C * ‖x‖ ^ 25)
    (hH : ∀ x : Plane, ‖x‖ < r → ‖iteratedFDeriv ℝ 2 F x‖ ≤ C * ‖x‖ ^ 24)
    (hmass : (∫ x : Plane, μ x) = 1) :
    |∫ x : Plane, μ x * fderiv ℝ F x (canonicalVelocity μ x - kernel x)| ≤
      6 * C * R ^ 2 * radialMoment μ 1 * radialMoment μ 21 := by
  have hM1 : 0 ≤ radialMoment μ 1 := integral_nonneg_of_ae
    (hpos.mono fun x hx => mul_nonneg hx (pow_nonneg (norm_nonneg _) _))
  calc
    _ ≤ 6 * C * radialMoment μ 1 * radialMoment μ 23 :=
      correction_integral_bound h1 hTop hpos hC hs hRr hF hD hH hmass
    _ ≤ 6 * C * radialMoment μ 1 * (R ^ 2 * radialMoment μ 21) :=
      mul_le_mul_of_nonneg_left (radialMoment_twentyThree_le hTop hpos hs) (by positivity)
    _ = _ := by ring

end EulerLean.Patch.AdaptedSelfMomentIntegral

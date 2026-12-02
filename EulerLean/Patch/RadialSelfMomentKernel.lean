import EulerLean.Patch.HighMoment
import EulerLean.Patch.CenteredDensityEstimate

/-!
# Actual integrable radial self-moment symmetrization

Source: PDF pp.78--79, the radial self-interaction preceding (7.7).
The already proved `HighMoment` kernel bound includes the exact factor12
for nu=24. Here genuine singular-product and weighted-row integrability
justify the actual exchange of variables and the symmetric integral.
Compact essential support suffices; no pointwise representative replacement,
self-bound oracle, transported moment law or concentration is assumed.
-/

noncomputable section
namespace EulerLean.Patch.RadialSelfMomentKernel

open Set Filter MeasureTheory Euler KernelMoment HighMoment
open scoped ENNReal Topology

def radialMoment (μ : Plane → ℝ) (k : ℕ) : ℝ := ∫ x : Plane, μ x * ‖x‖ ^ k

def rawDensity (μ : Plane → ℝ) (k : ℕ) (q : Plane × Plane) : ℝ :=
  inner ℝ (‖q.1‖ ^ k • q.1) (interactionDensity μ μ q)

def symmetricDensity (μ : Plane → ℝ) (k : ℕ) (q : Plane × Plane) : ℝ :=
  (μ q.1 * μ q.2) * radialPowerKernel k q.1 q.2

/-- A true continuous vector weight is bounded on the actual essential
support before multiplying the genuinely integrable singular pair density. -/
theorem integrable_inner_interaction {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0)
    {W : Plane → Plane} (hW : Continuous W) :
    Integrable (fun q : Plane × Plane => inner ℝ (W q.1) (interactionDensity μ μ q)) (volume.prod volume) := by
  have hi := integrable_interactionDensity h1 hTop h1
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) R).exists_bound_of_continuousOn hW.continuousOn
  have hm : AEStronglyMeasurable (fun q : Plane × Plane => inner ℝ (W q.1) (interactionDensity μ μ q))
      (volume.prod volume) := (hW.comp continuous_fst).aestronglyMeasurable.inner hi.aestronglyMeasurable
  apply (hi.norm.const_mul C).mono' hm
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with q hq
  by_cases hz : μ q.1 = 0
  · simp only [interactionDensity, hz, zero_mul, zero_smul, inner_zero_right, norm_zero, mul_zero, le_refl]
  · have hmem : q.1 ∈ Metric.closedBall (0 : Plane) R := by_contra fun hn => hz (hq hn)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC _ hmem) (norm_nonneg _))

theorem integrable_rawDensity {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) (k : ℕ) :
    Integrable (rawDensity μ k) (volume.prod volume) :=
  integrable_inner_interaction h1 hTop hs ((continuous_norm.pow k).smul continuous_id)

theorem rawDensity_add_swap (μ : Plane → ℝ) (k : ℕ) (q : Plane × Plane) :
    rawDensity μ k q + rawDensity μ k q.swap = symmetricDensity μ k q := by
  unfold rawDensity
  rw [interactionDensity_swap]
  simp only [Prod.fst_swap, inner_neg_right]
  simp only [symmetricDensity, radialPowerKernel, inner_sub_left, interactionDensity, real_inner_smul_right]
  ring

/-- The genuinely integrable two-label exchange proves the exact factor2
before the nu/2 prefactor is inserted. -/
theorem symmetric_integral_eq {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) (k : ℕ) :
    Integrable (symmetricDensity μ k) (volume.prod volume) ∧
      (∫ q : Plane × Plane, symmetricDensity μ k q ∂volume.prod volume) =
        2 * ∫ q : Plane × Plane, rawDensity μ k q ∂volume.prod volume := by
  have hi := integrable_rawDensity h1 hTop hs k
  have hj : Integrable (fun q : Plane × Plane => rawDensity μ k q.swap) (volume.prod volume) := hi.swap
  have heq : symmetricDensity μ k = fun q => rawDensity μ k q + rawDensity μ k q.swap :=
    funext fun q => (rawDensity_add_swap μ k q).symm
  refine ⟨(hi.add hj).congr (Eventually.of_forall fun q => (congrFun heq q).symm), ?_⟩
  have hswap : (∫ q : Plane × Plane, rawDensity μ k q.swap ∂volume.prod volume) =
      ∫ q : Plane × Plane, rawDensity μ k q ∂volume.prod volume := integral_prod_swap _
  rw [heq, integral_add hi hj, hswap]
  ring

/-- Every singular row is genuinely integrable before its fixed inner
product is commuted through the integral. -/
theorem raw_integral_eq {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) (k : ℕ) :
    Integrable (fun x : Plane => μ x * inner ℝ (‖x‖ ^ k • x) (canonicalVelocity μ x)) volume ∧
      (∫ q : Plane × Plane, rawDensity μ k q ∂volume.prod volume) =
        ∫ x : Plane, μ x * inner ℝ (‖x‖ ^ k • x) (canonicalVelocity μ x) := by
  have hi := integrable_rawDensity h1 hTop hs k
  have heq (x : Plane) : (∫ y : Plane, rawDensity μ k (x, y)) =
      μ x * inner ℝ (‖x‖ ^ k • x) (canonicalVelocity μ x) := by
    have hrow : Integrable (fun y : Plane => interactionDensity μ μ (x, y)) volume := by
      apply ((integrable_vorticity_smul_kernel_of_memLp_one_top h1 hTop x).smul (μ x)).congr
      exact Eventually.of_forall fun y => by simp only [interactionDensity, Pi.smul_apply, smul_smul]
    change (∫ y : Plane, inner ℝ (‖x‖ ^ k • x) (interactionDensity μ μ (x, y))) = _
    rw [integral_inner hrow, integral_interactionDensity_right, real_inner_smul_right]
  exact ⟨hi.integral_prod_left.congr (Eventually.of_forall heq),
    (integral_prod _ hi).trans (integral_congr_ae (Eventually.of_forall heq))⟩

/-- The subtracted point self-velocity vanishes in the actual radial
pairing, including at zero, with no punctured-domain convention. -/
theorem radial_point_pairing_zero (k : ℕ) (x : Plane) :
    inner ℝ (‖x‖ ^ k • x) (kernel x) = 0 := by
  rw [real_inner_smul_left, Vortex.inner_self_kernel, mul_zero]

/-- Exact nu24 source identity for the ACTUAL subtracted canonical self
field; all weighted integrals are certified before symmetrization. -/
theorem radial_twentyFour_identity {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) :
    Integrable (fun x : Plane => μ x * inner ℝ (‖x‖ ^ 22 • x) (canonicalVelocity μ x - kernel x)) volume ∧
      Integrable (fun q : Plane × Plane => (μ q.1 * μ q.2) * radialTwentyFourKernel q.1 q.2)
        (volume.prod volume) ∧
      24 * (∫ x : Plane, μ x * inner ℝ (‖x‖ ^ 22 • x) (canonicalVelocity μ x - kernel x)) =
        ∫ q : Plane × Plane, (μ q.1 * μ q.2) * radialTwentyFourKernel q.1 q.2 ∂volume.prod volume := by
  have hr := raw_integral_eq h1 hTop hs 22
  have hsym := symmetric_integral_eq h1 hTop hs 22
  have hrow : (fun x : Plane => μ x * inner ℝ (‖x‖ ^ 22 • x) (canonicalVelocity μ x - kernel x)) =
      fun x => μ x * inner ℝ (‖x‖ ^ 22 • x) (canonicalVelocity μ x) := by
    funext x
    rw [inner_sub_right, radial_point_pairing_zero, sub_zero]
  have hpair : (fun q : Plane × Plane => (μ q.1 * μ q.2) * radialTwentyFourKernel q.1 q.2) =
      fun q => 12 * symmetricDensity μ 22 q := by
    funext q
    simp only [radialTwentyFourKernel, symmetricDensity]
    ring
  refine ⟨by rw [hrow]; exact hr.1, ?_, ?_⟩
  · rw [hpair]
    exact hsym.1.const_mul _
  · rw [hrow, hpair, integral_const_mul, hsym.2, hr.2]
    ring

/-- The actual weight obtained after radial cancellation. -/
def minmaxDensity (μ : Plane → ℝ) (k : ℕ) (q : Plane × Plane) : ℝ :=
  (μ q.1 * μ q.2) * (min ‖q.1‖ ‖q.2‖ * max ‖q.1‖ ‖q.2‖ ^ k)

theorem minmax_le (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b * max a b ^ k ≤ a * b ^ k + a ^ k * b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg ha _) hb)
  · rw [min_eq_right hba, max_eq_left hba]
    rw [mul_comm b]
    exact le_add_of_nonneg_left (mul_nonneg ha (pow_nonneg hb _))

theorem integrable_radial_moment {μ : Plane → ℝ} (hTop : MemLp μ ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) (k : ℕ) :
    Integrable (fun x : Plane => μ x * ‖x‖ ^ k) volume :=
  CenteredDensityEstimate.integrable_weighted hTop hs (continuous_norm.pow k).continuousOn

/-- Genuine weighted product integrability precedes enlarging either half
of the pair domain. The source factor2 is retained exactly. -/
theorem integral_minmax_le {μ : Plane → ℝ} (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) (k : ℕ) :
    Integrable (minmaxDensity μ k) (volume.prod volume) ∧
      (∫ q : Plane × Plane, minmaxDensity μ k q ∂volume.prod volume) ≤
        2 * radialMoment μ 1 * radialMoment μ k := by
  have h1 := integrable_radial_moment hTop hs 1
  have hk := integrable_radial_moment hTop hs k
  have hLeft := h1.mul_prod hk
  have hRight := hk.mul_prod h1
  have hG : Integrable (fun q : Plane × Plane =>
      (μ q.1 * ‖q.1‖ ^ 1) * (μ q.2 * ‖q.2‖ ^ k) +
        (μ q.1 * ‖q.1‖ ^ k) * (μ q.2 * ‖q.2‖ ^ 1)) (volume.prod volume) := hLeft.add hRight
  have hm : AEStronglyMeasurable (minmaxDensity μ k) (volume.prod volume) :=
    (hTop.aestronglyMeasurable.comp_fst.mul hTop.aestronglyMeasurable.comp_snd).mul
      (((continuous_fst.norm.min continuous_snd.norm).mul
        ((continuous_fst.norm.max continuous_snd.norm).pow k)).aestronglyMeasurable)
  have hb : ∀ᵐ q : Plane × Plane ∂(volume.prod volume), ‖minmaxDensity μ k q‖ ≤
      (μ q.1 * ‖q.1‖ ^ 1) * (μ q.2 * ‖q.2‖ ^ k) +
        (μ q.1 * ‖q.1‖ ^ k) * (μ q.2 * ‖q.2‖ ^ 1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpos,
      Measure.quasiMeasurePreserving_snd.ae hpos] with q hx hy
    have hw : 0 ≤ μ q.1 * μ q.2 := mul_nonneg hx hy
    have hf : 0 ≤ min ‖q.1‖ ‖q.2‖ * max ‖q.1‖ ‖q.2‖ ^ k :=
      mul_nonneg (le_min (norm_nonneg _) (norm_nonneg _))
        (pow_nonneg ((norm_nonneg q.1).trans (le_max_left _ _)) _)
    rw [minmaxDensity, Real.norm_of_nonneg (mul_nonneg hw hf)]
    exact (mul_le_mul_of_nonneg_left (minmax_le k (norm_nonneg _) (norm_nonneg _)) hw).trans_eq (by simp only [pow_one]; ring)
  have hi : Integrable (minmaxDensity μ k) (volume.prod volume) := hG.mono' hm hb
  have hle : ∀ᵐ q : Plane × Plane ∂(volume.prod volume), minmaxDensity μ k q ≤
      (μ q.1 * ‖q.1‖ ^ 1) * (μ q.2 * ‖q.2‖ ^ k) +
        (μ q.1 * ‖q.1‖ ^ k) * (μ q.2 * ‖q.2‖ ^ 1) := by
    filter_upwards [hb] with q hq
    rw [Real.norm_eq_abs] at hq
    exact (le_abs_self _).trans hq
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ q : Plane × Plane,
        (μ q.1 * ‖q.1‖ ^ 1) * (μ q.2 * ‖q.2‖ ^ k) +
          (μ q.1 * ‖q.1‖ ^ k) * (μ q.2 * ‖q.2‖ ^ 1) ∂volume.prod volume := integral_mono_ae hi hG hle
    _ = _ := by
      rw [integral_add hLeft hRight,
        integral_prod_mul (fun x : Plane => μ x * ‖x‖ ^ 1) (fun x : Plane => μ x * ‖x‖ ^ k),
        integral_prod_mul (fun x : Plane => μ x * ‖x‖ ^ k) (fun x : Plane => μ x * ‖x‖ ^ 1)]
      change radialMoment μ 1 * radialMoment μ k + radialMoment μ k * radialMoment μ 1 = _
      ring

/-- Integrating the already proved physical nu24 pointwise kernel bound
gives the source radial self-interaction estimate with explicit constant528.
Neither a high-moment interpolation nor a concentration bound is assumed. -/
theorem radial_twentyFour_rate_bound {μ : Plane → ℝ}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ x = 0) :
    |24 * (∫ x : Plane, μ x * inner ℝ (‖x‖ ^ 22 • x) (canonicalVelocity μ x - kernel x))| ≤
      528 * radialMoment μ 1 * radialMoment μ 21 := by
  have hId := radial_twentyFour_identity h1 hTop hs
  have hM := integral_minmax_le hTop hpos hs 21
  rw [hId.2.2, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ q : Plane × Plane, 264 * minmaxDensity μ 21 q ∂volume.prod volume := by
      apply norm_integral_le_of_norm_le (hM.1.const_mul 264)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpos,
        Measure.quasiMeasurePreserving_snd.ae hpos] with q hx hy
      have hw : 0 ≤ μ q.1 * μ q.2 := mul_nonneg hx hy
      rw [norm_mul, Real.norm_of_nonneg hw, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (abs_radialTwentyFourKernel_le q.1 q.2) hw).trans_eq
        (by dsimp [minmaxDensity]; ring)
    _ = 264 * ∫ q : Plane × Plane, minmaxDensity μ 21 q ∂volume.prod volume := integral_const_mul _ _
    _ ≤ 264 * (2 * radialMoment μ 1 * radialMoment μ 21) :=
      mul_le_mul_of_nonneg_left hM.2 (by norm_num)
    _ = _ := by ring

end EulerLean.Patch.RadialSelfMomentKernel

import EulerLean.Patch.CentroidAveragingError
import EulerLean.Patch.PairVariance
import EulerLean.Vortex.ConfigurationField

/-!
# Neutral four-patch Taylor expansion about the actual arithmetic mean

Source PDF p.33, proof of (4.6). Two PRIMARY convex mean-value estimates
supply the vector Taylor remainder on ONE whole convex region. Genuine
compact weighted first/second moments precede the exact arbitrary-base
variance shift, CLM/integral commutation and every subtraction. The four
literal signs (1,1,-1,-1) cancel the constant term; the linear term is
exactly twice the actual physical signed midpoint offset. Neither the
midpoint nor the signed impulse is assumed zero.

The mean is the literal unweighted four-centroid arithmetic mean, and
its common-ball membership follows from the honest center localization.
This is a static estimate: no velocity/centroid/midpoint ODE, time jet,
transport, concentration, future confinement or source bootstrap is
assumed or concluded. The source's integral Taylor formula is bounded
with the harmless coarse constant ONE rather than its sharp half.
-/

noncomputable section
namespace EulerLean.Patch.NeutralClusterVelocityTaylor
open Set Filter MeasureTheory CorrectedEnergyStatic
open scoped ENNReal Topology

/-- Actual Hessian control on one convex set yields a vector Taylor remainder. -/
theorem convex_remainder_bound {V : Plane → Plane} {S : Set Plane} {H : ℝ}
    (hS : Convex ℝ S) (hV : ∀ z ∈ S, ContDiffAt ℝ 2 V z)
    (hH : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ V) z‖ ≤ H)
    {c x : Plane} (hc : c ∈ S) (hx : x ∈ S) :
    ‖V x - V c - fderiv ℝ V c (x - c)‖ ≤ H * ‖x - c‖ ^ 2 := by
  have hH0 : 0 ≤ H := (norm_nonneg (fderiv ℝ (fderiv ℝ V) c)).trans (hH c hc)
  have hD (z : Plane) (hz : z ∈ S) :
      ‖fderiv ℝ V z - fderiv ℝ V c‖ ≤ H * ‖z - c‖ :=
    hS.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => ((hV w hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      hH hc hz
  let Q : Plane → Plane := fun z => V z - V c - fderiv ℝ V c (z - c)
  have hQ (z : Plane) (hz : z ∈ S) :
      HasFDerivAt Q (fderiv ℝ V z - fderiv ℝ V c) z := by
    have hv := ((hV z hz).differentiableAt (by norm_num)).hasFDerivAt
    convert! (hv.sub_const (V c)).sub ((fderiv ℝ V c).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const c)) using 1
  have hseg := hS.segment_subset hc hx
  have hm := (convex_segment c x).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hQ z (hseg hz)).differentiableAt)
    (fun z hz => by
      rw [(hQ z (hseg hz)).fderiv]
      exact (hD z (hseg hz)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hH0))
    (left_mem_segment ℝ c x) (right_mem_segment ℝ c x)
  simpa only [Q, sub_self, map_zero, sub_zero, pow_two, mul_assoc] using hm

/-- Genuine second moments about an arbitrary point split into the actual
unit-mass variance and the squared displacement of the actual centroid. -/
theorem second_moment_shift {μ : Plane → ℝ} (hTop : MemLp μ ⊤ volume)
    (hmass : (∫ x : Plane, μ x) = 1) {d : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall d R → μ x = 0)
    (c : Plane) :
    Integrable (fun x : Plane => μ x * ‖x - c‖ ^ 2) volume ∧
      (∫ x : Plane, μ x * ‖x - c‖ ^ 2) = variance μ + ‖center μ - c‖ ^ 2 := by
  let b := center μ
  obtain ⟨hμ, hv, hq⟩ := PairVariance.integrable_centered_moments hTop hs b
  have hqc := (PairVariance.integrable_centered_moments hTop hs c).2.2
  have hcross : Integrable (fun x : Plane => μ x * inner ℝ (b - c) (x - b)) volume := by
    simpa only [map_smul, smul_eq_mul, innerSL_apply_apply] using
      (innerSL ℝ (b - c)).integrable_comp hv
  have hzero : (∫ x : Plane, μ x * inner ℝ (b - c) (x - b)) = 0 := by
    calc
      _ = (innerSL ℝ (b - c)) (∫ x : Plane, μ x • (x - b)) := by
        simpa only [map_smul, smul_eq_mul, innerSL_apply_apply] using
          (innerSL ℝ (b - c)).integral_comp_comm hv
      _ = 0 := by
        rw [show (∫ x : Plane, μ x • (x - b)) = 0 from
          CenteredDensityEstimate.first_moment_centroid hTop hs hmass, map_zero]
  have hconst : Integrable (fun x : Plane => μ x * ‖b - c‖ ^ 2) volume := hμ.mul_const _
  have heq (x : Plane) : μ x * ‖x - c‖ ^ 2 =
      μ x * ‖x - b‖ ^ 2 + 2 * (μ x * inner ℝ (b - c) (x - b)) + μ x * ‖b - c‖ ^ 2 := by
    have hnorm : ‖x - c‖ ^ 2 = ‖x - b‖ ^ 2 + 2 * inner ℝ (b - c) (x - b) + ‖b - c‖ ^ 2 := by
      rw [show x - c = (x - b) + (b - c) by abel, norm_add_sq_real, real_inner_comm]
    rw [hnorm]
    ring
  refine ⟨hqc, ?_⟩
  have hs1 := integral_add hq (hcross.const_mul 2)
  have hs2 := integral_add (hq.add (hcross.const_mul 2)) hconst
  dsimp only [Pi.add_apply] at hs1 hs2
  rw [integral_congr_ae (Eventually.of_forall heq), hs2, hs1, integral_const_mul, hzero,
    mul_zero, add_zero, integral_mul_const, hmass, one_mul]
  rfl

/-- Genuine compact weighted integrability precedes the Taylor-average
identity and the exact unit-mass second-moment shift. -/
theorem average_remainder_bound {μ : Plane → ℝ} {V : Plane → Plane}
    {S : Set Plane} {H : ℝ} (hS : Convex ℝ S)
    (hV : ∀ z ∈ S, ContDiffAt ℝ 2 V z)
    (hH : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ V) z‖ ≤ H)
    (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x)
    (hmass : (∫ x : Plane, μ x) = 1) {d : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall d R → μ x = 0)
    (hsub : Metric.closedBall d R ⊆ S) {c : Plane} (hc : c ∈ S) :
    Integrable (fun x : Plane => μ x • V x) volume ∧
      Integrable (fun x : Plane => μ x * ‖x - c‖ ^ 2) volume ∧
      Integrable (fun x : Plane => μ x • (V x - V c - fderiv ℝ V c (x - c))) volume ∧
      (∫ x : Plane, μ x • (V x - V c - fderiv ℝ V c (x - c))) =
        (∫ x : Plane, μ x • V x) - V c - fderiv ℝ V c (center μ - c) ∧
      ‖(∫ x : Plane, μ x • V x) - V c - fderiv ℝ V c (center μ - c)‖ ≤
        H * (variance μ + ‖center μ - c‖ ^ 2) := by
  obtain ⟨hμ, hv, hq⟩ := PairVariance.integrable_centered_moments hTop hs c
  have hμV : Integrable (fun x : Plane => μ x • V x) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs
      (fun x hx => (hV x (hsub hx)).continuousAt.continuousWithinAt)
  have hμx : Integrable (fun x : Plane => μ x • x) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs continuousOn_id
  have hμc : Integrable (fun x : Plane => μ x • c) volume := hμ.smul_const c
  have hfirst : (∫ x : Plane, μ x • (x - c)) = center μ - c := by
    simp_rw [smul_sub]
    rw [integral_sub hμx hμc, integral_smul_const, hmass, one_smul]
    rfl
  have hμC : Integrable (fun x : Plane => μ x • V c) volume := hμ.smul_const _
  have hμD : Integrable (fun x : Plane => μ x • fderiv ℝ V c (x - c)) volume := by
    simpa only [map_smul] using (fderiv ℝ V c).integrable_comp hv
  have hD : (∫ x : Plane, μ x • fderiv ℝ V c (x - c)) = fderiv ℝ V c (center μ - c) := by
    calc
      _ = fderiv ℝ V c (∫ x : Plane, μ x • (x - c)) := by
        simpa only [map_smul] using (fderiv ℝ V c).integral_comp_comm hv
      _ = _ := by rw [hfirst]
  have heq : (fun x : Plane => μ x • (V x - V c - fderiv ℝ V c (x - c))) =
      fun x => (μ x • V x - μ x • V c) - μ x • fderiv ℝ V c (x - c) := by
    funext x
    simp only [smul_sub]
  have hrem : Integrable (fun x : Plane => μ x • (V x - V c - fderiv ℝ V c (x - c))) volume := by
    rw [heq]
    exact (hμV.sub hμC).sub hμD
  have hremEq : (∫ x : Plane, μ x • (V x - V c - fderiv ℝ V c (x - c))) =
      (∫ x : Plane, μ x • V x) - V c - fderiv ℝ V c (center μ - c) := by
    have hs1 := integral_sub hμV hμC
    have hs2 := integral_sub (hμV.sub hμC) hμD
    dsimp only [Pi.sub_apply] at hs1 hs2
    rw [heq, hs2, hs1, integral_smul_const, hmass, one_smul, hD]
  refine ⟨hμV, hq, hrem, hremEq, ?_⟩
  rw [← hremEq, ← (second_moment_shift hTop hmass hs c).2, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hq.const_mul H)
  filter_upwards [hpos, hs] with x hx hsx
  by_cases hin : x ∈ Metric.closedBall d R
  · rw [norm_smul, Real.norm_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_left (convex_remainder_bound hS hV hH hc (hsub hin)) hx).trans_eq (by ring)
  · simp only [hsx hin, zero_smul, norm_zero, zero_mul, mul_zero, le_refl]

/-- Neutral signs cancel the constant term. The linear term is exactly twice
the actual signed midpoint offset, with no zero-impulse assumption. -/
theorem four_patch_bound {μ : Fin 4 → Plane → ℝ} {V : Plane → Plane}
    {S : Set Plane} {H : ℝ} (hS : Convex ℝ S)
    (hV : ∀ z ∈ S, ContDiffAt ℝ 2 V z)
    (hH : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ V) z‖ ≤ H)
    (hTop : ∀ i, MemLp (μ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i x)
    (hmass : ∀ i, (∫ x : Plane, μ i x) = 1) {d : Plane} {R : ℝ}
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall d R → μ i x = 0)
    (hsub : Metric.closedBall d R ⊆ S) {c : Plane} (hc : c ∈ S) :
    (∀ i, Integrable (fun x : Plane => μ i x • V x) volume ∧
      Integrable (fun x : Plane => μ i x * ‖x - c‖ ^ 2) volume) ∧
    ‖(∑ i, Vortex.ConfigurationField.strength i • ∫ x : Plane, μ i x • V x) -
      (2 : ℝ) • fderiv ℝ V c (Vortex.midpointOffset
        (center (μ 0)) (center (μ 1)) (center (μ 2)) (center (μ 3)))‖ ≤
      H * ((∑ i, ‖center (μ i) - c‖ ^ 2) + ∑ i, variance (μ i)) := by
  let b : Fin 4 → Plane := fun i => center (μ i)
  let χ := Vortex.midpointOffset (b 0) (b 1) (b 2) (b 3)
  let Q : Fin 4 → Plane := fun i =>
    (∫ x : Plane, μ i x • V x) - V c - fderiv ℝ V c (b i - c)
  have ha (i : Fin 4) := average_remainder_bound hS hV hH (hTop i) (hpos i)
    (hmass i) (hs i) hsub hc
  have haxis : (∑ i, Vortex.ConfigurationField.strength i • (b i - c)) = (2 : ℝ) • χ := by
    calc
      _ = b 0 + b 1 - b 2 - b 3 := by
        simp [Vortex.ConfigurationField.strength, Fin.sum_univ_succ]
        abel
      _ = _ := by
        simpa only [one_smul, mul_one] using Vortex.signed_impulse_eq 1 (b 0) (b 1) (b 2) (b 3)
  have hconst : (∑ i : Fin 4, Vortex.ConfigurationField.strength i • V c) = 0 := by
    simp [Vortex.ConfigurationField.strength, Fin.sum_univ_succ]
  have hlinear : (∑ i, Vortex.ConfigurationField.strength i • fderiv ℝ V c (b i - c)) =
      (2 : ℝ) • fderiv ℝ V c χ := by
    simp only [← map_smul]
    rw [← map_sum, haxis, map_smul]
  have heq : (∑ i, Vortex.ConfigurationField.strength i • Q i) =
      (∑ i, Vortex.ConfigurationField.strength i • ∫ x : Plane, μ i x • V x) -
        (2 : ℝ) • fderiv ℝ V c χ := by
    simp only [Q, smul_sub, Finset.sum_sub_distrib, hconst, sub_zero, hlinear]
  refine ⟨fun i => ⟨(ha i).1, (ha i).2.1⟩, ?_⟩
  change ‖(∑ i, Vortex.ConfigurationField.strength i • ∫ x : Plane, μ i x • V x) -
    (2 : ℝ) • fderiv ℝ V c χ‖ ≤ _
  rw [← heq]
  calc
    _ ≤ ∑ i, ‖Vortex.ConfigurationField.strength i • Q i‖ := norm_sum_le _ _
    _ = ∑ i, ‖Q i‖ := by
      apply Finset.sum_congr rfl
      intro i _
      have he : |Vortex.ConfigurationField.strength i| = 1 := by fin_cases i <;> norm_num [Vortex.ConfigurationField.strength]
      rw [norm_smul, Real.norm_eq_abs, he, one_mul]
    _ ≤ ∑ i, H * (variance (μ i) + ‖b i - c‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => (ha i).2.2.2.2
    _ = H * ((∑ i, ‖b i - c‖ ^ 2) + ∑ i, variance (μ i)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, add_comm]

/-- The literal arithmetic mean of four localized centers lies in their
common closed ball. No signed-impulse or zero-midpoint condition is used. -/
theorem mean_mem_closedBall (b : Fin 4 → Plane) {d : Plane} {R : ℝ}
    (hb : ∀ i, b i ∈ Metric.closedBall d R) :
    Vortex.centroid (b 0) (b 1) (b 2) (b 3) ∈ Metric.closedBall d R := by
  have heq : Vortex.centroid (b 0) (b 1) (b 2) (b 3) - d =
      (1/4 : ℝ) • ((b 0-d)+(b 1-d)+(b 2-d)+(b 3-d)) := by
    simp only [Vortex.centroid, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  have hn (i : Fin 4) : ‖b i-d‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hb i
  rw [Metric.mem_closedBall, dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/4)]
  have h0 := norm_add_le (b 0-d) (b 1-d)
  have h1 := norm_add_le ((b 0-d)+(b 1-d)) (b 2-d)
  have h2 := norm_add_le ((b 0-d)+(b 1-d)+(b 2-d)) (b 3-d)
  nlinarith only [h0, h1, h2, hn 0, hn 1, hn 2, hn 3]

/-- The actual arithmetic-mean expansion for the four source patches. -/
theorem about_mean_bound {μ : Fin 4 → Plane → ℝ} {V : Plane → Plane}
    {d : Plane} {R H : ℝ}
    (hV : ∀ z ∈ Metric.closedBall d R, ContDiffAt ℝ 2 V z)
    (hH : ∀ z ∈ Metric.closedBall d R, ‖fderiv ℝ (fderiv ℝ V) z‖ ≤ H)
    (hTop : ∀ i, MemLp (μ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i x)
    (hmass : ∀ i, (∫ x : Plane, μ i x) = 1)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall d R → μ i x = 0)
    (hb : ∀ i, center (μ i) ∈ Metric.closedBall d R) :
    let c := Vortex.centroid (center (μ 0)) (center (μ 1)) (center (μ 2)) (center (μ 3))
    let χ := Vortex.midpointOffset (center (μ 0)) (center (μ 1)) (center (μ 2)) (center (μ 3))
    (∀ i, Integrable (fun x : Plane => μ i x • V x) volume ∧
      Integrable (fun x : Plane => μ i x * ‖x - c‖ ^ 2) volume) ∧
      ‖(∑ i, Vortex.ConfigurationField.strength i • ∫ x : Plane, μ i x • V x) -
        (2 : ℝ) • fderiv ℝ V c χ‖ ≤
        H * ((∑ i, ‖center (μ i)-c‖ ^ 2) + ∑ i, variance (μ i)) := by
  exact four_patch_bound (convex_closedBall d R) hV hH hTop hpos hmass hs
    Subset.rfl (mean_mem_closedBall (fun i => center (μ i)) hb)

end EulerLean.Patch.NeutralClusterVelocityTaylor

import EulerLean.Patch.CenteredDensityEstimate
import EulerLean.Patch.KernelMoment
import EulerLean.Patch.LogarithmicTaylor
import EulerLean.Foundation.KernelThirdDerivative

/-!
# Actual vector averaging errors about the unit-mass centroid

Source: the centroid errors in Section 7.1. Genuine local C2 vector fields
have quadratic averaging errors after actual first-moment cancellation.
The physical kernel and its true iterated real derivative are used, with
absolute singular-product integrability before Fubini. No centroid velocity
law, Taylor remainder, time-energy control or concentration is assumed.
-/

noncomputable section
namespace EulerLean.Patch.CentroidAveragingError

open Set Filter MeasureTheory Euler KernelGradient
open scoped ENNReal Topology

/-- Two genuine convex mean-value estimates give the vector quadratic
remainder from the actual iterated Frechet derivative bound. -/
theorem vector_remainder_bound {V : Plane → Plane} {b : Plane} {r H : ℝ}
    (hr : 0 < r)
    (hV : ∀ x : Plane, ‖x - b‖ < 2 * r → ContDiffAt ℝ 2 V x)
    (hH : ∀ x : Plane, ‖x - b‖ < 2 * r → ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ H)
    {y : Plane} (hy : ‖y - b‖ < r) :
    ‖V y - V b - fderiv ℝ V b (y - b)‖ ≤ H * ‖y - b‖ ^ 2 := by
  have hb : ‖b - b‖ < 2 * r := by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hr
  have hH0 : 0 ≤ H := (norm_nonneg (fderiv ℝ (fderiv ℝ V) b)).trans (hH b hb)
  have hD (z : Plane) (hz : ‖z - b‖ < r) :
      ‖fderiv ℝ V z - fderiv ℝ V b‖ ≤ H * ‖z - b‖ := by
    have hin (w : Plane) (hw : w ∈ Metric.closedBall b ‖z - b‖) : ‖w - b‖ < 2 * r := by
      have hwn : ‖w - b‖ ≤ ‖z - b‖ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
      linarith
    exact (convex_closedBall b ‖z - b‖).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => ((hV w (hin w hw)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun w hw => hH w (hin w hw))
      (by simp : b ∈ Metric.closedBall b ‖z - b‖)
      (by simp only [Metric.mem_closedBall, dist_eq_norm, le_refl] : z ∈ Metric.closedBall b ‖z - b‖)
  let Q : Plane → Plane := fun z => V z - V b - fderiv ℝ V b (z - b)
  have hQ (z : Plane) (hz : ‖z - b‖ < 2 * r) :
      HasFDerivAt Q (fderiv ℝ V z - fderiv ℝ V b) z := by
    have hv := ((hV z hz).differentiableAt (by norm_num)).hasFDerivAt
    convert! (hv.sub_const (V b)).sub ((fderiv ℝ V b).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const b)) using 1
  have hin (z : Plane) (hz : z ∈ Metric.closedBall b ‖y - b‖) : ‖z - b‖ < r := by
    have hzn : ‖z - b‖ ≤ ‖y - b‖ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    exact hzn.trans_lt hy
  have hm := (convex_closedBall b ‖y - b‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hQ z (by linarith [hin z hz])).differentiableAt)
    (fun z hz => by
      rw [(hQ z (by linarith [hin z hz])).fderiv]
      exact (hD z (hin z hz)).trans (mul_le_mul_of_nonneg_left
        (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz) hH0))
    (by simp : b ∈ Metric.closedBall b ‖y - b‖)
    (by simp only [Metric.mem_closedBall, dist_eq_norm, le_refl] : y ∈ Metric.closedBall b ‖y - b‖)
  simpa only [Q, sub_self, map_zero, sub_zero, pow_two, mul_assoc] using hm

/-- True weighted vector integrability and actual centroid cancellation
turn the vector remainder into the source quadratic average bound. -/
theorem average_centroid_bound {μ : Plane → ℝ} {V : Plane → Plane} {r H : ℝ}
    (hr : 0 < r) (hTop : MemLp μ ⊤ volume)
    (hnonneg : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x)
    (hmass : (∫ x : Plane, μ x) = 1)
    (hs : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (∫ z : Plane, μ z • z) r → μ x = 0)
    (hV : ∀ x : Plane, ‖x - (∫ z : Plane, μ z • z)‖ < 2 * r → ContDiffAt ℝ 2 V x)
    (hH : ∀ x : Plane, ‖x - (∫ z : Plane, μ z • z)‖ < 2 * r →
      ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ H) :
    Integrable (fun x : Plane => μ x • V x) volume ∧
      Integrable (fun x : Plane => μ x * ‖x - (∫ z : Plane, μ z • z)‖ ^ 2) volume ∧
      ‖(∫ x : Plane, μ x • V x) - V (∫ z : Plane, μ z • z)‖ ≤
        H * ∫ x : Plane, μ x * ‖x - (∫ z : Plane, μ z • z)‖ ^ 2 := by
  let b := ∫ z : Plane, μ z • z
  have hs' : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b r → μ x = 0 := by
    filter_upwards [hs] with x hx
    exact fun hn => hx (fun h => hn (Metric.ball_subset_closedBall h))
  have hVc : ContinuousOn V (Metric.closedBall b r) := by
    intro x hx
    have hn : ‖x - b‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    exact (hV x (by change ‖x - b‖ < 2 * r; linarith)).continuousAt.continuousWithinAt
  have hμ : Integrable μ volume := by
    simpa only [smul_eq_mul, mul_one] using CenteredDensityEstimate.integrable_weighted
      hTop hs' (f := fun _ => (1 : ℝ)) continuousOn_const
  have hμV := CenteredDensityEstimate.integrable_weighted hTop hs' hVc
  have hμv : Integrable (fun x : Plane => μ x • (x - b)) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs' (continuous_id.sub continuous_const).continuousOn
  have hμq : Integrable (fun x : Plane => μ x * ‖x - b‖ ^ 2) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs' ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  have hcenter : (∫ x : Plane, μ x • (x - b)) = 0 :=
    CenteredDensityEstimate.first_moment_centroid hTop hs' hmass
  have hμD : Integrable (fun x : Plane => μ x • (fderiv ℝ V b (x - b))) volume := by
    simpa only [map_smul] using (fderiv ℝ V b).integrable_comp hμv
  have hDzero : (∫ x : Plane, μ x • (fderiv ℝ V b (x - b))) = 0 := by
    calc
      _ = fderiv ℝ V b (∫ x : Plane, μ x • (x - b)) := by
        simpa only [map_smul] using (fderiv ℝ V b).integral_comp_comm hμv
      _ = 0 := by rw [hcenter, map_zero]
  let Q : Plane → Plane := fun x => V x - V b - fderiv ℝ V b (x - b)
  have heq : (fun x : Plane => μ x • Q x) =
      fun x => (μ x • V x - μ x • V b) - μ x • (fderiv ℝ V b (x - b)) := by
    funext x
    simp only [Q, smul_sub]
  have hμC : Integrable (fun x : Plane => μ x • V b) volume := hμ.smul_const _
  have hsub : Integrable (fun x : Plane => μ x • V x - μ x • V b) volume := hμV.sub hμC
  have hrem : Integrable (fun x : Plane => μ x • Q x) volume := by
    rw [heq]
    exact hsub.sub hμD
  have hremEq : (∫ x : Plane, μ x • Q x) = (∫ x : Plane, μ x • V x) - V b := by
    rw [heq, integral_sub hsub hμD,
      integral_sub hμV hμC, integral_smul_const, hmass, one_smul, hDzero, sub_zero]
  refine ⟨hμV, hμq, ?_⟩
  change ‖(∫ x : Plane, μ x • V x) - V b‖ ≤ H * ∫ x : Plane, μ x * ‖x - b‖ ^ 2
  rw [← hremEq, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hμq.const_mul H)
  filter_upwards [hnonneg, hs] with x hx hsx
  by_cases hin : x ∈ Metric.ball b r
  · have hxn : ‖x - b‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hin
    rw [norm_smul, Real.norm_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_left (vector_remainder_bound hr hV hH hxn) hx).trans_eq (by ring)
  · simp only [hsx hin, zero_smul, norm_zero, zero_mul, mul_zero, le_refl]

/-- The existing exact second-directional kernel derivative is the actual
iterated Frechet derivative, whose operator norm obeys the physical cubic bound. -/
theorem norm_second_kernel_le {z : Plane} (hz : z ≠ 0) :
    ‖fderiv ℝ (fderiv ℝ kernel) z‖ ≤ 2 / ‖z‖ ^ 3 := by
  have hK : ContDiffAt ℝ 2 kernel z := (Vortex.kernel_contDiffAt hz).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hD : DifferentiableAt ℝ (fderiv ℝ kernel) z :=
    (hK.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro b
  have heq : secondKernel z a b = fderiv ℝ (fderiv ℝ kernel) z a b := by
    rw [secondKernel, fderiv_clm_apply hD (differentiableAt_const b)]
    simp
  rw [← heq, secondKernel_eq hz]
  simp only [norm_div, norm_mul, norm_pow, norm_star, Complex.norm_I]
  norm_num
  apply le_of_eq
  ring

theorem second_comp_sub (V : Plane → Plane) (c x : Plane) :
    fderiv ℝ (fderiv ℝ (fun z => V (z - c))) x =
      fderiv ℝ (fderiv ℝ V) (x - c) := by
  have heq : fderiv ℝ (fun z => V (z - c)) = fun z => fderiv ℝ V (z - c) :=
    funext fun _ => fderiv_comp_sub c
  rw [heq, fderiv_comp_sub]

/-- Separation supplies the genuine kernel Hessian bound on the actual
local ball, rather than a postulated averaging remainder. -/
theorem kernel_hessian_bound {b y : Plane} {ell r : ℝ}
    (hell : 0 < ell) (hrl : r ≤ ell / 4) (hsep : ell ≤ ‖b - y‖) :
    ∀ x : Plane, ‖x - b‖ < 2 * r →
      ContDiffAt ℝ 2 (fun z => kernel (z - y)) x ∧
        ‖fderiv ℝ (fderiv ℝ (fun z => kernel (z - y))) x‖ ≤ 16 / ell ^ 3 := by
  intro x hx
  have htri : ‖b - y‖ ≤ ‖x - b‖ + ‖x - y‖ := by
    simpa only [sub_add_sub_cancel, norm_sub_rev] using norm_add_le (b - x) (x - y)
  have hdist : ell / 2 ≤ ‖x - y‖ := by linarith
  have hxy : x - y ≠ 0 := norm_pos_iff.mp ((half_pos hell).trans_le hdist)
  refine ⟨((Vortex.kernel_contDiffAt hxy).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).comp x
    (contDiffAt_id.sub contDiffAt_const), ?_⟩
  rw [second_comp_sub]
  apply (norm_second_kernel_le hxy).trans
  have hcub := pow_le_pow_left₀ (half_pos hell).le hdist 3
  have hi : 2 / ‖x - y‖ ^ 3 ≤ 2 / (ell / 2) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hcub
  exact hi.trans_eq (by field_simp; ring)

/-- A genuine vector kernel average about its actual centroid. -/
theorem kernel_centroid_error {μ : Plane → ℝ} {y : Plane} {r ell : ℝ}
    (hμT : MemLp μ ⊤ volume)
    (hμpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x)
    (hmass : (∫ x : Plane, μ x) = 1)
    (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 4)
    (hs : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (∫ z : Plane, μ z • z) r → μ x = 0)
    (hsep : ell ≤ ‖(∫ z : Plane, μ z • z) - y‖) :
    Integrable (fun x : Plane => μ x • kernel (x - y)) volume ∧
      ‖(∫ x : Plane, μ x • kernel (x - y)) - kernel ((∫ z : Plane, μ z • z) - y)‖ ≤
        (16 / ell ^ 3) * ∫ x : Plane, μ x * ‖x - (∫ z : Plane, μ z • z)‖ ^ 2 := by
  have hK := kernel_hessian_bound hell hrl hsep
  have hm := average_centroid_bound hr hμT hμpos hmass hs
    (fun x hx => (hK x hx).1) (fun x hx => (hK x hx).2)
  exact ⟨hm.1, hm.2.2⟩

/-- The actual mutual velocity average, with the original physical kernel. -/
def pairAverage (μ ν : Plane → ℝ) : Plane :=
  ∫ q : Plane × Plane, KernelMoment.interactionDensity μ ν q ∂volume.prod volume

/-- Absolute singular-product integrability precedes both versions of Fubini. -/
theorem pairAverage_fubini {μ ν : Plane → ℝ}
    (hμ1 : MemLp μ 1 volume) (hμT : MemLp μ ⊤ volume) (hν1 : MemLp ν 1 volume) :
    Integrable (KernelMoment.interactionDensity μ ν) (volume.prod volume) ∧
      Integrable (fun x : Plane => μ x • canonicalVelocity ν x) volume ∧
      Integrable (fun y : Plane => ν y • (∫ x : Plane, μ x • kernel (x - y))) volume ∧
      pairAverage μ ν = (∫ x : Plane, μ x • canonicalVelocity ν x) ∧
      pairAverage μ ν = ∫ y : Plane, ν y • (∫ x : Plane, μ x • kernel (x - y)) := by
  have hi := KernelMoment.integrable_interactionDensity hμ1 hμT hν1
  have hright (x : Plane) := KernelMoment.integral_interactionDensity_right μ ν x
  have hleft (y : Plane) : (∫ x : Plane, KernelMoment.interactionDensity μ ν (x, y)) =
      ν y • (∫ x : Plane, μ x • kernel (x - y)) := by
    rw [← integral_smul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [KernelMoment.interactionDensity, smul_smul]
      rw [mul_comm]
  exact ⟨hi, hi.integral_prod_left.congr (Eventually.of_forall hright),
    hi.integral_prod_right.congr (Eventually.of_forall hleft),
    (integral_prod _ hi).trans (integral_congr_ae (Eventually.of_forall hright)),
    (integral_prod_symm _ hi).trans (integral_congr_ae (Eventually.of_forall hleft))⟩

/-- The actual two-density average differs from the point-centroid kernel
by a cubic-separation constant times the two actual variances. -/
theorem pairAverage_centroid_error {μ ν : Plane → ℝ} {r ell : ℝ}
    (hμ1 : MemLp μ 1 volume) (hμT : MemLp μ ⊤ volume)
    (hν1 : MemLp ν 1 volume) (hνT : MemLp ν ⊤ volume)
    (hμpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x)
    (hνpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ ν x)
    (hμmass : (∫ x : Plane, μ x) = 1) (hνmass : (∫ x : Plane, ν x) = 1)
    (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 8)
    (hμs : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (∫ z : Plane, μ z • z) r → μ x = 0)
    (hνs : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (∫ z : Plane, ν z • z) r → ν x = 0)
    (hsep : ell ≤ ‖(∫ z : Plane, μ z • z) - (∫ z : Plane, ν z • z)‖) :
    ‖pairAverage μ ν - kernel ((∫ z : Plane, μ z • z) - (∫ z : Plane, ν z • z))‖ ≤
      (128 / ell ^ 3) * ((∫ x : Plane, μ x * ‖x - (∫ z : Plane, μ z • z)‖ ^ 2) +
        ∫ x : Plane, ν x * ‖x - (∫ z : Plane, ν z • z)‖ ^ 2) := by
  let b := ∫ z : Plane, μ z • z
  let c := ∫ z : Plane, ν z • z
  let Iμ := ∫ x : Plane, μ x * ‖x - b‖ ^ 2
  let Iν := ∫ x : Plane, ν x * ‖x - c‖ ^ 2
  let B := 128 / ell ^ 3
  have hprod := pairAverage_fubini hμ1 hμT hν1
  have hpoint (y : Plane) (hy : y ∈ Metric.ball c r) :
      ‖(∫ x : Plane, μ x • kernel (x - y)) - kernel (b - y)‖ ≤ B * Iμ := by
    have hyc : ‖y - c‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
    have htri : ‖b - c‖ ≤ ‖b - y‖ + ‖y - c‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (b - y) (y - c)
    have hsepY : ell / 2 ≤ ‖b - y‖ := by change ell ≤ ‖b - c‖ at hsep; linarith
    have hp := kernel_centroid_error hμT hμpos hμmass hr (half_pos hell)
      (show r ≤ (ell / 2) / 4 by linarith) hμs hsepY
    have hB : 16 / (ell / 2) ^ 3 = B := by dsimp [B]; field_simp; ring
    simpa only [hB] using hp.2
  have hsep' : ell ≤ ‖c - b‖ := by simpa only [norm_sub_rev] using hsep
  have hνmean := kernel_centroid_error hνT hνpos hνmass hr hell
    (show r ≤ ell / 4 by linarith) hνs hsep'
  have hrev (y : Plane) : kernel (b - y) = -kernel (y - b) := by
    rw [show b - y = -(y - b) by abel, kernel_neg]
  have hνK : Integrable (fun y : Plane => ν y • kernel (b - y)) volume := by
    simpa only [hrev, smul_neg, Pi.neg_def] using hνmean.1.neg
  have hneg : (∫ y : Plane, ν y • kernel (b - y)) = -(∫ y : Plane, ν y • kernel (y - b)) := by
    simp_rw [hrev, smul_neg, integral_neg]
  have hνIpos : 0 ≤ Iν := integral_nonneg_of_ae (hνpos.mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hνBound : ‖(∫ y : Plane, ν y • kernel (b - y)) - kernel (b - c)‖ ≤ B * Iν := by
    have heq : (∫ y : Plane, ν y • kernel (b - y)) - kernel (b - c) =
        -((∫ y : Plane, ν y • kernel (y - b)) - kernel (c - b)) := by
      rw [hneg, hrev c]
      abel
    rw [heq, norm_neg]
    exact hνmean.2.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 128) (by positivity)) hνIpos)
  have hdiff : Integrable (fun y : Plane => ν y •
      ((∫ x : Plane, μ x • kernel (x - y)) - kernel (b - y))) volume := by
    simpa only [smul_sub, Pi.sub_def] using hprod.2.2.1.sub hνK
  have hdiffBound : ‖∫ y : Plane, ν y •
      ((∫ x : Plane, μ x • kernel (x - y)) - kernel (b - y))‖ ≤ B * Iμ := by
    calc
      _ ≤ ∫ y : Plane, (B * Iμ) * ν y := by
        apply norm_integral_le_of_norm_le ((memLp_one_iff_integrable.mp hν1).const_mul _)
        filter_upwards [hνpos, hνs] with y hy hsy
        by_cases hin : y ∈ Metric.ball c r
        · rw [norm_smul, Real.norm_of_nonneg hy]
          exact (mul_le_mul_of_nonneg_left (hpoint y hin) hy).trans_eq (mul_comm _ _)
        · simp only [hsy hin, zero_smul, norm_zero, mul_zero, le_refl]
      _ = B * Iμ := by rw [integral_const_mul, hνmass, mul_one]
  have heq : pairAverage μ ν - kernel (b - c) =
      (∫ y : Plane, ν y • ((∫ x : Plane, μ x • kernel (x - y)) - kernel (b - y))) +
        ((∫ y : Plane, ν y • kernel (b - y)) - kernel (b - c)) := by
    rw [hprod.2.2.2.2]
    simp_rw [smul_sub]
    rw [integral_sub hprod.2.2.1 hνK]
    abel
  change ‖pairAverage μ ν - kernel (b - c)‖ ≤ B * (Iμ + Iν)
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add hdiffBound hνBound).trans_eq (by ring))

/-- The actual external-to-component part of the cluster's canonical field. -/
def internalField {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) (i : ι) (x : Plane) : Plane :=
  ∑ j ∈ Finset.univ.erase i, ε j • canonicalVelocity (μ j) x

def pointField {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) (i : ι) : Plane :=
  ∑ j ∈ Finset.univ.erase i, ε j •
    kernel ((∫ x : Plane, μ i x • x) - (∫ x : Plane, μ j x • x))

/-- The true finite centroid averaging error, not a supplied centroid
velocity law. The individual external-field contribution is supplied
separately by `average_centroid_bound`. -/
theorem internal_centroid_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) (i : ι) (hε : ∀ j, |ε j| = 1)
    (hμ1 : ∀ j, MemLp (μ j) 1 volume) (hμT : ∀ j, MemLp (μ j) ⊤ volume)
    (hμpos : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ j x)
    (hmass : ∀ j, (∫ x : Plane, μ j x) = 1)
    {r ell : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 8)
    (hs : ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (∫ z : Plane, μ j z • z) r → μ j x = 0)
    (hsep : ∀ j, j ≠ i → ell ≤ ‖(∫ x : Plane, μ i x • x) - (∫ x : Plane, μ j x • x)‖) :
    Integrable (fun x : Plane => μ i x • internalField ε μ i x) volume ∧
      (∫ x : Plane, μ i x • internalField ε μ i x) - pointField ε μ i =
        (∑ j ∈ Finset.univ.erase i, ε j • (pairAverage (μ i) (μ j) -
          kernel ((∫ x : Plane, μ i x • x) - (∫ x : Plane, μ j x • x)))) ∧
      ‖(∫ x : Plane, μ i x • internalField ε μ i x) - pointField ε μ i‖ ≤
        ∑ j ∈ Finset.univ.erase i, (128 / ell ^ 3) *
          ((∫ x : Plane, μ i x * ‖x - (∫ z : Plane, μ i z • z)‖ ^ 2) +
            ∫ x : Plane, μ j x * ‖x - (∫ z : Plane, μ j z • z)‖ ^ 2) ∧
      ‖(∫ x : Plane, μ i x • internalField ε μ i x) - pointField ε μ i‖ ≤
        (256 * (Fintype.card ι : ℝ) / ell ^ 3) *
          ∑ j, ∫ x : Plane, μ j x * ‖x - (∫ z : Plane, μ j z • z)‖ ^ 2 := by
  let I : ι → ℝ := fun j => ∫ x : Plane, μ j x * ‖x - (∫ z : Plane, μ j z • z)‖ ^ 2
  have hI (j : ι) : 0 ≤ I j :=
    integral_nonneg_of_ae ((hμpos j).mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hpair (j : ι) := pairAverage_fubini (hμ1 i) (hμT i) (hμ1 j)
  have hji (j : ι) : Integrable (fun x : Plane => ε j • (μ i x • canonicalVelocity (μ j) x)) volume :=
    (hpair j).2.1.smul (ε j)
  have hfun : (fun x : Plane => μ i x • internalField ε μ i x) =
      fun x => ∑ j ∈ Finset.univ.erase i, ε j • (μ i x • canonicalVelocity (μ j) x) := by
    funext x
    unfold internalField
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have hint : Integrable (fun x : Plane => μ i x • internalField ε μ i x) volume := by
    rw [hfun]
    exact integrable_finsetSum _ fun j _ => hji j
  have hmean : (∫ x : Plane, μ i x • internalField ε μ i x) =
      ∑ j ∈ Finset.univ.erase i, ε j • pairAverage (μ i) (μ j) := by
    rw [hfun, integral_finsetSum _ (fun j _ => hji j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_smul, (hpair j).2.2.2.1]
  have heq : (∫ x : Plane, μ i x • internalField ε μ i x) - pointField ε μ i =
      ∑ j ∈ Finset.univ.erase i, ε j • (pairAverage (μ i) (μ j) -
        kernel ((∫ x : Plane, μ i x • x) - (∫ x : Plane, μ j x • x))) := by
    rw [hmean]
    simp only [pointField, smul_sub, Finset.sum_sub_distrib]
  have hbound : ‖(∫ x : Plane, μ i x • internalField ε μ i x) - pointField ε μ i‖ ≤
      ∑ j ∈ Finset.univ.erase i, (128 / ell ^ 3) * (I i + I j) := by
    rw [heq]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_smul, Real.norm_eq_abs, hε j, one_mul]
    exact pairAverage_centroid_error (hμ1 i) (hμT i) (hμ1 j) (hμT j)
      (hμpos i) (hμpos j) (hmass i) (hmass j) hr hell hrl (hs i) (hs j)
      (hsep j (Finset.mem_erase.mp hj).1)
  refine ⟨hint, heq, hbound, hbound.trans ?_⟩
  calc
    _ ≤ ∑ _j ∈ Finset.univ.erase i, (128 / ell ^ 3) * (2 * ∑ j, I j) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hi : I i ≤ ∑ j, I j := Finset.single_le_sum (fun j _ => hI j) (Finset.mem_univ i)
      have hj : I j ≤ ∑ j, I j := Finset.single_le_sum (fun j _ => hI j) (Finset.mem_univ j)
      linarith
    _ ≤ (Fintype.card ι : ℝ) * ((128 / ell ^ 3) * (2 * ∑ j, I j)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hsum : 0 ≤ ∑ j, I j := Finset.sum_nonneg (fun j _ => hI j)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card (Finset.erase_subset (s := Finset.univ) (a := i))
    _ = _ := by ring

/-- The literal exterior error in source (7.1), with actual weighted
integrability before removing the unit-mass constant term. -/
theorem exterior_centroid_error {μ : Plane → ℝ} {V : Plane → Plane} {r H : ℝ}
    (hr : 0 < r) (hTop : MemLp μ ⊤ volume)
    (hnonneg : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x)
    (hmass : (∫ x : Plane, μ x) = 1)
    (hs : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (∫ z : Plane, μ z • z) r → μ x = 0)
    (hV : ∀ x : Plane, ‖x - (∫ z : Plane, μ z • z)‖ < 2 * r → ContDiffAt ℝ 2 V x)
    (hH : ∀ x : Plane, ‖x - (∫ z : Plane, μ z • z)‖ < 2 * r →
      ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ H) :
    Integrable (fun x : Plane => μ x • (V x - V (∫ z : Plane, μ z • z))) volume ∧
      ‖∫ x : Plane, μ x • (V x - V (∫ z : Plane, μ z • z))‖ ≤
        H * ∫ x : Plane, μ x * ‖x - (∫ z : Plane, μ z • z)‖ ^ 2 := by
  have hm := average_centroid_bound hr hTop hnonneg hmass hs hV hH
  have hs' : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ z : Plane, μ z • z) r → μ x = 0 := by
    filter_upwards [hs] with x hx
    exact fun hn => hx (fun h => hn (Metric.ball_subset_closedBall h))
  have hμ : Integrable μ volume := by
    simpa only [smul_eq_mul, mul_one] using CenteredDensityEstimate.integrable_weighted
      hTop hs' (f := fun _ => (1 : ℝ)) continuousOn_const
  have hc := hμ.smul_const (V (∫ z : Plane, μ z • z))
  have heq : (fun x : Plane => μ x • (V x - V (∫ z : Plane, μ z • z))) =
      fun x => μ x • V x - μ x • V (∫ z : Plane, μ z • z) := by
    funext x
    exact smul_sub _ _ _
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact hm.1.sub hc
  · rw [heq, integral_sub hm.1 hc, integral_smul_const, hmass, one_smul]
    exact hm.2.2

end EulerLean.Patch.CentroidAveragingError

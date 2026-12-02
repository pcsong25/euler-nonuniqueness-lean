import EulerLean.Patch.CenteredDensityEstimate
import EulerLean.Patch.LogInteraction

/-!
# Actual logarithmic centroid Taylor errors

Source: the quadratic interaction errors following (7.2), page 76.
Separation gives the genuine logarithmic Hessian bound on the same ball;
the actual centroid cancels its first-order term before averaging.
-/

noncomputable section

namespace EulerLean.Patch.LogarithmicTaylor

open Set Filter MeasureTheory AdaptedRadius AdaptedDerivativeBounds UniformAdaptedBounds
open LogPotentialGradient
open scoped ENNReal

theorem log_hessian_bound {b y : Plane} {ell r : ℝ}
    (hell : 0 < ell) (hrl : r ≤ ell / 4) (hsep : ell ≤ ‖b - y‖) :
    ∀ x : Plane, ‖x - b‖ < 2 * r →
      ContDiffAt ℝ 2 (fun z => G0 (z - y)) x ∧
        ‖secondDerivative (fun z => G0 (z - y)) x‖ ≤ 4 / ell ^ 2 := by
  intro x hx
  have htri : ‖b - y‖ ≤ ‖x - b‖ + ‖x - y‖ := by
    have ht := norm_add_le (b - x) (x - y)
    simpa only [sub_add_sub_cancel, norm_sub_rev] using ht
  have hdist : ell / 2 ≤ ‖x - y‖ := by linarith
  have hxy : x - y ≠ 0 := norm_pos_iff.mp ((half_pos hell).trans_le hdist)
  refine ⟨((contDiffAt_G0 hxy).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).comp x (f := fun z : Plane => z - y)
      (contDiffAt_id.sub contDiffAt_const), ?_⟩
  rw [secondDerivative_comp_sub, norm_second_G0 hxy]
  have hinv : ‖x - y‖⁻¹ ≤ (ell / 2)⁻¹ := inv_anti₀ (half_pos hell) hdist
  have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv 2
  exact hsq.trans_eq (by field_simp; norm_num)

theorem potential_centroid_error {μ : Plane → ℝ} {y : Plane} {r ell : ℝ}
    (hμT : MemLp μ ⊤ volume)
    (hμpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x)
    (hmass : (∫ x : Plane, μ x) = 1)
    (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 4)
    (hs : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (∫ z : Plane, μ z • z) r → μ x = 0)
    (hsep : ell ≤ ‖(∫ z : Plane, μ z • z) - y‖) :
    |potential μ y - G0 (y - (∫ z : Plane, μ z • z))| ≤
      (4 / ell ^ 2) * ∫ x : Plane, μ x * ‖x - (∫ z : Plane, μ z • z)‖ ^ 2 := by
  have hlog := log_hessian_bound hell hrl hsep
  have hmean := CenteredDensityEstimate.average_centroid_bound hr hμT hμpos hmass hs
    (fun x hx => (hlog x hx).1) (fun x hx => (hlog x hx).2)
  have heq : (∫ x : Plane, μ x * G0 (x - y)) = potential μ y := by
    unfold potential G0 LogEnergyIntegrability.logKernel
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp only; rw [norm_sub_rev, mul_comm]
  rw [heq] at hmean
  simpa only [G0, norm_sub_rev] using hmean.2.2

theorem ae_support_origin {μ : Plane → ℝ} {b : Plane} {r : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball b r → μ x = 0) :
    ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) (‖b‖ + r) → μ x = 0 := by
  filter_upwards [hs] with x hx
  intro hout
  apply hx
  intro hin
  have hnorm : ‖x - b‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hin
  have htri : ‖x‖ ≤ ‖x - b‖ + ‖b‖ := by simpa only [sub_add_cancel] using norm_add_le (x - b) b
  apply hout
  simpa only [Metric.mem_closedBall, dist_zero_right] using (show ‖x‖ ≤ ‖b‖ + r by linarith)

theorem interaction_centroid_error {μ ν : Plane → ℝ} {r ell : ℝ}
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
    |LogInteraction.interaction μ ν - G0 ((∫ z : Plane, μ z • z) - (∫ z : Plane, ν z • z))| ≤
      (16 / ell ^ 2) * ((∫ x : Plane, μ x * ‖x - (∫ z : Plane, μ z • z)‖ ^ 2) +
        ∫ x : Plane, ν x * ‖x - (∫ z : Plane, ν z • z)‖ ^ 2) := by
  let b := ∫ z : Plane, μ z • z
  let c := ∫ z : Plane, ν z • z
  let Iμ := ∫ x : Plane, μ x * ‖x - b‖ ^ 2
  let Iν := ∫ x : Plane, ν x * ‖x - c‖ ^ 2
  let B := 16 / ell ^ 2
  have hμorig := ae_support_origin hμs
  have hνorig := ae_support_origin hνs
  have hpair := LogInteraction.interaction_eq_potential hν1 hνT hμ1 hμT hνorig hμorig
  have hsym := LogInteraction.interaction_symm hμ1 hμT hν1 hνT hμorig hνorig
  have hsep' : ell ≤ ‖c - b‖ := by simpa only [norm_sub_rev] using hsep
  have hlog := log_hessian_bound hell (show r ≤ ell / 4 by linarith) hsep'
  have hνmean := CenteredDensityEstimate.average_centroid_bound hr hνT hνpos hνmass hνs
    (fun x hx => (hlog x hx).1) (fun x hx => (hlog x hx).2)
  have hpoint (y : Plane) (hy : y ∈ Metric.ball c r) :
      |potential μ y - G0 (y - b)| ≤ B * Iμ := by
    have hyc : ‖y - c‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
    have htri : ‖b - c‖ ≤ ‖b - y‖ + ‖y - c‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (b - y) (y - c)
    have hsepY : ell / 2 ≤ ‖b - y‖ := by change ell ≤ ‖b - c‖ at hsep; linarith
    have hp := potential_centroid_error hμT hμpos hμmass hr (half_pos hell)
      (show r ≤ (ell / 2) / 4 by linarith) hμs hsepY
    have hB : 4 / (ell / 2) ^ 2 = B := by dsimp [B]; field_simp; ring
    simpa only [hB] using hp
  have hdiffBound : |∫ x : Plane, ν x * (potential μ x - G0 (x - b))| ≤ B * Iμ := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ x : Plane, (B * Iμ) * ν x := by
        apply norm_integral_le_of_norm_le ((memLp_one_iff_integrable.mp hν1).const_mul _)
        filter_upwards [hνpos, hνs] with x hx hsx
        by_cases hin : x ∈ Metric.ball c r
        · rw [norm_mul, Real.norm_of_nonneg hx, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left (hpoint x hin) hx).trans_eq (mul_comm _ _)
        · simp only [hsx hin, zero_mul, norm_zero, mul_zero, le_refl]
      _ = B * Iμ := by rw [integral_const_mul, hνmass, mul_one]
  have hνIpos : 0 ≤ Iν := integral_nonneg_of_ae (hνpos.mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hνBound : |(∫ x : Plane, ν x * G0 (x - b)) - G0 (b - c)| ≤ B * Iν := by
    have hcoef : 4 / ell ^ 2 ≤ B :=
      div_le_div_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 16) (sq_nonneg ell)
    have hsmall : |(∫ x : Plane, ν x * G0 (x - b)) - G0 (b - c)| ≤ (4 / ell ^ 2) * Iν := by
      simpa only [G0, norm_sub_rev] using hνmean.2.2
    exact hsmall.trans (mul_le_mul_of_nonneg_right hcoef hνIpos)
  have heq : LogInteraction.interaction μ ν - G0 (b - c) =
      (∫ x : Plane, ν x * (potential μ x - G0 (x - b))) +
        ((∫ x : Plane, ν x * G0 (x - b)) - G0 (b - c)) := by
    have hi1 := hpair.1
    have hi2 := hνmean.1
    have heqf : (fun x => ν x * (potential μ x - G0 (x - b))) =
        fun x => ν x * potential μ x - ν x * G0 (x - b) := by funext x; ring
    rw [hsym, hpair.2, heqf, integral_sub hi1 hi2]
    ring
  change |LogInteraction.interaction μ ν - G0 (b - c)| ≤ B * (Iμ + Iν)
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add hdiffBound hνBound).trans_eq (by ring))

end EulerLean.Patch.LogarithmicTaylor

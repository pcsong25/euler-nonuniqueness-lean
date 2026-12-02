import EulerLean.Foundation.PlaneMaximalStrong
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Actual C1 planar centered-average and maximal-gradient estimates

Source PDF p.66 uses the Sobolev pointwise estimate before the logarithmic
inverse-flow comparison. This module proves its genuine C1 precursor for
arbitrary real normed codomains. Actual segment derivatives and FTC give the
line estimate. The continuous derivative is jointly integrable on the actual
compact segment/ball product BEFORE Fubini. Positive real planar dilation
has the genuine factor t^-2; the smaller ball's t^2 volume cancels it.
The zero-time endpoint is discarded only as a proved Lebesgue-null singleton.

Actual all-smaller-ball derivative averages therefore give
`integral_B(x,R) norm(u(y)-u(x)) <= R*B*volume(B(x,R))` and the literal
centered-average estimate `norm(u(x)-average_B(x,R)u) <= R*B`.
The Bochner-average theorem explicitly requires a complete codomain and
proves actual integrability before using the average. Comparing the two
balls B(x,d) and B(y,2d) gives `8*d*(Bx+By)`.

For actual C1 u and genuine gradient Lq, q>1 (no gradient L1 input), the
proved strong maximal estimate supplies the ball bounds on ONE common
conull set. A genuine measurable null superset then works before BOTH
arbitrary points x,y in the pointwise inequality. No gradient jet, pointwise
Sobolev inequality or chosen exceptional set is supplied as an assumption.
The extension to rough weak gradients, joint-time exceptional-set transfer,
logarithmic flow estimate and Sobolev flow existence remain separate.

Primary mathlib segment FTC, compact Bochner integrability, Fubini, additive
Haar translation/dilation and actual complex-plane ball volume are used.
A read-only search also inspected the private multidimensional Morrey
potential proof; its broad Sobolev/polar graph is not imported or copied.
-/

open MeasureTheory Set Metric Filter
open scoped Topology
noncomputable section
namespace EulerLean.PlaneSobolevC1

open scoped Pointwise

theorem integral_ball_translate (g : Plane → ℝ) (x : Plane) (R : ℝ) :
    (∫ y in ball x R, g y) = ∫ w in ball (0 : Plane) R, g (x + w) := by
  have h := (measurePreserving_add_left volume x).setIntegral_preimage_emb
    (measurableEmbedding_addLeft x) g (ball x R)
  rw [preimage_add_ball, sub_self] at h
  exact h.symm

theorem integral_ball_affine (g : Plane → ℝ) (x : Plane) (R : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ y in ball x R, g (x + t • (y - x))) =
      (t ^ 2)⁻¹ * ∫ z in ball x (t * R), g z := by
  rw [integral_ball_translate]
  simp only [add_sub_cancel_left]
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun w ↦ g (x + w))
    (ball (0 : Plane) R) ht, _root_.smul_ball ht.ne', smul_zero,
    Real.norm_eq_abs, abs_of_pos ht, Complex.finrank_real_complex, smul_eq_mul,
    ← integral_ball_translate]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_sub_le_segment_integral {u : Plane → E} (hu : ContDiff ℝ 1 u)
    (x y : Plane) :
    ‖u y - u x‖ ≤ ‖y - x‖ *
      ∫ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • (y - x))‖ := by
  let c : ℝ → E := fun t ↦ u (x + t • (y - x))
  have hc : ContDiff ℝ 1 c := hu.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hd (t : ℝ) : deriv c t = fderiv ℝ u (x + t • (y - x)) (y - x) := by
    have hl : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    exact ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hl).deriv
  have hcont : Continuous (fun t : ℝ ↦ ‖y - x‖ *
      ‖fderiv ℝ u (x + t • (y - x))‖) :=
    (((hu.continuous_fderiv one_ne_zero).comp (by fun_prop)).norm).const_mul _
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le
    (B := fun t : ℝ ↦ ‖y - x‖ * ‖fderiv ℝ u (x + t • (y - x))‖)
    (by norm_num : (0 : ℝ) ≤ 1) hc.continuous.continuousOn
    (hc.differentiable one_ne_zero).differentiableOn
    (Filter.Eventually.of_forall fun t _ ↦ by
      rw [hd]
      simpa only [mul_comm] using (fderiv ℝ u (x + t • (y - x))).le_opNorm (y - x))
    (hcont.intervalIntegrable 0 1)
  simpa only [c, one_smul, zero_smul, add_zero, add_sub_cancel, integral_const_mul,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc] using h

/-- Genuine joint integrability, before any change in the order of segment/ball integration. -/
theorem integrable_segment_derivative {u : Plane → E} (hu : ContDiff ℝ 1 u)
    (x : Plane) (R : ℝ) :
    Integrable (fun q : ℝ × Plane ↦ ‖fderiv ℝ u (x + q.1 • (q.2 - x))‖)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (ball x R))) := by
  have hc : Continuous (fun q : ℝ × Plane ↦ ‖fderiv ℝ u (x + q.1 • (q.2 - x))‖) :=
    ((hu.continuous_fderiv one_ne_zero).comp (by fun_prop)).norm
  have hi : IntegrableOn (fun q : ℝ × Plane ↦ ‖fderiv ℝ u (x + q.1 • (q.2 - x))‖)
      ((Icc (0 : ℝ) 1) ×ˢ closedBall x R) (volume.prod volume) :=
    hc.continuousOn.integrableOn_compact
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod (isCompact_closedBall x R))
  have hj := hi.mono_set (Set.prod_mono Subset.rfl ball_subset_closedBall)
  simpa only [IntegrableOn, Measure.prod_restrict] using hj

/-- Actual centered-ball oscillation from actual all-smaller-ball gradient averages. -/
theorem integral_norm_sub_center_le {u : Plane → E} (hu : ContDiff ℝ 1 u)
    (x : Plane) {R B : ℝ} (hR : 0 < R)
    (havg : ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ y in ball x r, ‖fderiv ℝ u y‖) ≤ B * (volume (ball x r)).toReal) :
    (∫ y in ball x R, ‖u y - u x‖) ≤ R * B * (volume (ball x R)).toReal := by
  have hj := integrable_segment_derivative hu x R
  have hgcont : Continuous (fun y : Plane ↦ ‖u y - u x‖) :=
    (hu.continuous.sub continuous_const).norm
  have hgi : IntegrableOn (fun y ↦ ‖u y - u x‖) (ball x R) volume :=
    (hgcont.continuousOn.integrableOn_compact (isCompact_closedBall x R)).mono_set ball_subset_closedBall
  have hpoint (y : Plane) (hy : y ∈ ball x R) :
      ‖u y - u x‖ ≤ R * ∫ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • (y - x))‖ := by
    have hn : 0 ≤ ∫ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • (y - x))‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    exact (norm_sub_le_segment_integral hu x y).trans
      (mul_le_mul_of_nonneg_right (mem_ball_iff_norm.mp hy).le hn)
  have hinner (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      (∫ y in ball x R, ‖fderiv ℝ u (x + t • (y - x))‖) ≤
        B * (volume (ball x R)).toReal := by
    rw [integral_ball_affine (fun z ↦ ‖fderiv ℝ u z‖) x R ht.1]
    have h := mul_le_mul_of_nonneg_left
      (havg (t * R) (mul_pos ht.1 hR) (by nlinarith only [ht.2, hR.le]))
      (inv_nonneg.mpr (sq_nonneg t))
    apply h.trans_eq
    simp only [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal (mul_pos ht.1 hR).le,
      ENNReal.coe_toReal]
    field_simp [ht.1.ne']
  calc
    _ ≤ ∫ y in ball x R, R *
        ∫ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • (y - x))‖ := by
      apply integral_mono_ae hgi (hj.integral_prod_right.const_mul R)
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact hpoint y hy
    _ = R * ∫ t in Icc (0 : ℝ) 1,
        ∫ y in ball x R, ‖fderiv ℝ u (x + t • (y - x))‖ := by
      rw [integral_const_mul, ← integral_integral_swap hj]
    _ ≤ R * (B * (volume (ball x R)).toReal) := by
      gcongr
      calc
        _ ≤ ∫ _t in Icc (0 : ℝ) 1, B * (volume (ball x R)).toReal := by
          apply integral_mono_ae hj.integral_prod_left (integrable_const _)
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with t ht hne
          exact hinner t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne), ht.2⟩
        _ = _ := by simp
    _ = _ := by ring

/-- The centered-average estimate with the genuine Bochner average of the original C1 map. -/
theorem norm_sub_ball_average_le [CompleteSpace E] {u : Plane → E} (hu : ContDiff ℝ 1 u)
    (x : Plane) {R B : ℝ} (hR : 0 < R)
    (havg : ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ y in ball x r, ‖fderiv ℝ u y‖) ≤ B * (volume (ball x r)).toReal) :
    ‖u x - (volume (ball x R)).toReal⁻¹ • (∫ y in ball x R, u y)‖ ≤ R * B := by
  have hv : 0 < (volume (ball x R)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x hR).ne' measure_ball_ne_top
  have hi : IntegrableOn u (ball x R) volume :=
    (hu.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x R)).mono_set
      ball_subset_closedBall
  have hconst : IntegrableOn (fun _ : Plane ↦ u x) (ball x R) volume := integrableOn_const
  have he : u x - (volume (ball x R)).toReal⁻¹ • (∫ y in ball x R, u y) =
      (volume (ball x R)).toReal⁻¹ • (∫ y in ball x R, (u x - u y)) := by
    rw [integral_sub hconst hi, integral_const, measureReal_restrict_apply_univ,
      smul_sub, smul_smul]
    simp only [measureReal_def, inv_mul_cancel₀ hv.ne', one_smul]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv)]
  calc
    _ ≤ (volume (ball x R)).toReal⁻¹ * ∫ y in ball x R, ‖u x - u y‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hv.le)
    _ = (volume (ball x R)).toReal⁻¹ * ∫ y in ball x R, ‖u y - u x‖ := by
      simp_rw [norm_sub_rev (u x)]
    _ ≤ (volume (ball x R)).toReal⁻¹ * (R * B * (volume (ball x R)).toReal) :=
      mul_le_mul_of_nonneg_left (integral_norm_sub_center_le hu x hR havg) (inv_nonneg.mpr hv.le)
    _ = _ := by field_simp [hv.ne']

/-- Actual C1 pointwise comparison from genuine local ball-average derivative bounds. -/
theorem norm_sub_le_eight_mul_ball_gradient_bounds {u : Plane → E} (hu : ContDiff ℝ 1 u)
    (x y : Plane) {Bx By : ℝ}
    (havgx : ∀ r : ℝ, 0 < r → r ≤ ‖x - y‖ →
      (∫ z in ball x r, ‖fderiv ℝ u z‖) ≤ Bx * (volume (ball x r)).toReal)
    (havgy : ∀ r : ℝ, 0 < r → r ≤ 2 * ‖x - y‖ →
      (∫ z in ball y r, ‖fderiv ℝ u z‖) ≤ By * (volume (ball y r)).toReal) :
    ‖u x - u y‖ ≤ 8 * ‖x - y‖ * (Bx + By) := by
  by_cases hxy : x = y
  · simp only [hxy, sub_self, norm_zero, mul_zero, zero_mul, le_refl]
  have hD : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hv : 0 < (volume (ball x ‖x - y‖)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x hD).ne' measure_ball_ne_top
  have hx := integral_norm_sub_center_le hu x hD havgx
  have hy := integral_norm_sub_center_le hu y (mul_pos (by norm_num : (0:ℝ)<2) hD) havgy
  have hxi : IntegrableOn (fun z ↦ ‖u z - u x‖) (ball x ‖x - y‖) volume :=
    (((hu.continuous.sub continuous_const).norm.continuousOn).integrableOn_compact
      (isCompact_closedBall x ‖x - y‖)).mono_set ball_subset_closedBall
  have hyi : IntegrableOn (fun z ↦ ‖u z - u y‖) (ball y (2 * ‖x - y‖)) volume :=
    (((hu.continuous.sub continuous_const).norm.continuousOn).integrableOn_compact
      (isCompact_closedBall y (2 * ‖x - y‖))).mono_set ball_subset_closedBall
  have hsub : ball x ‖x - y‖ ⊆ ball y (2 * ‖x - y‖) :=
    ball_subset_ball' (by rw [dist_eq_norm]; linarith)
  have hyi' := hyi.mono_set hsub
  have htriangle : ‖u x - u y‖ * (volume (ball x ‖x - y‖)).toReal ≤
      (∫ z in ball x ‖x - y‖, ‖u z - u x‖) +
        ∫ z in ball x ‖x - y‖, ‖u z - u y‖ := by
    rw [← integral_add hxi hyi']
    have hc : IntegrableOn (fun _ : Plane ↦ ‖u x - u y‖) (ball x ‖x - y‖) volume :=
      integrableOn_const
    have h := integral_mono_ae hc (hxi.add hyi')
      (Filter.Eventually.of_forall fun z ↦ by
        change ‖u x - u y‖ ≤ ‖u z - u x‖ + ‖u z - u y‖
        calc
          ‖u x - u y‖ = ‖(u x - u z) + (u z - u y)‖ := by congr 1; abel
          _ ≤ ‖u x - u z‖ + ‖u z - u y‖ := norm_add_le _ _
          _ = _ := by rw [norm_sub_rev (u x) (u z)])
    simpa only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm, Pi.add_apply, measureReal_def, Measure.restrict_apply_univ] using h
  have hmono : (∫ z in ball x ‖x - y‖, ‖u z - u y‖) ≤
      ∫ z in ball y (2 * ‖x - y‖), ‖u z - u y‖ := by
    apply setIntegral_mono_set hyi
    · exact Filter.Eventually.of_forall fun z ↦ norm_nonneg _
    · exact hsub.eventuallyLE
  have hvol : (volume (ball y (2 * ‖x - y‖))).toReal =
      4 * (volume (ball x ‖x - y‖)).toReal := by
    simp only [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hD.le, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ‖x - y‖)]
    ring
  have hbound := htriangle.trans (add_le_add hx (hmono.trans hy))
  rw [hvol] at hbound
  have h' : ‖u x - u y‖ ≤ ‖x - y‖ * Bx + 8 * ‖x - y‖ * By := by
    apply (mul_le_mul_iff_left₀ hv).mp
    nlinarith only [hbound]
  have hBx : 0 ≤ Bx := by
    have h := (integral_nonneg (fun z : Plane ↦ norm_nonneg (fderiv ℝ u z))).trans
      (havgx ‖x - y‖ hD le_rfl)
    nlinarith only [h, hv]
  have hxnonneg := mul_nonneg hD.le hBx
  nlinarith only [h', hxnonneg]

/-- For actual C1 maps with genuine global Lq gradient (q>1), ONE measurable null set
works for BOTH points and the actual all-radii Hardy--Littlewood maximal gradient. -/
theorem exists_null_pointwise_maximal_gradient {u : Plane → E} (hu : ContDiff ℝ 1 u)
    {q : ℝ} (hq : 1 < q) (hDu : MemLp (fderiv ℝ u) (ENNReal.ofReal q) volume) :
    ∃ s : Set Plane, MeasurableSet s ∧ volume s = 0 ∧
      ∀ x ∉ s, ∀ y ∉ s,
        ‖u x - u y‖ ≤ 8 * ‖x - y‖ *
          (PlaneMaximal.realCentered (fun z ↦ ‖fderiv ℝ u z‖ₑ) x +
            PlaneMaximal.realCentered (fun z ↦ ‖fderiv ℝ u z‖ₑ) y) := by
  have hav := PlaneMaximal.ae_ball_average_norm_le hq hDu
  obtain ⟨s, hsub, hsm, hs⟩ := exists_measurable_superset_of_null (ae_iff.mp hav)
  refine ⟨s, hsm, hs, ?_⟩
  intro x hx y hy
  have hgoodx : ∀ R : ℝ, 0 < R →
      (∫ z in ball x R, ‖fderiv ℝ u z‖) / (volume (ball x R)).toReal ≤
        PlaneMaximal.realCentered (fun z ↦ ‖fderiv ℝ u z‖ₑ) x := by
    by_contra hn
    exact hx (hsub hn)
  have hgoody : ∀ R : ℝ, 0 < R →
      (∫ z in ball y R, ‖fderiv ℝ u z‖) / (volume (ball y R)).toReal ≤
        PlaneMaximal.realCentered (fun z ↦ ‖fderiv ℝ u z‖ₑ) y := by
    by_contra hn
    exact hy (hsub hn)
  apply norm_sub_le_eight_mul_ball_gradient_bounds hu x y
  · intro r hr _
    have hv : 0 < (volume (ball x r)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_ne_top
    exact (div_le_iff₀ hv).mp (hgoodx r hr)
  · intro r hr _
    have hv : 0 < (volume (ball y r)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume y hr).ne' measure_ball_ne_top
    exact (div_le_iff₀ hv).mp (hgoody r hr)

end EulerLean.PlaneSobolevC1

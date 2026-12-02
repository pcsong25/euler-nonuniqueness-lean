import EulerLean.Euler.CanonicalLogLipschitz
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Genuine smooth-log kernel approximation

The actual kernel is the perpendicular gradient of
`log (norm(z)^2 + epsilon^2) / 2`. Its convolution is an absolutely
convergent integral. A fixed near/far split gives a whole-plane uniform
error estimate and actual uniform convergence, without a domination
argument whose singular pole moves with the observation point.

The scalar-potential derivative and the identification with this kernel
are separate; neither potential regularity nor uniform approximation is
assumed here. The normalization is K(z)=perp(z)/norm(z)^2.
-/

noncomputable section

namespace EulerLean.Euler.LogKernelRegularization

open Set Filter MeasureTheory
open scoped ENNReal Topology

def regularizedKernel (ε : ℝ) (z : Plane) : Plane := (‖z‖ ^ 2 + ε ^ 2)⁻¹ • perp z

@[simp] theorem regularizedKernel_zero (ε : ℝ) : regularizedKernel ε 0 = 0 := by
  simp [regularizedKernel]

theorem denominator_pos {ε : ℝ} (hε : 0 < ε) (z : Plane) : 0 < ‖z‖ ^ 2 + ε ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)

theorem continuous_regularizedKernel {ε : ℝ} (hε : 0 < ε) : Continuous (regularizedKernel ε) :=
  ((continuous_norm.pow 2).add continuous_const).inv₀ (fun z => (denominator_pos hε z).ne') |>.smul
    (continuous_const.mul continuous_id)

theorem norm_regularizedKernel {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    ‖regularizedKernel ε z‖ = ‖z‖ / (‖z‖ ^ 2 + ε ^ 2) := by
  rw [regularizedKernel, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (denominator_pos hε z))]
  simp only [perp, norm_mul, Complex.norm_I, one_mul, div_eq_mul_inv]
  ring

theorem norm_regularizedKernel_le_inv {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    ‖regularizedKernel ε z‖ ≤ ε⁻¹ := by
  rw [norm_regularizedKernel hε, ← one_div]
  apply (div_le_div_iff₀ (denominator_pos hε z) hε).mpr
  nlinarith [sq_nonneg (‖z‖ - ε), sq_nonneg ‖z‖, sq_nonneg ε]

theorem norm_regularizedKernel_le_kernel {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    ‖regularizedKernel ε z‖ ≤ ‖EulerLean.kernel z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [norm_regularizedKernel hε, norm_kernel, ← one_div]
  apply (div_le_div_iff₀ (denominator_pos hε z) hr).mpr
  nlinarith [sq_nonneg ε]

/-- An everywhere bound, including the actual value at the pole. -/
theorem norm_difference_le_two_kernel {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    ‖regularizedKernel ε z - EulerLean.kernel z‖ ≤ 2 * ‖EulerLean.kernel z‖ := by
  exact (norm_sub_le _ _).trans (by linarith [norm_regularizedKernel_le_kernel hε z])

theorem norm_difference_le_inv {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    ‖regularizedKernel ε z - EulerLean.kernel z‖ ≤ 2 / ‖z‖ := by
  simpa only [norm_kernel, div_eq_mul_inv] using norm_difference_le_two_kernel hε z

/-- The actual off-pole error, with the precise epsilon-square numerator. -/
theorem norm_difference {ε : ℝ} (hε : 0 < ε) {z : Plane} (hz : z ≠ 0) :
    ‖regularizedKernel ε z - EulerLean.kernel z‖ =
      ε ^ 2 / (‖z‖ * (‖z‖ ^ 2 + ε ^ 2)) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hd := denominator_pos hε z
  have heq : regularizedKernel ε z - EulerLean.kernel z =
      -(ε ^ 2 / ((‖z‖ ^ 2 + ε ^ 2) * ‖z‖ ^ 2)) • perp z := by
    rw [regularizedKernel, EulerLean.kernel, normSq_eq_norm_sq, ← sub_smul]
    congr 1
    field_simp
    ring
  rw [heq, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg hd.le (sq_nonneg _)))]
  simp only [perp, norm_mul, Complex.norm_I, one_mul]
  field_simp

theorem norm_difference_le_cube {ε : ℝ} (hε : 0 < ε) {z : Plane} (hz : z ≠ 0) :
    ‖regularizedKernel ε z - EulerLean.kernel z‖ ≤ ε ^ 2 / ‖z‖ ^ 3 := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [norm_difference hε hz]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hr 3)
  nlinarith [mul_nonneg hr.le (sq_nonneg ε)]

def velocity (ε : ℝ) (ω : Plane → ℝ) (x : Plane) : Plane :=
  ∫ y : Plane, ω y • regularizedKernel ε (x - y)

/-- Boundedness of the regularized kernel gives genuine absolute
integrability from L1 alone, at every observation point. -/
theorem integrable_regularized {ε : ℝ} (hε : 0 < ε) {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (x : Plane) :
    Integrable (fun y : Plane => ω y • regularizedKernel ε (x - y)) volume :=
  (memLp_one_iff_integrable.mp h1).smul_bdd ε⁻¹
    ((continuous_regularizedKernel hε).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun y => norm_regularizedKernel_le_inv hε (x - y))

/-- Both actual singular and regularized convolutions are integrable
before their difference is moved inside the integral. -/
theorem velocity_sub_canonical {ε : ℝ} (hε : 0 < ε) {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) (x : Plane) :
    Integrable (fun y : Plane => ω y • (regularizedKernel ε (x - y) - EulerLean.kernel (x - y))) volume ∧
      velocity ε ω x - canonicalVelocity ω x =
        ∫ y : Plane, ω y • (regularizedKernel ε (x - y) - EulerLean.kernel (x - y)) := by
  have hr := integrable_regularized hε h1 x
  have hk := integrable_vorticity_smul_kernel_of_memLp_one_top h1 hTop x
  refine ⟨(hr.sub hk).congr (Eventually.of_forall fun y => (smul_sub _ _ _).symm), ?_⟩
  simp_rw [smul_sub]
  exact (integral_sub hr hk).symm

/-- A genuine uniform whole-plane estimate for every positive splitting
radius. The near translated pole and the far L1 majorant are integrable
before either integral is bounded. -/
theorem norm_velocity_sub_canonical_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {ω : Plane → ℝ} (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) (x : Plane) :
    ‖velocity ε ω x - canonicalVelocity ω x‖ ≤
      4 * Real.pi * (eLpNorm ω ⊤ volume).toReal * δ +
        (eLpNorm ω 1 volume).toReal * ε ^ 2 / δ ^ 3 := by
  let S := Metric.ball x δ
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hi := velocity_sub_canonical hε h1 hTop x
  have hωint := memLp_one_iff_integrable.mp h1
  have hωbound := norm_ae_le_eLpNorm_top_toReal hTop
  have hnear : ‖∫ y in S, ω y • (regularizedKernel ε (x - y) - EulerLean.kernel (x - y))‖ ≤
      4 * Real.pi * (eLpNorm ω ⊤ volume).toReal * δ := by
    have hK := integral_norm_kernel_sub_ball x hδ
    calc
      _ ≤ ∫ y in S, (2 * (eLpNorm ω ⊤ volume).toReal) * ‖EulerLean.kernel (x - y)‖ := by
        apply norm_integral_le_of_norm_le (hK.1.const_mul _)
        filter_upwards [hωbound.filter_mono (ae_mono Measure.restrict_le_self)] with y hy
        rw [norm_smul]
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul hy (norm_difference_le_two_kernel hε (x - y))
            (norm_nonneg _) ENNReal.toReal_nonneg
      _ = _ := by rw [integral_const_mul, hK.2]; ring
  have hcoeff : 0 ≤ ε ^ 2 / δ ^ 3 := div_nonneg (sq_nonneg _) (pow_pos hδ 3).le
  have hfar : ‖∫ y in Sᶜ, ω y • (regularizedKernel ε (x - y) - EulerLean.kernel (x - y))‖ ≤
      (eLpNorm ω 1 volume).toReal * ε ^ 2 / δ ^ 3 := by
    calc
      _ ≤ ∫ y in Sᶜ, (ε ^ 2 / δ ^ 3) * ‖ω y‖ := by
        apply norm_integral_le_of_norm_le (hωint.norm.integrableOn.const_mul _)
        filter_upwards [ae_restrict_mem hS.compl] with y hy
        have hdist : δ ≤ ‖x - y‖ := by
          have hd : δ ≤ dist y x := le_of_not_gt hy
          simpa only [dist_eq_norm, norm_sub_rev] using hd
        have hz : x - y ≠ 0 := norm_pos_iff.mp (hδ.trans_le hdist)
        have hb := (norm_difference_le_cube hε hz).trans
          (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hδ 3)
            (pow_le_pow_left₀ hδ.le hdist 3))
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (mul_comm _ _)
      _ = (ε ^ 2 / δ ^ 3) * ∫ y in Sᶜ, ‖ω y‖ := integral_const_mul _ _
      _ ≤ (ε ^ 2 / δ ^ 3) * ∫ y : Plane, ‖ω y‖ :=
        mul_le_mul_of_nonneg_left
          (integral_mono_measure Measure.restrict_le_self
            (Eventually.of_forall fun _ => norm_nonneg _) hωint.norm) hcoeff
      _ = _ := by rw [integral_norm_vorticity_eq_eLpNorm_one_toReal h1]; ring
  rw [hi.2, ← integral_add_compl hS hi.1]
  exact (norm_add_le _ _).trans (add_le_add hnear hfar)

/-- Any genuine positive regularization sequence tending to zero gives
actual uniform convergence over the whole plane. The splitting radius is
chosen once from the tolerance, before the sequence index and the pole. -/
theorem tendstoUniformly_velocity {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    TendstoUniformly (fun n => velocity (ε n) ω) (canonicalVelocity ω) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro η hη
  let A := (eLpNorm ω 1 volume).toReal
  let B := (eLpNorm ω ⊤ volume).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  let δ := η / (8 * Real.pi * (B + 1))
  have hden : 0 < 8 * Real.pi * (B + 1) := by positivity
  have hδ : 0 < δ := div_pos hη hden
  have hδeq : δ * (8 * Real.pi * (B + 1)) = η := by
    dsimp [δ]
    exact div_mul_cancel₀ η hden.ne'
  have hnear : 4 * Real.pi * B * δ < η / 2 := by
    nlinarith [mul_pos Real.pi_pos hδ]
  have hfar : Tendsto (fun n => A * ε n ^ 2 / δ ^ 3) atTop (𝓝 0) := by
    simpa using ((hε.pow 2).const_mul A).div_const (δ ^ 3)
  filter_upwards [hfar.eventually (gt_mem_nhds (half_pos hη))] with n hn x
  rw [dist_eq_norm, norm_sub_rev]
  exact (norm_velocity_sub_canonical_le (hεpos n) hδ h1 hTop x).trans_lt (by
    change 4 * Real.pi * B * δ + A * ε n ^ 2 / δ ^ 3 < η
    linarith)

/-- The literal epsilon_n=1/(n+1) sequence used in the scalar potential
regularization has the proved whole-plane uniform derivative limit. -/
theorem tendstoUniformly_velocity_one_div {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) :
    TendstoUniformly (fun n : ℕ => velocity (1 / ((n : ℝ) + 1)) ω)
      (canonicalVelocity ω) atTop :=
  tendstoUniformly_velocity h1 hTop (fun n => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat

end EulerLean.Euler.LogKernelRegularization

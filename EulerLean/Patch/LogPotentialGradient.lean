import EulerLean.Patch.LogEnergyIntegrability
import EulerLean.Patch.UniformAdaptedBounds
import EulerLean.Euler.LogKernelRegularization
import EulerLean.Euler.CanonicalJointContinuity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Genuine C1 regularity and gradient of the actual logarithmic potential

Source: Section7.1, PDFp76. Potentials are literal absolutely convergent
integrals with the unnormalized logarithm. Fixed positive regularization
has a globally bounded differential. Stationary dominated convergence
identifies the same potential, while actual uniform convergence of the
derivatives gives its true differential and physical gradient sign. No
moving-pole domination or kinetic/log-energy integration by parts is used.
-/

noncomputable section

namespace EulerLean.Patch.LogPotentialGradient

open Set Filter MeasureTheory Measure LogEnergyIntegrability Euler
open scoped ENNReal Topology

def potential (ω : Plane → ℝ) (x : Plane) : ℝ := ∫ y : Plane, ω y * logKernel (x - y)

/-- The actual potential converges at every point, including source
points. The translated near singularity is integrated before domination. -/
theorem integrable_potential {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ω y = 0)
    (x : Plane) : Integrable (fun y : Plane => ω y * logKernel (x - y)) volume := by
  let S := max R ‖x‖
  let B := (eLpNorm ω ⊤ volume).toReal
  have hi := ((integrable_nearLog_sub_left x).1.const_mul B).add
    ((memLp_one_iff_integrable.mp h1).norm.const_mul (farConstant S))
  apply hi.mono' (h1.aestronglyMeasurable.mul
    (measurable_logKernel.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  filter_upwards [hsupport, norm_ae_le_eLpNorm_top_toReal hTop] with y hy hby
  change ‖ω y * logKernel (x - y)‖ ≤ B * nearLog (x - y) + farConstant S * ‖ω y‖
  by_cases hy0 : ω y = 0
  · simp only [hy0, zero_mul, norm_zero, mul_zero, add_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (nearLog_nonneg _)
  have hyR : y ∈ Metric.closedBall (0 : Plane) R := by
    by_contra hn
    exact hy0 (hy hn)
  have hxS : x ∈ Metric.closedBall (0 : Plane) S := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using le_max_right R ‖x‖
  have hyS : y ∈ Metric.closedBall (0 : Plane) S := Metric.closedBall_subset_closedBall (le_max_left _ _) hyR
  have hb := abs_logKernel_sub_le hxS hyS
  rw [norm_mul, Real.norm_eq_abs (logKernel _)]
  calc
    _ ≤ ‖ω y‖ * (nearLog (x - y) + farConstant S) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = ‖ω y‖ * nearLog (x - y) + farConstant S * ‖ω y‖ := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hby (nearLog_nonneg _)) le_rfl

def regularizedLog (ε : ℝ) (z : Plane) : ℝ := Real.log (‖z‖ ^ 2 + ε ^ 2) / 2

def regularizedDifferential (ε : ℝ) (z : Plane) : Plane →L[ℝ] ℝ :=
  (‖z‖ ^ 2 + ε ^ 2)⁻¹ • innerSL ℝ z

def regularizedPotential (ε : ℝ) (ω : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y : Plane, ω y * regularizedLog ε (x - y)

theorem contDiff_regularizedLog {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (regularizedLog ε) :=
  (((contDiff_norm_sq ℝ).add contDiff_const).log (fun z =>
    (add_pos_of_nonneg_of_pos (sq_nonneg ‖z‖) (sq_pos_of_pos hε)).ne')).div_const 2

theorem hasFDerivAt_regularizedLog {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    HasFDerivAt (regularizedLog ε) (regularizedDifferential ε z) z := by
  have hd := ((((hasFDerivAt_id z).norm_sq).add_const (ε ^ 2)).log
    (add_pos_of_nonneg_of_pos (sq_nonneg ‖z‖) (sq_pos_of_pos hε)).ne').const_mul (1 / 2 : ℝ)
  convert! hd using 1
  · funext w
    simp only [regularizedLog, id_eq]
    ring
  · ext v
    simp only [regularizedDifferential, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, id_eq]
    ring

theorem continuous_regularizedDifferential {ε : ℝ} (hε : 0 < ε) :
    Continuous (regularizedDifferential ε) := by
  have heq : regularizedDifferential ε = fderiv ℝ (regularizedLog ε) :=
    funext fun z => (hasFDerivAt_regularizedLog hε z).fderiv.symm
  rw [heq]
  exact (contDiff_regularizedLog hε).continuous_fderiv (by simp)

/-- The bound depends on the fixed regularization, uniformly in the
spatial point. It is not used as a majorant while ε tends to zero. -/
theorem norm_regularizedDifferential_le {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    ‖regularizedDifferential ε z‖ ≤ ε⁻¹ := by
  have hp : 0 < ‖z‖ ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  rw [regularizedDifferential, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    innerSL_apply_norm, ← div_eq_inv_mul]
  rw [← one_div]
  apply (div_le_div_iff₀ hp hε).mpr
  nlinarith [sq_nonneg (‖z‖ - ε)]

/-- Compact essential support controls every fixed regularized potential;
the source density need not be continuous or pointwise bounded. -/
theorem integrable_regularizedPotential {ω : Plane → ℝ} (h1 : MemLp ω 1 volume) {R ε : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ω y = 0)
    (hε : 0 < ε) (x : Plane) :
    Integrable (fun y : Plane => ω y * regularizedLog ε (x - y)) volume := by
  have hc : Continuous (fun y : Plane => regularizedLog ε (x - y)) :=
    (contDiff_regularizedLog hε).continuous.comp (continuous_const.sub continuous_id)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) R).exists_bound_of_continuousOn hc.continuousOn
  apply ((memLp_one_iff_integrable.mp h1).norm.mul_const C).mono' (h1.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  filter_upwards [hsupport] with y hy
  change ‖ω y * regularizedLog ε (x - y)‖ ≤ ‖ω y‖ * C
  by_cases hyR : y ∈ Metric.closedBall (0 : Plane) R
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC y hyR) (norm_nonneg _)
  · simp only [hy hyR, zero_mul, norm_zero, le_refl]

/-- The true operator-valued integrand is absolutely integrable for
every fixed positive ε; the target CLM space is complete. -/
theorem integrable_regularizedDifferential {ω : Plane → ℝ} (h1 : MemLp ω 1 volume)
    {ε : ℝ} (hε : 0 < ε) (x : Plane) :
    Integrable (fun y : Plane => ω y • regularizedDifferential ε (x - y)) volume := by
  apply ((memLp_one_iff_integrable.mp h1).norm.mul_const ε⁻¹).mono'
    (h1.aestronglyMeasurable.smul ((continuous_regularizedDifferential hε).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
  exact Eventually.of_forall fun y => by
    change ‖ω y • regularizedDifferential ε (x - y)‖ ≤ ‖ω y‖ * ε⁻¹
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_regularizedDifferential_le hε _) (norm_nonneg _)

/-- Fixed regularization permits actual differentiation under the
integral using a global integrable derivative bound. -/
theorem hasFDerivAt_regularizedPotential {ω : Plane → ℝ} (h1 : MemLp ω 1 volume) {R ε : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ω y = 0)
    (hε : 0 < ε) (x : Plane) :
    HasFDerivAt (regularizedPotential ε ω)
      (∫ y : Plane, ω y • regularizedDifferential ε (x - y)) x := by
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y : Plane => ω y * regularizedLog ε (x - y))
    (F' := fun x y : Plane => ω y • regularizedDifferential ε (x - y))
    (s := univ) (bound := fun y => ‖ω y‖ * ε⁻¹) univ_mem
  · exact Eventually.of_forall fun z => h1.aestronglyMeasurable.mul
      ((contDiff_regularizedLog hε).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact integrable_regularizedPotential h1 hsupport hε x
  · exact h1.aestronglyMeasurable.smul ((continuous_regularizedDifferential hε).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun y z _ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_regularizedDifferential_le hε _) (norm_nonneg _)
  · exact (memLp_one_iff_integrable.mp h1).norm.mul_const ε⁻¹
  · exact Eventually.of_forall fun y z _ => by
      convert! ((hasFDerivAt_regularizedLog hε (z - y)).comp z
        ((hasFDerivAt_id z).sub_const y)).const_mul (ω y) using 1

/-- A stationary majorant for positive regularizations at most one.
The pole itself is excluded only in this pointwise inequality. -/
theorem abs_regularizedLog_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {z : Plane} (hz : z ≠ 0) :
    |regularizedLog ε z| ≤ |logKernel z| + Real.log 2 / 2 := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hp : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hr
  have he : ε ^ 2 ≤ 1 := by nlinarith
  have hlog : Real.log (‖z‖ ^ 2) = 2 * logKernel z := by
    simp only [Real.log_pow, logKernel, Nat.cast_ofNat]
  have hlo := Real.log_le_log hp (le_add_of_nonneg_right (sq_nonneg ε))
  rw [hlog] at hlo
  have hC : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  apply abs_le.mpr
  constructor
  · dsimp only [regularizedLog]
    linarith [neg_abs_le (logKernel z)]
  · by_cases hr1 : ‖z‖ ≤ 1
    · have hden : ‖z‖ ^ 2 + ε ^ 2 ≤ 2 := by nlinarith
      have hu := Real.log_le_log (add_pos_of_pos_of_nonneg hp (sq_nonneg ε)) hden
      dsimp only [regularizedLog]
      linarith [abs_nonneg (logKernel z)]
    · have hden : ‖z‖ ^ 2 + ε ^ 2 ≤ 2 * ‖z‖ ^ 2 := by nlinarith
      have hu := Real.log_le_log (add_pos_of_pos_of_nonneg hp (sq_nonneg ε)) hden
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne', hlog] at hu
      dsimp only [regularizedLog]
      linarith [le_abs_self (logKernel z)]

theorem tendsto_regularizedLog {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {z : Plane} (hz : z ≠ 0) :
    Tendsto (fun n => regularizedLog (ε n) z) atTop (𝓝 (logKernel z)) := by
  have hd : Tendsto (fun n => ‖z‖ ^ 2 + ε n ^ 2) atTop (𝓝 (‖z‖ ^ 2)) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), add_zero] using tendsto_const_nhds.add (hε.pow 2)
  have ht := ((Real.continuousAt_log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).tendsto.comp hd).div_const 2
  have hval : Real.log (‖z‖ ^ 2) / 2 = logKernel z := by
    rw [Real.log_pow]
    dsimp only [logKernel]
    ring
  rw [hval] at ht
  exact ht

/-- The actual regularized potentials converge to the same literal
potential at every spatial point. The stationary absolute majorant is
integrable first, and the one excluded pole is a genuine null singleton. -/
theorem tendsto_regularizedPotential {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ω y = 0)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) (x : Plane) :
    Tendsto (fun n => regularizedPotential (ε n) ω x) atTop (𝓝 (potential ω x)) := by
  have hi := (integrable_potential h1 hTop hsupport x).norm.add
    ((memLp_one_iff_integrable.mp h1).norm.const_mul (Real.log 2 / 2))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun y => ‖ω y * logKernel (x - y)‖ + (Real.log 2 / 2) * ‖ω y‖)
  · exact Eventually.of_forall fun n => (integrable_regularizedPotential h1 hsupport (hεpos n) x).aestronglyMeasurable
  · filter_upwards [hε.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    filter_upwards [Measure.ae_ne (volume : Measure Plane) x] with y hy
    have hz : x - y ≠ 0 := sub_ne_zero.mpr hy.symm
    rw [norm_mul, Real.norm_eq_abs (regularizedLog _ _)]
    have hb := mul_le_mul_of_nonneg_left (abs_regularizedLog_le (hεpos n) hn.le hz) (norm_nonneg (ω y))
    simpa only [mul_add, mul_comm, Real.norm_eq_abs, norm_mul] using hb
  · exact hi
  · filter_upwards [Measure.ae_ne (volume : Measure Plane) x] with y hy
    exact (tendsto_regularizedLog hε (sub_ne_zero.mpr hy.symm)).const_mul (ω y)

/-- The actual regularized differential is the same fixed isometric
rotation/Riesz transform of the actual regularized velocity kernel. -/
theorem kernelToDual_regularizedKernel (ε : ℝ) (z : Plane) :
    UniformAdaptedBounds.kernelToDual (LogKernelRegularization.regularizedKernel ε z) =
      regularizedDifferential ε z := by
  have heq : LogKernelRegularization.regularizedKernel ε z =
      UniformAdaptedBounds.quarterTurn ((‖z‖ ^ 2 + ε ^ 2)⁻¹ • z) := by
    rw [map_smul, UniformAdaptedBounds.quarterTurn_apply]
    rfl
  change (InnerProductSpace.toDual ℝ Plane) (UniformAdaptedBounds.quarterTurn.symm
    (LogKernelRegularization.regularizedKernel ε z)) = _
  rw [heq, LinearIsometryEquiv.symm_apply_apply, map_smul]
  rfl

/-- The genuine complete-space Bochner integral commutes with the
actual fixed linear isometry, after absolute integrability is proved. -/
theorem hasFDerivAt_regularizedPotential_velocity {ω : Plane → ℝ} (h1 : MemLp ω 1 volume) {R ε : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ω y = 0)
    (hε : 0 < ε) (x : Plane) :
    HasFDerivAt (regularizedPotential ε ω)
      (UniformAdaptedBounds.kernelToDual (LogKernelRegularization.velocity ε ω x)) x := by
  have hi := LogKernelRegularization.integrable_regularized hε h1 x
  have hm := (UniformAdaptedBounds.kernelToDual.toContinuousLinearMap.integral_comp_comm hi).symm
  change UniformAdaptedBounds.kernelToDual (LogKernelRegularization.velocity ε ω x) =
    ∫ y : Plane, UniformAdaptedBounds.kernelToDual
      (ω y • LogKernelRegularization.regularizedKernel ε (x - y)) at hm
  simp_rw [map_smul, kernelToDual_regularizedKernel] at hm
  rw [show UniformAdaptedBounds.kernelToDual (LogKernelRegularization.velocity ε ω x) =
    ∫ y : Plane, ω y • regularizedDifferential ε (x - y) from hm]
  exact hasFDerivAt_regularizedPotential h1 hsupport hε x

/-- Uniform convergence of the actual derivatives and pointwise
convergence to the actual potential give its true Frechet derivative.
No differentiability of the singular potential is assumed. -/
theorem hasFDerivAt_potential {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ω y = 0)
    (x : Plane) :
    HasFDerivAt (potential ω) (UniformAdaptedBounds.kernelToDual (canonicalVelocity ω x)) x := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := by intro n; dsimp [ε]; positivity
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu := LogKernelRegularization.tendstoUniformly_velocity h1 hTop hεpos hε
  have hd := UniformAdaptedBounds.kernelToDual.isometry.uniformContinuous.comp_tendstoUniformly hu
  exact hasFDerivAt_of_tendstoUniformly hd
    (fun n y => hasFDerivAt_regularizedPotential_velocity h1 hsupport (hεpos n) y)
    (tendsto_regularizedPotential h1 hTop hsupport hεpos hε) x

/-- The physical sign and normalization: the gradient is minus the
counterclockwise perpendicular of the actual canonical velocity. -/
theorem gradient_potential {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ω y = 0)
    (x : Plane) : gradient (potential ω) x = -perp (canonicalVelocity ω x) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : UniformAdaptedBounds.quarterTurn.symm (canonicalVelocity ω x) =
      -perp (canonicalVelocity ω x) := by
    apply UniformAdaptedBounds.quarterTurn.injective
    rw [LinearIsometryEquiv.apply_symm_apply, UniformAdaptedBounds.quarterTurn_apply]
    simp
  have hd := hasFDerivAt_potential h1 hTop hsupport x
  change HasFDerivAt (potential ω)
    ((InnerProductSpace.toDual ℝ Plane) (-perp (canonicalVelocity ω x))) x
  rw [← heq]
  exact hd

/-- The actual singular potential is C1, because its now-proved true
differential is the continuous canonical field through a fixed isometry. -/
theorem contDiff_one_potential {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ω y = 0) :
    ContDiff ℝ 1 (potential ω) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨fun x => UniformAdaptedBounds.kernelToDual (canonicalVelocity ω x), ?_,
    hasFDerivAt_potential h1 hTop hsupport⟩
  exact UniformAdaptedBounds.kernelToDual.continuous.comp
    (continuous_canonicalVelocity_of_memLp_one_top h1 hTop)

/-- The source's physical stream convention holds at every point. -/
theorem perp_gradient_potential {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ω y = 0)
    (x : Plane) : perp (gradient (potential ω) x) = canonicalVelocity ω x := by
  rw [gradient_potential h1 hTop hsupport]
  simp

end EulerLean.Patch.LogPotentialGradient

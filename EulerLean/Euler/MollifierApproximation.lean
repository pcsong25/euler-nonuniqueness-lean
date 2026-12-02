import EulerLean.Euler.VelocityMollification
import EulerLean.Euler.OsgoodModulus
import EulerLean.Euler.OsgoodFlow
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Actual normalized mollifiers and uniform Osgood approximation

The kernels are the normalized genuine smooth bumps supplied by mathlib,
with outer radius 1/(n+1) and inner radius half as large. Positivity of their
unnormalized integrals is proved by mathlib before normalization. Thus every
kernel is nonnegative, smooth, compactly supported and has actual integral
one. The error of the actual velocity convolution is bounded by the given
uniform Osgood modulus evaluated at the shrinking outer radius; convergence
is derived from this bound, rather than assumed.
-/

noncomputable section

namespace EulerLean.Euler.MollifierApproximation

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Convolution Topology

def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_le_one (n : ℕ) : radius n ≤ 1 := by
  unfold radius
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem radius_tendsto_zero : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def bump (n : ℕ) : ContDiffBump (0 : Plane) where
  rIn := radius n / 2
  rOut := radius n
  rIn_pos := half_pos (radius_pos n)
  rIn_lt_rOut := half_lt_self (radius_pos n)

def mollifier (n : ℕ) : Plane → ℝ := (bump n).normed volume

theorem contDiff_mollifier (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (mollifier n) :=
  (bump n).contDiff_normed

theorem hasCompactSupport_mollifier (n : ℕ) : HasCompactSupport (mollifier n) :=
  (bump n).hasCompactSupport_normed

theorem mollifier_nonneg (n : ℕ) (x : Plane) : 0 ≤ mollifier n x :=
  (bump n).nonneg_normed x

theorem integrable_mollifier (n : ℕ) : Integrable (mollifier n) volume :=
  (bump n).integrable_normed

theorem integral_mollifier (n : ℕ) : (∫ x : Plane, mollifier n x) = 1 :=
  (bump n).integral_normed

theorem integral_norm_mollifier (n : ℕ) : (∫ x : Plane, ‖mollifier n x‖) = 1 := by
  simpa only [Real.norm_of_nonneg (mollifier_nonneg n _)] using integral_mollifier n

theorem support_mollifier (n : ℕ) :
    Function.support (mollifier n) = Metric.ball (0 : Plane) (radius n) :=
  (bump n).support_normed_eq

theorem tsupport_mollifier (n : ℕ) :
    tsupport (mollifier n) = Metric.closedBall (0 : Plane) (radius n) :=
  (bump n).tsupport_normed_eq

/-- The actual topological supports eventually fit inside every prescribed
positive ball, with one index before all points in the support. -/
theorem supports_shrink {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, tsupport (mollifier n) ⊆ Metric.ball (0 : Plane) ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (radius_tendsto_zero.eventually (gt_mem_nhds hε))
  refine ⟨N, fun n hn x hx => ?_⟩
  rw [tsupport_mollifier, Metric.mem_closedBall] at hx
  exact lt_of_le_of_lt hx (hN n hn)

/-- The probability normalization preserves every actual uniform speed bound. -/
theorem norm_velocity_le {v : ℝ → Plane → Plane} {a b U t : ℝ}
    (hspeed : ∀ t ∈ Icc a b, ∀ x, ‖v t x‖ ≤ U) (ht : t ∈ Icc a b)
    (n : ℕ) (x : Plane) :
    ‖VelocityMollification.velocity (mollifier n) v t x‖ ≤ U := by
  simpa only [integral_norm_mollifier, mul_one] using
    VelocityMollification.norm_velocity_le (contDiff_mollifier n)
      (hasCompactSupport_mollifier n) hspeed ht x

/-- A uniform Osgood modulus yields an explicit error bound for the actual
normalized convolutions, simultaneously for every time and every point. -/
theorem norm_velocity_sub_le {v : ℝ → Plane → Plane} {a b C t : ℝ}
    (hmeas : ∀ t ∈ Icc a b, AEStronglyMeasurable (v t) volume) (hC : 0 ≤ C)
    (hmod : ∀ t ∈ Icc a b, ∀ x y : Plane, ‖x - y‖ ≤ 1 →
      ‖v t x - v t y‖ ≤ C * Osgood.osgoodModulus 1 ‖x - y‖)
    (ht : t ∈ Icc a b) (n : ℕ) (x : Plane) :
    ‖VelocityMollification.velocity (mollifier n) v t x - v t x‖ ≤
      C * Osgood.osgoodModulus 1 (radius n) := by
  rw [← dist_eq_norm]
  change dist (((bump n).normed volume ⋆[lsmul ℝ ℝ, volume] v t) x) (v t x) ≤ _
  apply ContDiffBump.dist_normed_convolution_le (hmeas t ht)
  intro y hy
  have hyd' : ‖y - x‖ < radius n := by
    simpa only [Metric.mem_ball, dist_eq_norm, bump] using hy
  have hyd : ‖y - x‖ ≤ radius n := by
    exact hyd'.le
  have hyone : ‖y - x‖ ≤ 1 := hyd.trans (radius_le_one n)
  rw [dist_eq_norm]
  exact (hmod t ht y x hyone).trans
    (mul_le_mul_of_nonneg_left
      (Osgood.monotoneOn_osgoodModulus (by norm_num : (0 : ℝ) < 1)
        ⟨norm_nonneg _, hyone⟩ ⟨(radius_pos n).le, radius_le_one n⟩ hyd) hC)

/-- The explicit error bound tends to zero, including the removable zero of
the Osgood modulus. -/
theorem error_tendsto_zero (C : ℝ) :
    Tendsto (fun n : ℕ => C * Osgood.osgoodModulus 1 (radius n)) atTop (𝓝 0) := by
  have h := (((Osgood.continuous_osgoodModulus (by norm_num : (0 : ℝ) < 1)).tendsto 0).comp
    radius_tendsto_zero).const_mul C
  simpa only [Function.comp_def, Osgood.osgoodModulus_zero, mul_zero] using h

/-- One index works for all later kernels, all physical times, and the whole
plane. This is a derived uniform approximation, not a velocity-limit input. -/
theorem uniform_approximation {v : ℝ → Plane → Plane} {a b C : ℝ}
    (hmeas : ∀ t ∈ Icc a b, AEStronglyMeasurable (v t) volume) (hC : 0 ≤ C)
    (hmod : ∀ t ∈ Icc a b, ∀ x y : Plane, ‖x - y‖ ≤ 1 →
      ‖v t x - v t y‖ ≤ C * Osgood.osgoodModulus 1 ‖x - y‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b, ∀ x : Plane,
      ‖VelocityMollification.velocity (mollifier n) v t x - v t x‖ < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((error_tendsto_zero C).eventually (gt_mem_nhds hε))
  exact ⟨N, fun n hn t ht x => (norm_velocity_sub_le hmeas hC hmod ht n x).trans_lt (hN n hn)⟩

theorem tendstoUniformly_velocity {v : ℝ → Plane → Plane} {a b C : ℝ}
    (hmeas : ∀ t ∈ Icc a b, AEStronglyMeasurable (v t) volume) (hC : 0 ≤ C)
    (hmod : ∀ t ∈ Icc a b, ∀ x y : Plane, ‖x - y‖ ≤ 1 →
      ‖v t x - v t y‖ ≤ C * Osgood.osgoodModulus 1 ‖x - y‖) :
    TendstoUniformly
      (fun n (p : Icc a b × Plane) => VelocityMollification.velocity (mollifier n) v p.1 p.2)
      (fun p => v p.1 p.2) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_approximation hmeas hC hmod hε
  filter_upwards [eventually_ge_atTop N] with n hn
  intro p
  rw [dist_comm, dist_eq_norm]
  exact hN n hn p.1 p.1.2 p.2

/-- Nonnegative probability convolution inherits exactly the same Osgood
constant and modulus scale. Both original convolution integrals are genuinely
integrable before subtracting them. -/
theorem osgood_modulus_velocity {v : ℝ → Plane → Plane} {a b A C t : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hmod : ∀ t ∈ Icc a b, ∀ x y : Plane, ‖x - y‖ ≤ A →
      ‖v t x - v t y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖)
    (ht : t ∈ Icc a b) (n : ℕ) (x y : Plane) (hxy : ‖x - y‖ ≤ A) :
    ‖VelocityMollification.velocity (mollifier n) v t x -
      VelocityMollification.velocity (mollifier n) v t y‖ ≤
      C * Osgood.osgoodModulus A ‖x - y‖ := by
  have hintx := VelocityMollification.integrable_velocity_integrand
    (contDiff_mollifier n) (hasCompactSupport_mollifier n) hv ht x
  have hinty := VelocityMollification.integrable_velocity_integrand
    (contDiff_mollifier n) (hasCompactSupport_mollifier n) hv ht y
  rw [VelocityMollification.velocity_eq_integral, VelocityMollification.velocity_eq_integral,
    ← integral_sub hintx hinty]
  calc
    _ ≤ ∫ z : Plane, mollifier n z * (C * Osgood.osgoodModulus A ‖x - y‖) := by
      apply norm_integral_le_of_norm_le ((integrable_mollifier n).mul_const _)
      exact Eventually.of_forall fun z => by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (mollifier_nonneg n z)]
        have hdisp : x - z - (y - z) = x - y := by abel
        have h := hmod t ht (x - z) (y - z) (by simpa only [hdisp] using hxy)
        rw [hdisp] at h
        exact mul_le_mul_of_nonneg_left h (mollifier_nonneg n z)
    _ = _ := by rw [integral_mul_const, integral_mollifier, one_mul]

/-- The globally C¹ selected Osgood trajectory is identified on the physical
interval with the actual smooth flow by Lipschitz ODE uniqueness. No global
regularity of the private flow's unrestricted extension is assumed. -/
theorem twoTimeFlow_velocity_eq_flowOn {v : ℝ → Plane → Plane} {U A C : ℝ}
    (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 2 * U ≤ A)
    (hv : ContinuousOn (Function.uncurry v) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖v t x‖ ≤ U)
    (hmod : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : Plane, ‖x - y‖ ≤ A →
      ‖v t x - v t y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖)
    (n : ℕ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    Osgood.twoTimeFlow (VelocityMollification.velocity (mollifier n) v) t s x =
      PDE.Analysis.ODE.flowOn (VelocityMollification.velocity (mollifier n) v) 0 1 t s x := by
  have hF := VelocityMollification.continuousOn_velocity
    (contDiff_mollifier n) (hasCompactSupport_mollifier n) hv
  have hspeed' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (z : Plane) :
      ‖VelocityMollification.velocity (mollifier n) v r z‖ ≤ U := norm_velocity_le hspeed hr n z
  have hmod' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (z w : Plane) (hzw : ‖z - w‖ ≤ A) :
      ‖VelocityMollification.velocity (mollifier n) v r z -
        VelocityMollification.velocity (mollifier n) v r w‖ ≤ C * Osgood.osgoodModulus A ‖z - w‖ :=
    osgood_modulus_velocity hv hmod hr n z w hzw
  have hL := (VelocityMollification.isC1FieldOn
    (contDiff_mollifier n) (hasCompactSupport_mollifier n) hv hU hspeed).isLipschitzFieldOn
  exact hL.eq_flowOn_of_hasDerivWithinAt subset_rfl hs
    (Osgood.twoTimeFlow_diag hU hA hC hrange hF hspeed' hmod' hs x)
    (fun r hr => (Osgood.twoTimeFlow_hasDerivAt hU hA hC hrange hF hspeed' hmod' hs hr x).hasDerivWithinAt)
    t ht

end EulerLean.Euler.MollifierApproximation

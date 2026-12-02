import EulerLean.Euler.RegularizedCauchy
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Whole-plane velocity comparison from actual regularized configurations

The compact-label configuration norm controls the true forward maps wherever
the initial vorticity is nonzero. Genuine measure preservation and the proved
singular interaction estimate then control velocities uniformly on the whole
plane. Both actual regularization errors remain explicit.
-/

noncomputable section

namespace EulerLean.Euler.RegularizedVelocityLimit

open Set Filter MeasureTheory CompactLabelTransport
open scoped ENNReal Topology

def regularizationError (w₀ : Plane → ℝ) (n : ℕ) : ℝ :=
  ((28 * Real.pi + 8) * RegularizedEuler.initialNorm w₀) *
    Osgood.osgoodModulus 1 (MollifierApproximation.radius n)

theorem regularizationError_tendsto_zero (w₀ : Plane → ℝ) :
    Tendsto (regularizationError w₀) atTop (𝓝 0) :=
  MollifierApproximation.error_tendsto_zero _

theorem velocity_difference_of_configuration_gap
    {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {n m : ℕ} {Xn Xm : ℝ → C(Labels R, Plane)}
    (hn : RegularizedEuler.Conclusion w₀ h1 n R Xn)
    (hm : RegularizedEuler.Conclusion w₀ h1 m R Xm)
    {t δ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) (hδ8 : δ ≤ 1 / 8)
    (hgap : ‖Xn t - Xm t‖ ≤ δ) (x : Plane) :
    ‖RegularizedEuler.velocity n R w₀ Xn t x - RegularizedEuler.velocity m R w₀ Xm t x‖ ≤
      regularizationError w₀ n +
        (1000 * (Real.pi + 1)) * RegularizedEuler.initialNorm w₀ * Osgood.osgoodModulus 1 δ +
          regularizationError w₀ m := by
  have h := RegularizedCauchy.norm_velocity_sub_le_of_configuration_gap
    h1 hTop hsupport hn hm ht hδ hδ8 hgap (x := x) (y := x)
    (by simpa only [sub_self, norm_zero] using hδ : ‖x - x‖ ≤ δ)
  change ‖RegularizedEuler.velocity n R w₀ Xn t x - RegularizedEuler.velocity m R w₀ Xm t x‖ ≤
    regularizationError w₀ n + regularizationError w₀ m +
      (1000 * (Real.pi + 1)) * RegularizedEuler.initialNorm w₀ * Osgood.osgoodModulus 1 δ at h
  rwa [add_right_comm] at h

/-- Uniform convergence of the actual configurations controls the generated
fields on the whole plane. The configuration-Cauchy premise is discharged by
the actual regularized time estimate in the final construction. -/
theorem velocity_cauchy_of_configuration_cauchy
    {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
    (hcfg : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖X n t - X m t‖ < ε) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane,
      ‖RegularizedEuler.velocity n R w₀ (X n) t x -
        RegularizedEuler.velocity m R w₀ (X m) t x‖ < ε := by
  intro ε hε
  let C : ℝ := (1000 * (Real.pi + 1)) * RegularizedEuler.initialNorm w₀
  have hlim : Tendsto (fun δ : ℝ => C * Osgood.osgoodModulus 1 δ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := ((Osgood.continuous_osgoodModulus (by norm_num : (0 : ℝ) < 1)).tendsto 0).const_mul C
    simpa only [Osgood.osgoodModulus_zero, mul_zero] using h.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have hlt : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < 1 / 8 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  obtain ⟨δ, hδ, hδ8, hδcost⟩ :=
    (hpos.and (hlt.and (hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))))).exists
  obtain ⟨Ncfg, hcfgN⟩ := hcfg δ hδ
  obtain ⟨Ne, heN⟩ := eventually_atTop.mp
    ((regularizationError_tendsto_zero w₀).eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
  refine ⟨max Ncfg Ne, ?_⟩
  intro n hn m hm t ht x
  have hnC := (le_max_left Ncfg Ne).trans hn
  have hmC := (le_max_left Ncfg Ne).trans hm
  have hgap := hcfgN n hnC m hmC t ht
  have h := velocity_difference_of_configuration_gap h1 hTop hsupport
    (hX n) (hX m) ht hδ.le hδ8.le hgap.le x
  have hen := heN n ((le_max_right Ncfg Ne).trans hn)
  have hem := heN m ((le_max_right Ncfg Ne).trans hm)
  dsimp only [C] at hδcost
  linarith

/-- All configuration-Cauchy hypotheses are now discharged by the actual
regularized ODE construction, yielding whole-plane uniform field Cauchy. -/
theorem uniform_velocity_cauchy
    {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane,
      ‖RegularizedEuler.velocity n R w₀ (X n) t x -
        RegularizedEuler.velocity m R w₀ (X m) t x‖ < ε :=
  velocity_cauchy_of_configuration_cauchy h1 hTop hsupport hX
    (RegularizedCauchy.uniform_configuration_cauchy h1 hTop hsupport hX)

def limitVelocity (w₀ : Plane → ℝ) (R : ℝ) (X : ℕ → ℝ → C(Labels R, Plane))
    (t : ℝ) (x : Plane) : Plane :=
  limUnder atTop (fun n => RegularizedEuler.velocity n R w₀ (X n) t x)

/-- Completeness constructs an actual velocity limit. Uniform convergence
gives genuine joint continuity and the same speed/Osgood constants. -/
theorem limitVelocity_properties
    {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) :
    TendstoUniformlyOn (fun n (p : ℝ × Plane) => RegularizedEuler.velocity n R w₀ (X n) p.1 p.2)
      (Function.uncurry (limitVelocity w₀ R X)) atTop (Icc (0 : ℝ) 1 ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (limitVelocity w₀ R X)) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane,
      ‖limitVelocity w₀ R X t x‖ ≤ (2 * Real.pi + 1) * RegularizedEuler.initialNorm w₀) ∧
    ∀ A : ℝ, 1 ≤ A → ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : Plane, ‖x - y‖ ≤ A →
      ‖limitVelocity w₀ R X t x - limitVelocity w₀ R X t y‖ ≤
        ((28 * Real.pi + 8) * RegularizedEuler.initialNorm w₀) * Osgood.osgoodModulus A ‖x - y‖ := by
  have hCauchy : UniformCauchySeqOn
      (fun n (p : ℝ × Plane) => RegularizedEuler.velocity n R w₀ (X n) p.1 p.2)
      atTop (Icc (0 : ℝ) 1 ×ˢ univ) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := uniform_velocity_cauchy h1 hTop hsupport hX ε hε
    refine ⟨N, fun n hn m hm p hp => ?_⟩
    simpa only [dist_eq_norm] using hN n hn m hm p.1 hp.1 p.2
  have hconv : TendstoUniformlyOn
      (fun n (p : ℝ × Plane) => RegularizedEuler.velocity n R w₀ (X n) p.1 p.2)
      (Function.uncurry (limitVelocity w₀ R X)) atTop (Icc (0 : ℝ) 1 ×ˢ univ) :=
    hCauchy.tendstoUniformlyOn_of_tendsto (fun p hp => (hCauchy.cauchySeq hp).tendsto_limUnder)
  refine ⟨hconv, hconv.continuousOn (Eventually.of_forall
    (fun n => (hX n).velocity_continuous.continuousOn)).frequently, ?_, ?_⟩
  · intro t ht x
    exact le_of_tendsto (hconv.tendsto_at (x := (t, x)) ⟨ht, mem_univ x⟩).norm
      (Eventually.of_forall fun n => (hX n).speed t ht x)
  · intro A hA t ht x y hxy
    exact le_of_tendsto ((hconv.tendsto_at (x := (t, x)) ⟨ht, mem_univ x⟩).sub
      (hconv.tendsto_at (x := (t, y)) ⟨ht, mem_univ y⟩)).norm
      (Eventually.of_forall fun n => (hX n).osgood A hA t ht x y hxy)

/-- One actual uniformly convergent family and its actual field limit are
constructed solely from the real compact initial L1/Linfinity datum. -/
theorem exists_uniform_velocity_limit {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) :
    ∃ R > 0, (∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0) ∧
      ∃ X : ℕ → ℝ → C(Labels R, Plane),
        (∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) ∧
        TendstoUniformlyOn (fun n (p : ℝ × Plane) => RegularizedEuler.velocity n R w₀ (X n) p.1 p.2)
          (Function.uncurry (limitVelocity w₀ R X)) atTop (Icc (0 : ℝ) 1 ×ˢ univ) := by
  obtain ⟨R, hR, hsupport, X, hX⟩ := RegularizedEuler.exists_regularized_sequence h1 hTop hc
  exact ⟨R, hR, hsupport, X, hX, (limitVelocity_properties h1 hTop hsupport hX).1⟩

end EulerLean.Euler.RegularizedVelocityLimit

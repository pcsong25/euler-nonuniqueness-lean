import EulerLean.Euler.MollifierApproximation
import EulerLean.Euler.CanonicalLogLipschitz
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Genuine fixed-time nonlinear mollified test pairing

Absolute product integrability is proved before moving the actual normalized
mollifier across the test pairing. Shrinking bump convergence and dominated
convergence under the fixed L1 vorticity then give the limit. The scalar test
is the actual derivative of a smooth compact test applied to the actual
velocity sequence. No convolution or nonlinear convergence is assumed.

This is a fixed-time component; spacetime integration is separate.
-/

noncomputable section

namespace EulerLean.Euler.MollifiedNonlinearPairing

open Set Filter MeasureTheory ContinuousLinearMap Function MollifierApproximation
open scoped Topology Convolution

def density (ω g : Plane → ℝ) (n : ℕ) (p : Plane × Plane) : ℝ :=
  ω p.2 * mollifier n (p.1 - p.2) * g p.1

def average (n : ℕ) (g : Plane → ℝ) (z : Plane) : ℝ :=
  ∫ x : Plane, mollifier n (x - z) * g x

theorem mollifier_neg (n : ℕ) (x : Plane) : mollifier n (-x) = mollifier n x :=
  (bump n).normed_neg (μ := volume) x

/-- Genuine absolute joint integrability precedes Fubini. L1×L1
convolution integrability supplies the product, and the actual bounded test
factor is then multiplied into it. -/
theorem integrable_density {ω g : Plane → ℝ} (hω : Integrable ω volume)
    (hg : Continuous g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (n : ℕ) :
    Integrable (density ω g n) ((volume : Measure Plane).prod volume) := by
  have hi := hω.convolution_integrand (mul ℝ ℝ) (integrable_mollifier n)
  exact hi.mul_bdd (hg.comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall fun p => hB p.1)

theorem integrable_average_integrand {g : Plane → ℝ} (hg : Continuous g)
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (n : ℕ) (z : Plane) :
    Integrable (fun x : Plane => mollifier n (x - z) * g x) volume :=
  ((integrable_mollifier n).comp_sub_right z).mul_bdd hg.aestronglyMeasurable
    (Eventually.of_forall hB)

theorem norm_average_le {g : Plane → ℝ} (_hg : Continuous g)
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (n : ℕ) (z : Plane) : ‖average n g z‖ ≤ B := by
  have hi := ((integrable_mollifier n).comp_sub_right z).mul_const B
  calc
    _ ≤ ∫ x : Plane, mollifier n (x - z) * B := by
      apply norm_integral_le_of_norm_le hi
      exact Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_of_nonneg (mollifier_nonneg n _)]
        exact mul_le_mul_of_nonneg_left (hB x) (mollifier_nonneg n _)
    _ = B := by rw [integral_mul_const, integral_sub_right_eq_self, integral_mollifier, one_mul]

/-- Actual tested densities and the transferred pairing are integrable,
and their equality follows from the proved absolutely integrable product. -/
theorem pairing_eq_average {ω g : Plane → ℝ} (hω : Integrable ω volume)
    (hg : Continuous g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (n : ℕ) :
    Integrable (fun x : Plane => (∫ z : Plane, ω z * mollifier n (x - z)) * g x) volume ∧
    Integrable (fun z : Plane => ω z * average n g z) volume ∧
    (∫ x : Plane, (∫ z : Plane, ω z * mollifier n (x - z)) * g x) =
      ∫ z : Plane, ω z * average n g z := by
  have hi := integrable_density hω hg hB n
  have heq (x : Plane) : (∫ z : Plane, density ω g n (x, z)) =
      (∫ z : Plane, ω z * mollifier n (x - z)) * g x := by
    simp only [density, integral_mul_const]
  have heq' (z : Plane) : (∫ x : Plane, density ω g n (x, z)) = ω z * average n g z := by
    simp only [density, average, mul_assoc, integral_const_mul]
  refine ⟨hi.integral_prod_left.congr (Eventually.of_forall heq),
    hi.integral_prod_right.congr (Eventually.of_forall heq'), ?_⟩
  calc
    _ = ∫ x : Plane, ∫ z : Plane, density ω g n (x, z) := by simp_rw [heq]
    _ = ∫ z : Plane, ∫ x : Plane, density ω g n (x, z) := integral_integral_swap hi
    _ = _ := by simp_rw [heq']

theorem average_eq_convolution (n : ℕ) (g : Plane → ℝ) (z : Plane) :
    average n g z = (mollifier n ⋆[lsmul ℝ ℝ, volume] g) z := by
  rw [convolution_eq_swap]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    have hρ : mollifier n (z - x) = mollifier n (x - z) := by
      rw [← neg_sub x z, mollifier_neg]
    simp only [lsmul_apply, smul_eq_mul, hρ]

/-- Uniform convergence to a continuous limit supplies the genuine joint
index/space limit needed by the primary shrinking-bump theorem. -/
theorem tendsto_uncurry_of_uniform {g : ℕ → Plane → ℝ} {f : Plane → ℝ}
    (hf : Continuous f) (hconv : TendstoUniformly g f atTop) (z : Plane) :
    Tendsto (uncurry g) (atTop ×ˢ 𝓝 z) (𝓝 (f z)) := by
  have hu : TendstoUniformly (fun p : ℕ × Plane => g p.1) f (atTop ×ˢ 𝓝 z) :=
    fun s hs => tendsto_fst.eventually (hconv s hs)
  exact hu.tendsto_comp hf.continuousAt tendsto_snd

/-- The kernels here are the actual normalized bumps with radius 1/(n+1).
Their probability/shrinking-support convergence is proved in mathlib. -/
theorem average_tendsto {g : ℕ → Plane → ℝ} {f : Plane → ℝ}
    (hg : ∀ n, Continuous (g n)) (hf : Continuous f)
    (hconv : TendstoUniformly g f atTop) (z : Plane) :
    Tendsto (fun n => average n (g n) z) atTop (𝓝 (f z)) := by
  simp_rw [average_eq_convolution]
  exact ContDiffBump.convolution_tendsto_right (φ := bump) (μ := volume)
    radius_tendsto_zero (Eventually.of_forall fun n => (hg n).aestronglyMeasurable)
    (tendsto_uncurry_of_uniform hf hconv z) tendsto_const_nhds

theorem scalar_pairing_tendsto {ω f : Plane → ℝ} {g : ℕ → Plane → ℝ}
    (hω : Integrable ω volume) (hg : ∀ n, Continuous (g n)) (hf : Continuous f)
    {B : ℝ} (hB : ∀ n x, ‖g n x‖ ≤ B) (hconv : TendstoUniformly g f atTop) :
    Tendsto (fun n => ∫ x : Plane, (∫ z : Plane, ω z * mollifier n (x - z)) * g n x)
      atTop (𝓝 (∫ x : Plane, ω x * f x)) := by
  have hd := tendsto_integral_of_dominated_convergence (μ := (volume : Measure Plane))
    (F := fun n z => ω z * average n (g n) z) (f := fun z => ω z * f z)
    (fun z => ‖ω z‖ * B)
    (fun n => (pairing_eq_average hω (hg n) (hB n) n).2.1.aestronglyMeasurable)
    (hω.norm.mul_const B)
    (fun n => Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_average_le (hg n) (hB n) n z) (norm_nonneg _))
    (Eventually.of_forall fun z => tendsto_const_nhds.mul (average_tendsto hg hf hconv z))
  exact hd.congr' (Eventually.of_forall fun n => (pairing_eq_average hω (hg n) (hB n) n).2.2.symm)

/-- The actual transferred probability average supplies a bound independent
of the mollifier index, suitable for later genuine time integration. -/
theorem norm_pairing_le {ω g : Plane → ℝ} (hω : Integrable ω volume)
    (hg : Continuous g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (n : ℕ) :
    ‖∫ x : Plane, (∫ z : Plane, ω z * mollifier n (x - z)) * g x‖ ≤
      B * ∫ z : Plane, ‖ω z‖ := by
  rw [(pairing_eq_average hω hg hB n).2.2]
  calc
    _ ≤ ∫ z : Plane, ‖ω z‖ * B := by
      apply norm_integral_le_of_norm_le (hω.norm.mul_const B)
      exact Eventually.of_forall fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_average_le hg hB n z) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const, mul_comm]

/-- The full spatial L1 bound also precedes any later spacetime Fubini
argument. It bounds the integral of the absolute tested density, not only
the absolute value of its signed integral. -/
theorem integral_norm_pairing_le {ω g : Plane → ℝ} (hω : Integrable ω volume)
    (hg : Continuous g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (n : ℕ) :
    (∫ x : Plane, ‖(∫ z : Plane, ω z * mollifier n (x - z)) * g x‖) ≤
      B * ∫ z : Plane, ‖ω z‖ := by
  have hi := integrable_density hω hg hB n
  have hb := (hω.norm.convolution_integrand (mul ℝ ℝ) (integrable_mollifier n)).mul_const B
  calc
    _ = ∫ x : Plane, ‖∫ z : Plane, density ω g n (x, z)‖ := by simp only [density, integral_mul_const]
    _ ≤ ∫ x : Plane, ∫ z : Plane, ‖density ω g n (x, z)‖ :=
      integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
        (fun x => norm_integral_le_integral_norm _)
    _ = ∫ p : Plane × Plane, ‖density ω g n p‖ := (integral_prod _ hi.norm).symm
    _ ≤ ∫ p : Plane × Plane, (‖ω p.2‖ * mollifier n (p.1 - p.2)) * B := by
      apply integral_mono hi.norm hb
      intro p
      simp only [density, norm_mul, Real.norm_of_nonneg (mollifier_nonneg n _)]
      exact mul_le_mul_of_nonneg_left (hB p.1) (mul_nonneg (norm_nonneg _) (mollifier_nonneg n _))
    _ = ∫ z : Plane, ∫ x : Plane, (‖ω z‖ * mollifier n (x - z)) * B := integral_prod_symm _ hb
    _ = ∫ z : Plane, ‖ω z‖ * B := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change (∫ x : Plane, (‖ω z‖ * mollifier n (x - z)) * B) = ‖ω z‖ * B
        rw [integral_mul_const, integral_const_mul, integral_sub_right_eq_self, integral_mollifier, mul_one]
    _ = _ := by rw [integral_mul_const, mul_comm]

theorem integrable_mollified_integrand {ω : Plane → ℝ} (hω : Integrable ω volume)
    (n : ℕ) (x : Plane) :
    Integrable (fun z : Plane => ω z * mollifier n (x - z)) volume := by
  obtain ⟨C, hC⟩ := (hasCompactSupport_mollifier n).exists_bound_of_continuous
    (contDiff_mollifier n).continuous
  exact hω.mul_bdd ((contDiff_mollifier n).continuous.comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable (Eventually.of_forall fun z => hC (x - z))

theorem test_velocity_uniform {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    {u : Plane → Plane} {v : ℕ → Plane → Plane} (hconv : TendstoUniformly v u atTop) :
    TendstoUniformly (fun n x => fderiv ℝ ψ x (v n x))
      (fun x => fderiv ℝ ψ x (u x)) atTop := by
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv (by simp))
  let D := max 1 C
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hbound (x : Plane) : ‖fderiv ℝ ψ x‖ ≤ D := (hC x).trans (le_max_right _ _)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hconv (ε / D) (div_pos hε hD)] with n hn
  intro x
  have hgap := hn x
  rw [dist_eq_norm] at hgap
  rw [dist_eq_norm, ← map_sub]
  calc
    _ ≤ ‖fderiv ℝ ψ x‖ * ‖u x - v n x‖ := (fderiv ℝ ψ x).le_opNorm _
    _ ≤ D * ‖u x - v n x‖ := mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
    _ < D * (ε / D) := mul_lt_mul_of_pos_left hgap hD
    _ = ε := mul_div_cancel₀ ε hD.ne'

/-- A single actual compact-test constant precedes the vorticity, velocity,
speed bound and mollifier index. Both the transferred average and the true
nonlinear integrals have their common absolute bound. -/
theorem exists_test_pairing_bound {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    ∃ C > 0, ∀ ω : Plane → ℝ, MemLp ω 1 volume → ∀ u : Plane → Plane,
      Continuous u → ∀ U : ℝ, (∀ x, ‖u x‖ ≤ U) → ∀ n : ℕ,
      (∀ z, ‖average n (fun x => fderiv ℝ ψ x (u x)) z‖ ≤ U * C) ∧
      ‖∫ x : Plane, (∫ z : Plane, ω z * mollifier n (x - z)) * fderiv ℝ ψ x (u x)‖ ≤
        U * C * (eLpNorm ω 1 volume).toReal ∧
      ‖∫ x : Plane, ω x * fderiv ℝ ψ x (u x)‖ ≤ U * C * (eLpNorm ω 1 volume).toReal ∧
      (∫ x : Plane, ‖(∫ z : Plane, ω z * mollifier n (x - z)) * fderiv ℝ ψ x (u x)‖) ≤
        U * C * (eLpNorm ω 1 volume).toReal := by
  obtain ⟨C₀, hC₀⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv (by simp))
  let C := max 1 C₀
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C, hC, fun ω hω1 u hu U hspeed n => ?_⟩
  have hω : Integrable ω volume := memLp_one_iff_integrable.mp hω1
  have hg : Continuous (fun x => fderiv ℝ ψ x (u x)) :=
    (hψ.continuous_fderiv (by simp)).clm_apply hu
  have hB (x : Plane) : ‖fderiv ℝ ψ x (u x)‖ ≤ U * C := by
    calc
      _ ≤ ‖fderiv ℝ ψ x‖ * ‖u x‖ := (fderiv ℝ ψ x).le_opNorm _
      _ ≤ C * U := mul_le_mul ((hC₀ x).trans (le_max_right _ _)) (hspeed x) (norm_nonneg _) hC.le
      _ = _ := mul_comm _ _
  refine ⟨fun z => norm_average_le hg hB n z, ?_, ?_, ?_⟩
  · simpa only [integral_norm_vorticity_eq_eLpNorm_one_toReal hω1] using norm_pairing_le hω hg hB n
  · calc
      _ ≤ ∫ x : Plane, ‖ω x‖ * (U * C) := by
        apply norm_integral_le_of_norm_le (hω.norm.mul_const (U * C))
        exact Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
      _ = _ := by rw [integral_mul_const, integral_norm_vorticity_eq_eLpNorm_one_toReal hω1, mul_comm]
  · simpa only [integral_norm_vorticity_eq_eLpNorm_one_toReal hω1] using integral_norm_pairing_le hω hg hB n

/-- The actual smooth velocity sequence and smooth compact scalar test
give the nonlinear pairing limit. The joint, inner and tested densities
are genuinely integrable, rather than assigned zero by totalized integrals.
Only the actual velocity convergence is assumed; the mollified-density and
nonlinear tested convergence are derived. -/
theorem nonlinear_pairing_tendsto {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    {u : Plane → Plane} (hu : Continuous u) {v : ℕ → Plane → Plane}
    (hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n))
    {U : ℝ} (hspeed : ∀ n x, ‖v n x‖ ≤ U) (hconv : TendstoUniformly v u atTop)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    (∀ n, (∀ x : Plane, Integrable (fun z : Plane => ω z * mollifier n (x - z)) volume) ∧
      Integrable (fun p : Plane × Plane =>
        ω p.2 * mollifier n (p.1 - p.2) * fderiv ℝ ψ p.1 (v n p.1))
        ((volume : Measure Plane).prod volume) ∧
      Integrable (fun x : Plane =>
        (∫ z : Plane, ω z * mollifier n (x - z)) * fderiv ℝ ψ x (v n x)) volume) ∧
    Integrable (fun x : Plane => ω x * fderiv ℝ ψ x (u x)) volume ∧
    Tendsto (fun n => ∫ x : Plane,
      (∫ z : Plane, ω z * mollifier n (x - z)) * fderiv ℝ ψ x (v n x))
      atTop (𝓝 (∫ x : Plane, ω x * fderiv ℝ ψ x (u x))) := by
  have hω : Integrable ω volume := memLp_one_iff_integrable.mp hω1
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv (by simp))
  let D := max 1 C
  have hD : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  have hbound (x : Plane) : ‖fderiv ℝ ψ x‖ ≤ D := (hC x).trans (le_max_right _ _)
  let g := fun n x => fderiv ℝ ψ x (v n x)
  let f := fun x => fderiv ℝ ψ x (u x)
  have hg (n : ℕ) : Continuous (g n) := (hψ.continuous_fderiv (by simp)).clm_apply (hv n).continuous
  have hf : Continuous f := (hψ.continuous_fderiv (by simp)).clm_apply hu
  have hB (n : ℕ) (x : Plane) : ‖g n x‖ ≤ D * U :=
    ((fderiv ℝ ψ x).le_opNorm _).trans
      (mul_le_mul (hbound x) (hspeed n x) (norm_nonneg _) hD)
  have hlimit (x : Plane) : ‖u x‖ ≤ U :=
    le_of_tendsto (hconv.tendsto_at x).norm (Eventually.of_forall fun n => hspeed n x)
  have hfB (x : Plane) : ‖f x‖ ≤ D * U :=
    ((fderiv ℝ ψ x).le_opNorm _).trans
      (mul_le_mul (hbound x) (hlimit x) (norm_nonneg _) hD)
  refine ⟨fun n => ⟨integrable_mollified_integrand hω n,
    integrable_density hω (hg n) (hB n) n, (pairing_eq_average hω (hg n) (hB n) n).1⟩,
    hω.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hfB), ?_⟩
  exact scalar_pairing_tendsto hω hg hf hB (test_velocity_uniform hψ hc hconv)

end EulerLean.Euler.MollifiedNonlinearPairing

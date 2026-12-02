import EulerLean.Euler.CanonicalStability
import EulerLean.Euler.Compactness

/-!
# Uniform canonical velocity convergence from actual strong vorticity paths

Source: the canonical passage in Section6.1, PDF pp.64–67. Uniform strong
L¹ and Lq convergence, for any real q>2, gives one index controlling the
actual canonical convolutions at every physical time and every spatial
point. The quotient norms are converted to genuinely finite representative
difference norms. No L∞ or support hypothesis is imposed.

The last theorem identifies a regularized uniform field limit with that
actual canonical convolution when its proved canonical errors tend to zero.
These are convergence consequences, not existence or compactness postulates.
-/

namespace EulerLean.Compactness

open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Uniform convergence of the actual Lp quotient paths gives uniform
convergence of the real norm of the same representative differences. -/
theorem UniformStrongLpConvergence.uniform_eLpNorm_sub_toReal
    {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → ℝ → Plane → E} {g : ℝ → Plane → E}
    {p : ℝ≥0∞} {hp : 1 ≤ p} {μ : Measure Plane}
    (h : UniformStrongLpConvergence f g p hp μ) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      (eLpNorm (fun x => f n t x - g t x) p μ).toReal < ε := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  intro ε hε
  filter_upwards [h.uniform ε hε] with n hn t ht
  simpa only [← MemLp.toLp_sub, Lp.norm_toLp, Pi.sub_def] using hn t ht

end EulerLean.Compactness

namespace EulerLean.Euler

open Set Filter MeasureTheory Compactness
open scoped ENNReal Topology

/-- One index controls every time and the whole plane for the actual
canonical convolution, from the given common strong L¹/Lq representatives. -/
theorem tendstoUniformlyOn_canonicalVelocity_of_uniformStrongLp
    {q : ℝ} (hq : 2 < q) {hq₁ : 1 ≤ ENNReal.ofReal q}
    {ω : ℕ → ℝ → Plane → ℝ} {ν : ℝ → Plane → ℝ}
    (h1 : UniformStrongLpConvergence ω ν 1 le_rfl volume)
    (hqq : UniformStrongLpConvergence ω ν (ENNReal.ofReal q) hq₁ volume) :
    TendstoUniformlyOn (fun n (p : ℝ × Plane) => canonicalVelocity (ω n p.1) p.2)
      (fun p => canonicalVelocity (ν p.1) p.2) atTop (Icc (0 : ℝ) 1 ×ˢ univ) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hC := canonicalVelocityBoundConstant_pos q
  have hη : 0 < ε / (2 * canonicalVelocityBoundConstant q) := by positivity
  filter_upwards [h1.uniform_eLpNorm_sub_toReal _ hη,
    hqq.uniform_eLpNorm_sub_toReal _ hη] with n hn1 hnq p hp
  rw [dist_eq_norm, norm_sub_rev]
  calc
    _ ≤ canonicalVelocityBoundConstant q *
        ((eLpNorm (fun x => ω n p.1 x - ν p.1 x) 1 volume).toReal +
          (eLpNorm (fun x => ω n p.1 x - ν p.1 x) (ENNReal.ofReal q) volume).toReal) :=
      norm_canonicalVelocity_sub_le hq ((h1.sequence_path n).memLp p.1 hp.1)
        ((hqq.sequence_path n).memLp p.1 hp.1)
        (h1.limit_path.memLp p.1 hp.1) (hqq.limit_path.memLp p.1 hp.1) p.2
    _ < canonicalVelocityBoundConstant q *
        (ε / (2 * canonicalVelocityBoundConstant q) + ε / (2 * canonicalVelocityBoundConstant q)) :=
      mul_lt_mul_of_pos_left (add_lt_add (hn1 p.1 hp.1) (hnq p.1 hp.1)) hC
    _ = ε := by field_simp; ring

/-- A genuine uniform regularized field limit with vanishing actual
canonical error is the canonical velocity of the strong vorticity limit
at every physical time and every point, with no exceptional spatial set. -/
theorem eq_canonicalVelocity_of_uniformStrongLp_and_error
    {q : ℝ} (hq : 2 < q) {hq₁ : 1 ≤ ENNReal.ofReal q}
    {ω : ℕ → ℝ → Plane → ℝ} {ν : ℝ → Plane → ℝ}
    (h1 : UniformStrongLpConvergence ω ν 1 le_rfl volume)
    (hqq : UniformStrongLpConvergence ω ν (ENNReal.ofReal q) hq₁ volume)
    {un : ℕ → ℝ → Plane → Plane} {u : ℝ → Plane → Plane}
    (hu : TendstoUniformlyOn (fun n (p : ℝ × Plane) => un n p.1 p.2)
      (Function.uncurry u) atTop (Icc (0 : ℝ) 1 ×ˢ univ))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (herror : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖un n t x - canonicalVelocity (ω n t) x‖ ≤ e n) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, u t x = canonicalVelocity (ν t) x := by
  intro t ht x
  have hum := hu.tendsto_at (x := (t, x)) ⟨ht, mem_univ x⟩
  have hcm := (tendstoUniformlyOn_canonicalVelocity_of_uniformStrongLp hq h1 hqq).tendsto_at
    (x := (t, x)) ⟨ht, mem_univ x⟩
  have hzero : Tendsto (fun n => ‖un n t x - canonicalVelocity (ω n t) x‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => herror n t ht x) he
  have heq := tendsto_nhds_unique (hum.sub hcm).norm hzero
  exact sub_eq_zero.mp (norm_eq_zero.mp heq)

end EulerLean.Euler

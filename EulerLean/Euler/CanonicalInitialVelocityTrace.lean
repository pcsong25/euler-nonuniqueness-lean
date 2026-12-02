import EulerLean.Euler.QuadraticConvectionConvergence

/-!
# Actual canonical initial velocity trace of the same compactness limit

Source PDF65, the initial-trace assertion in Lemma6.3. Genuine strong
initial L1 and finite Lq convergence (q>2) gives uniform canonical velocity
convergence and hence actual local L2 class convergence. Every finite
constructed field has its literal canonical initial value by genuine
inverse initial identity and exact transport. Evaluating the SAME
uniform-time class convergence at zero and uniqueness of limits identifies
the already chosen velocity representative, first on every observation
ball and then a.e. on the whole plane by a countable cover.

No uniform vorticity infinity bound is used in the convergence estimate.
No initial velocity trace, limiting canonical identity, new representative
or new subsequence is supplied. Strong initial vorticity convergence is
an explicit analytic criterion; its application to the manuscript cutoff
data remains a separate obligation. This is not the full Lemma6.3 or a
Lagrangian limit-flow construction.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalInitialVelocityTrace
open Set Filter MeasureTheory CanonicalLocalSpatialCompactness CanonicalLocalTimeCompactness
open scoped ENNReal Topology

/-- Strong initial L1/Lq convergence gives genuine local L2 class convergence
of the actual canonical velocities, without an infinity norm assumption. -/
theorem tendsto_local_classes {q r : ℝ} (hq : 2 < q) {ω : ℕ → Plane → ℝ} {ν : Plane → ℝ}
    (h1 : ∀ n, MemLp (ω n) 1 volume) (hqq : ∀ n, MemLp (ω n) (ENNReal.ofReal q) volume)
    (hν1 : MemLp ν 1 volume) (hνq : MemLp ν (ENNReal.ofReal q) volume)
    (hc1 : Tendsto (fun n => (eLpNorm (fun x => ω n x - ν x) 1 volume).toReal) atTop (𝓝 0))
    (hcq : Tendsto (fun n => (eLpNorm (fun x => ω n x - ν x) (ENNReal.ofReal q) volume).toReal)
      atTop (𝓝 0)) :
    Tendsto (fun n => velocityClass hq r (h1 n) (hqq n)) atTop (𝓝 (velocityClass hq r hν1 hνq)) := by
  let μ : Measure Plane := volume.restrict (Metric.ball (0 : Plane) r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hC := (canonicalVelocityBoundConstant_pos q).le
  have hs : Tendsto (fun n => canonicalVelocityBoundConstant q *
      ((eLpNorm (fun x => ω n x - ν x) 1 volume).toReal +
        (eLpNorm (fun x => ω n x - ν x) (ENNReal.ofReal q) volume).toReal)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hc1.add hcq).const_mul (canonicalVelocityBoundConstant q)
  have hb (n : ℕ) :
      ‖velocityClass hq r (h1 n) (hqq n) - velocityClass hq r hν1 hνq‖ ≤
        (μ univ).toReal ^ (1 / 2 : ℝ) * (canonicalVelocityBoundConstant q *
          ((eLpNorm (fun x => ω n x - ν x) 1 volume).toReal +
            (eLpNorm (fun x => ω n x - ν x) (ENNReal.ofReal q) volume).toReal)) := by
    simp only [velocityClass, ← MemLp.toLp_sub, Lp.norm_toLp]
    apply eLpNorm_two_toReal_le_of_ae_bound
      (mul_nonneg hC (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
    exact Eventually.of_forall fun x => norm_canonicalVelocity_sub_le hq
      (h1 n) (hqq n) hν1 hνq x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  simpa only [mul_zero] using hs.const_mul ((μ univ).toReal ^ (1 / 2 : ℝ))

theorem initial_field_eq {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hs : ∀ x, x ∉ Metric.closedBall (0 : Plane) R → w₀ x = 0)
    {X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ k, RegularizedEuler.Conclusion w₀ h1 k R (X k)) :
    BoundedEulerFlow.field w₀ R X 0 = canonicalVelocity w₀ := by
  funext x
  rw [BoundedEulerTransport.field_eq_canonicalVelocity h1 hTop hs hX 0 ⟨le_rfl, zero_le_one⟩,
    BoundedEulerTransport.initial_vorticity h1 hTop hs hX]

/-- The SAME uniform-time velocity limit has the actual canonical initial
trace on each observation ball. No initial velocity trace is supplied. -/
theorem initial_ae_eq_on_ball {w₀ : ℕ → Plane → ℝ}
    (h1 : ∀ n, MemLp (w₀ n) 1 volume) (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
    {R : ℝ} (hs : ∀ n x, x ∉ Metric.closedBall (0 : Plane) R → w₀ n x = 0)
    {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
    {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
    (hconv : ∀ (r : ℝ) (hr : 0 < r), TendstoUniformly
      (fun n t => fieldClass (h1 n) (hTop n) (hs n) (hX n) r hr t)
      (fun t : Time => ((hu r hr).memLp t t.2).toLp (u t)) atTop)
    {q : ℝ} (hq : 2 < q) {ν : Plane → ℝ} (hν1 : MemLp ν 1 volume)
    (hνq : MemLp ν (ENNReal.ofReal q) volume)
    (hc1 : Tendsto (fun n => (eLpNorm (fun x => w₀ n x - ν x) 1 volume).toReal) atTop (𝓝 0))
    (hcq : Tendsto (fun n => (eLpNorm (fun x => w₀ n x - ν x) (ENNReal.ofReal q) volume).toReal)
      atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    u 0 =ᵐ[volume.restrict (Metric.ball (0 : Plane) r)] canonicalVelocity ν := by
  have hqq (n : ℕ) := BoundedEulerTransport.initial_memLp (hTop n) (hs n) (ENNReal.ofReal q)
  let t₀ : Time := ⟨0, le_rfl, zero_le_one⟩
  have hf : Tendsto (fun n => fieldClass (h1 n) (hTop n) (hs n) (hX n) r hr t₀) atTop
      (𝓝 (((hu r hr).memLp 0 t₀.2).toLp (u 0))) := (hconv r hr).tendsto_at t₀
  have heq (n : ℕ) : fieldClass (h1 n) (hTop n) (hs n) (hX n) r hr t₀ =
      velocityClass hq r (h1 n) (hqq n) := by
    apply MemLp.toLp_congr
    exact Eventually.of_forall fun x => congrFun (initial_field_eq (h1 n) (hTop n) (hs n) (hX n)) x
  have hc := tendsto_local_classes (r := r) hq h1 hqq hν1 hνq hc1 hcq
  have heqc : ((hu r hr).memLp 0 t₀.2).toLp (u 0) = velocityClass hq r hν1 hνq :=
    tendsto_nhds_unique hf (by simpa only [← heq] using hc)
  exact (MemLp.toLp_eq_toLp_iff _ _).mp heqc

/-- A countable cover by genuine observation balls gives the whole-plane
AE initial identity of the SAME velocity representative. -/
theorem initial_ae_eq {w₀ : ℕ → Plane → ℝ}
    (h1 : ∀ n, MemLp (w₀ n) 1 volume) (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
    {R : ℝ} (hs : ∀ n x, x ∉ Metric.closedBall (0 : Plane) R → w₀ n x = 0)
    {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
    {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
    (hconv : ∀ (r : ℝ) (hr : 0 < r), TendstoUniformly
      (fun n t => fieldClass (h1 n) (hTop n) (hs n) (hX n) r hr t)
      (fun t : Time => ((hu r hr).memLp t t.2).toLp (u t)) atTop)
    {q : ℝ} (hq : 2 < q) {ν : Plane → ℝ} (hν1 : MemLp ν 1 volume)
    (hνq : MemLp ν (ENNReal.ofReal q) volume)
    (hc1 : Tendsto (fun n => (eLpNorm (fun x => w₀ n x - ν x) 1 volume).toReal) atTop (𝓝 0))
    (hcq : Tendsto (fun n => (eLpNorm (fun x => w₀ n x - ν x) (ENNReal.ofReal q) volume).toReal)
      atTop (𝓝 0)) : u 0 =ᵐ[volume] canonicalVelocity ν := by
  have hlocal (n : ℕ) : ∀ᵐ x ∂(volume : Measure Plane),
      x ∈ Metric.ball (0 : Plane) ((n : ℝ) + 1) → u 0 x = canonicalVelocity ν x :=
    (ae_restrict_iff' measurableSet_ball).mp
      (initial_ae_eq_on_ball h1 hTop hs hX hu hconv hq hν1 hνq hc1 hcq (by positivity))
  filter_upwards [ae_all_iff.mpr hlocal] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  apply hx n
  rw [Metric.mem_ball, dist_zero_right]
  linarith

end EulerLean.Euler.CanonicalInitialVelocityTrace

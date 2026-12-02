import EulerLean.Euler.TransportConvergence

/-!
# Strong transport convergence from uniform inverse maps

The bounded-family construction supplies uniform convergence of actual inverse
maps on `[0,1] × ℂ`. This implies the literal uniform local convergence in measure
of (6.8): the exceptional sets are eventually empty, with one index for every
terminal time. For a fixed initial representative, the existing composition and
density theorem then proves uniform strong `L¹` and `L^q` transport convergence.

This is a bridge for a bounded family with genuinely uniform map convergence.
It does not prove the across-cutoff rough-flow compactness of source Lemma 6.4,
and it assumes neither Euler evolution nor an Euler momentum equation.
-/

namespace EulerLean.Euler.UniformInverseTransport

open MeasureTheory Set Filter Compactness
open scoped ENNReal Topology

/-- Uniform inverse-map convergence on the whole physical slab gives exactly
the local convergence-in-measure predicate, uniformly in terminal time. No
measurability assumption on the exceptional sets is needed: they are empty. -/
theorem uniformLocalInverseConvergence_of_tendstoUniformlyOn
    {F : ℕ → ℝ → Plane → Plane} {G : ℝ → Plane → Plane}
    (hconvergence : TendstoUniformlyOn (fun N (p : ℝ × Plane) ↦ F N p.1 p.2)
      (Function.uncurry G) atTop (Icc (0 : ℝ) 1 ×ˢ univ)) :
    UniformLocalInverseConvergence F G := by
  intro R _hR ε hε δ hδ
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconvergence) ε hε] with N hN
  intro t ht
  have hempty : {x | x ∈ Metric.ball (0 : Plane) R ∧ ε < ‖F N t x - G t x‖} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hgap : ‖F N t x - G t x‖ < ε := by
      simpa only [Function.uncurry_apply_pair, dist_eq_norm, norm_sub_rev] using
        hN (t, x) ⟨ht, mem_univ x⟩
    exact (not_lt_of_ge hgap.le) hx.2
  rw [hempty, measure_empty]
  exact ENNReal.ofReal_pos.mpr hδ

/-- The unchanged initial representative is a genuinely convergent sequence of
finite `Lp` classes, rather than a convergence assumption on transported data. -/
theorem initialLpConvergence_const
    {w₀ : Plane → ℝ} {p : ℝ≥0∞} {hp : 1 ≤ p} (hw₀ : MemLp w₀ p volume) :
    InitialLpConvergence (fun _ : ℕ ↦ w₀) w₀ p hp := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  refine ⟨fun _ ↦ hw₀, hw₀, ?_⟩
  exact tendsto_const_nhds

/-- Actual uniform inverse maps and the same fixed initial datum give both
uniform strong transport limits. The finite paths and their representation are
explicit; continuity of the two limit quotient paths is a conclusion. All a.e.
representation and displacement hypotheses retain their per-time quantifiers. -/
theorem uniformStrongLp_one_and_q_of_uniform_inverse_maps
    {q : ℝ} (hq : 1 < q) {w₀ : Plane → ℝ}
    (hw₁ : MemLp w₀ 1 volume) (hwq : MemLp w₀ (ENNReal.ofReal q) volume)
    {F : ℕ → ℝ → Plane → Plane} {G : ℝ → Plane → Plane}
    (hconvergence : TendstoUniformlyOn (fun N (p : ℝ × Plane) ↦ F N p.1 p.2)
      (Function.uncurry G) atTop (Icc (0 : ℝ) 1 ×ˢ univ))
    (hF : ∀ N t, t ∈ Icc (0 : ℝ) 1 → MeasurePreserving (F N t) volume volume)
    (hG : ∀ t, t ∈ Icc (0 : ℝ) 1 → MeasurePreserving (G t) volume volume)
    {U R : ℝ} (hU : 0 ≤ U) (hR : 0 < R)
    (hdisplacementF : ∀ N t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), ‖F N t x - x‖ ≤ U)
    (hdisplacementG : ∀ t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), ‖G t x - x‖ ≤ U)
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball 0 R → w₀ x = 0)
    {a : ℕ → ℝ → Plane → ℝ}
    (hrepresentation : ∀ N t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), a N t x = w₀ (F N t x))
    (ha₁ : ∀ N, StrongLpPath (a N) 1 le_rfl volume)
    (haq : ∀ N, StrongLpPath (a N) (ENNReal.ofReal q)
      (one_le_ofReal_of_one_lt hq) volume) :
    UniformStrongLpConvergence a (fun t ↦ w₀ ∘ G t) 1 le_rfl volume ∧
      UniformStrongLpConvergence a (fun t ↦ w₀ ∘ G t) (ENNReal.ofReal q)
        (one_le_ofReal_of_one_lt hq) volume := by
  exact uniformStrongLp_one_and_q_of_inverse_compositions hq
    (initialLpConvergence_const hw₁) (initialLpConvergence_const hwq)
    (uniformLocalInverseConvergence_of_tendstoUniformlyOn hconvergence)
    hF hG hU hR hdisplacementF hdisplacementG hsupport hrepresentation ha₁ haq

/-- In particular, literal inverse compositions of the one datum converge in
both strong path spaces to its literal composition with the limit inverse. -/
theorem uniformStrongLp_inverse_compositions
    {q : ℝ} (hq : 1 < q) {w₀ : Plane → ℝ}
    (hw₁ : MemLp w₀ 1 volume) (hwq : MemLp w₀ (ENNReal.ofReal q) volume)
    {F : ℕ → ℝ → Plane → Plane} {G : ℝ → Plane → Plane}
    (hconvergence : TendstoUniformlyOn (fun N (p : ℝ × Plane) ↦ F N p.1 p.2)
      (Function.uncurry G) atTop (Icc (0 : ℝ) 1 ×ˢ univ))
    (hF : ∀ N t, t ∈ Icc (0 : ℝ) 1 → MeasurePreserving (F N t) volume volume)
    (hG : ∀ t, t ∈ Icc (0 : ℝ) 1 → MeasurePreserving (G t) volume volume)
    {U R : ℝ} (hU : 0 ≤ U) (hR : 0 < R)
    (hdisplacementF : ∀ N t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), ‖F N t x - x‖ ≤ U)
    (hdisplacementG : ∀ t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), ‖G t x - x‖ ≤ U)
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball 0 R → w₀ x = 0)
    (ha₁ : ∀ N, StrongLpPath (fun t ↦ w₀ ∘ F N t) 1 le_rfl volume)
    (haq : ∀ N, StrongLpPath (fun t ↦ w₀ ∘ F N t) (ENNReal.ofReal q)
      (one_le_ofReal_of_one_lt hq) volume) :
    UniformStrongLpConvergence (fun N t ↦ w₀ ∘ F N t) (fun t ↦ w₀ ∘ G t)
        1 le_rfl volume ∧
      UniformStrongLpConvergence (fun N t ↦ w₀ ∘ F N t) (fun t ↦ w₀ ∘ G t)
        (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq) volume := by
  exact uniformStrongLp_one_and_q_of_uniform_inverse_maps hq hw₁ hwq hconvergence hF hG hU hR
    hdisplacementF hdisplacementG hsupport (fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl)
    ha₁ haq

end EulerLean.Euler.UniformInverseTransport

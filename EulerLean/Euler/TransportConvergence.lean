import EulerLean.Euler.CompositionConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Conditional strong transport convergence from actual inverse compositions

Source: the composition and approximation mechanism of Lemma 6.5, PDF pp. 66–67,
arXiv:2610.40553v1. The uniform inverse convergence in (6.8) is an explicit
hypothesis of this dependency theorem. Deriving it from the original compactness
hypotheses is the unproved rough-flow argument of Lemma 6.4. These results do not
assert the full manuscript Lemma 6.5 or Proposition 6.1.

One compact smooth function approximates the datum in both norms. Measure
preservation retains its approximation errors; one common index bound controls
the full time interval. Actual strong limit paths are constructed from uniform
limits of the supplied finite strong paths, with the common representative
`ω₀ ∘ G t` retained in both spaces.
-/

namespace EulerLean.Compactness

open MeasureTheory Measure Set Filter
open scoped ENNReal NNReal Topology

/-- Initial convergence of actual `Lp` classes implies convergence of their
genuinely finite representative-difference norms. -/
theorem InitialLpConvergence.tendsto_eLpNorm_sub_toReal
    {f : ℕ → Plane → ℝ} {g : Plane → ℝ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    (h : InitialLpConvergence f g p hp) :
    Tendsto (fun N ↦ (eLpNorm (f N - g) p volume).toReal) atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have ht := (h.tendsto.sub_const (h.limit_memLp.toLp g)).norm
  simp only [sub_self, norm_zero] at ht
  simpa only [← MemLp.toLp_sub, Lp.norm_toLp] using ht

/-- A common measurable essential support of the actual initial sequence passes
to its genuine strong `Lp` limit. No pointwise representative support is inferred. -/
theorem InitialLpConvergence.ae_zero_outside_of_common_support
    {f : ℕ → Plane → ℝ} {g : Plane → ℝ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    (h : InitialLpConvergence f g p hp) {S : Set Plane} (hS : MeasurableSet S)
    (hsupport : ∀ N, ∀ᵐ x ∂(volume : Measure Plane), x ∉ S → f N x = 0) :
    ∀ᵐ x ∂(volume : Measure Plane), x ∉ S → g x = 0 := by
  have hbound (N : ℕ) : (eLpNorm g p ((volume : Measure Plane).restrict Sᶜ)).toReal ≤
      (eLpNorm (f N - g) p volume).toReal := by
    have hzero : f N =ᵐ[(volume : Measure Plane).restrict Sᶜ] 0 :=
      (ae_restrict_iff' hS.compl).mpr (hsupport N)
    have heq : eLpNorm g p ((volume : Measure Plane).restrict Sᶜ) =
        eLpNorm (f N - g) p ((volume : Measure Plane).restrict Sᶜ) := by
      apply eLpNorm_congr_norm_ae
      filter_upwards [hzero] with x hx
      simp only [Pi.sub_apply, hx, Pi.zero_apply, zero_sub, norm_neg]
    rw [heq]
    exact ENNReal.toReal_mono ((h.sequence_memLp N).sub h.limit_memLp).eLpNorm_ne_top
      (eLpNorm_mono_measure (f N - g) Measure.restrict_le_self)
  have hzreal : (eLpNorm g p ((volume : Measure Plane).restrict Sᶜ)).toReal = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds h.tendsto_eLpNorm_sub_toReal hbound)
      ENNReal.toReal_nonneg
  have hnormzero : eLpNorm g p ((volume : Measure Plane).restrict Sᶜ) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hzreal).resolve_right (h.limit_memLp.restrict Sᶜ).eLpNorm_ne_top
  have hzero : g =ᵐ[(volume : Measure Plane).restrict Sᶜ] 0 :=
    (eLpNorm_eq_zero_iff (h.limit_memLp.restrict Sᶜ).aestronglyMeasurable
      ((zero_lt_one.trans_le hp).ne')).mp hnormzero
  exact (ae_restrict_iff' hS.compl).mp hzero

/-- Uniform convergence in genuine finite representative norms gives the actual
continuous limit path and uniform convergence in its `Lp` quotient norm. -/
theorem uniformStrongLpConvergence_of_uniform_norm
    {a : ℕ → ℝ → Plane → ℝ} {b : ℝ → Plane → ℝ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    (ha : ∀ N, Euler.StrongLpPath (a N) p hp volume)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (b t) p volume)
    (huniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      (eLpNorm (a N t - b t) p volume).toReal < ε) :
    UniformStrongLpConvergence a b p hp volume := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let A : ℕ → Icc (0 : ℝ) 1 → Lp ℝ p volume := fun N t ↦ ((ha N).memLp t t.2).toLp (a N t)
  let B : Icc (0 : ℝ) 1 → Lp ℝ p volume := fun t ↦ (hb t t.2).toLp (b t)
  have hlimit : TendstoUniformly A B atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [huniform ε hε] with N hN
    intro t
    change dist ((hb t t.2).toLp (b t)) (((ha N).memLp t t.2).toLp (a N t)) < ε
    rw [dist_comm, dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
    exact hN t t.2
  have hB : Continuous B := hlimit.continuous
    (Filter.Eventually.of_forall (fun N ↦ (ha N).continuous)).frequently
  let hpath : Euler.StrongLpPath b p hp volume := ⟨hb, hB⟩
  refine ⟨ha, hpath, ?_⟩
  intro ε hε
  filter_upwards [huniform ε hε] with N hN
  intro t ht
  rw [← MemLp.toLp_sub, Lp.norm_toLp]
  exact hN t ht

/-- The source's simultaneous uniform-in-time norm transfer uses one compact
smooth approximation in both `L¹` and `L^q`. Per-time a.e. representation and
displacement assumptions retain their correct exceptional-set quantifiers. -/
theorem uniform_transport_eLpNorm_one_and_q
    {q : ℝ} (hq : 1 < q) {f : ℕ → Plane → ℝ} {f₀ : Plane → ℝ}
    (h₁ : InitialLpConvergence f f₀ 1 le_rfl)
    (hqq : InitialLpConvergence f f₀ (ENNReal.ofReal q) (Euler.one_le_ofReal_of_one_lt hq))
    {F : ℕ → ℝ → Plane → Plane} {G : ℝ → Plane → Plane}
    (hconvergence : UniformLocalInverseConvergence F G)
    (hF : ∀ N t, t ∈ Icc (0 : ℝ) 1 → MeasurePreserving (F N t) volume volume)
    (hG : ∀ t, t ∈ Icc (0 : ℝ) 1 → MeasurePreserving (G t) volume volume)
    {U R : ℝ} (hU : 0 ≤ U) (hR : 0 < R)
    (hdisplacementF : ∀ N t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), ‖F N t x - x‖ ≤ U)
    (hdisplacementG : ∀ t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), ‖G t x - x‖ ≤ U)
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball 0 R → f₀ x = 0)
    {a : ℕ → ℝ → Plane → ℝ}
    (hrepresentation : ∀ N t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), a N t x = f N (F N t x)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      (eLpNorm (a N t - f₀ ∘ G t) 1 volume).toReal < ε ∧
      (eLpNorm (a N t - f₀ ∘ G t) (ENNReal.ofReal q) volume).toReal < ε := by
  intro ε hε
  obtain ⟨g, hgsmooth, hgcompact, hg₁, hgq⟩ := Euler.exists_smooth_compact_approx_one_and_q
    hq.le hR hqq.limit_memLp hsupport (div_pos hε (by norm_num : (0 : ℝ) < 8))
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgcompact hgsmooth (by simp)
  have hcomp₁ := Euler.uniform_composition_eLpNorm_toReal hconvergence hF hG hU hdisplacementF
    hdisplacementG hK hgcompact (r := 1) (by norm_num) (ε / 4) (by positivity)
  have hcompq := Euler.uniform_composition_eLpNorm_toReal hconvergence hF hG hU hdisplacementF
    hdisplacementG hK hgcompact (r := q) (by linarith) (ε / 4) (by positivity)
  have hinit₁ := h₁.tendsto_eLpNorm_sub_toReal.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))
  have hinitq := hqq.tendsto_eLpNorm_sub_toReal.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))
  have hmg₁ : MemLp g 1 volume := hgsmooth.continuous.memLp_of_hasCompactSupport hgcompact
  have hmgq : MemLp g (ENNReal.ofReal q) volume := hgsmooth.continuous.memLp_of_hasCompactSupport hgcompact
  filter_upwards [hinit₁, hinitq, hcomp₁, hcompq] with N hN₁ hNq hC₁ hCq
  intro t ht
  have heq : (a N t - f₀ ∘ G t) =ᵐ[volume] ((f N ∘ F N t) - f₀ ∘ G t) := by
    filter_upwards [hrepresentation N t ht] with x hx
    change a N t x - f₀ (G t x) = f N (F N t x) - f₀ (G t x)
    rw [hx]
  have hbound₁ := Euler.composition_norm_transfer le_rfl (hF N t ht) (hG t ht)
    (h₁.sequence_memLp N) h₁.limit_memLp hmg₁
  have hboundq := Euler.composition_norm_transfer (Euler.one_le_ofReal_of_one_lt hq)
    (hF N t ht) (hG t ht) (hqq.sequence_memLp N) hqq.limit_memLp hmgq
  have hc₁ : (eLpNorm ((g ∘ F N t) - (g ∘ G t)) 1 volume).toReal < ε / 4 := by
    simpa only [ENNReal.ofReal_one, Function.comp_def, Pi.sub_def] using hC₁ t ht
  have hcq : (eLpNorm ((g ∘ F N t) - (g ∘ G t)) (ENNReal.ofReal q) volume).toReal < ε / 4 := hCq t ht
  constructor
  · rw [eLpNorm_congr_ae heq]
    exact hbound₁.trans_lt (by linarith)
  · rw [eLpNorm_congr_ae heq]
    exact hboundq.trans_lt (by linarith)

/-- Conditional on the genuine uniform inverse convergence, the finite actual
strong paths converge in both `C_t L¹` and `C_t L^q` to the same representative
`f₀ ∘ G t`. Continuity of that representative's two quotient paths is proved by
uniform limits rather than assumed. -/
theorem uniformStrongLp_one_and_q_of_inverse_compositions
    {q : ℝ} (hq : 1 < q) {f : ℕ → Plane → ℝ} {f₀ : Plane → ℝ}
    (h₁ : InitialLpConvergence f f₀ 1 le_rfl)
    (hqq : InitialLpConvergence f f₀ (ENNReal.ofReal q) (Euler.one_le_ofReal_of_one_lt hq))
    {F : ℕ → ℝ → Plane → Plane} {G : ℝ → Plane → Plane}
    (hconvergence : UniformLocalInverseConvergence F G)
    (hF : ∀ N t, t ∈ Icc (0 : ℝ) 1 → MeasurePreserving (F N t) volume volume)
    (hG : ∀ t, t ∈ Icc (0 : ℝ) 1 → MeasurePreserving (G t) volume volume)
    {U R : ℝ} (hU : 0 ≤ U) (hR : 0 < R)
    (hdisplacementF : ∀ N t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), ‖F N t x - x‖ ≤ U)
    (hdisplacementG : ∀ t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), ‖G t x - x‖ ≤ U)
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball 0 R → f₀ x = 0)
    {a : ℕ → ℝ → Plane → ℝ}
    (hrepresentation : ∀ N t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), a N t x = f N (F N t x))
    (ha₁ : ∀ N, Euler.StrongLpPath (a N) 1 le_rfl volume)
    (haq : ∀ N, Euler.StrongLpPath (a N) (ENNReal.ofReal q)
      (Euler.one_le_ofReal_of_one_lt hq) volume) :
    UniformStrongLpConvergence a (fun t ↦ f₀ ∘ G t) 1 le_rfl volume ∧
      UniformStrongLpConvergence a (fun t ↦ f₀ ∘ G t) (ENNReal.ofReal q)
        (Euler.one_le_ofReal_of_one_lt hq) volume := by
  have huniform := uniform_transport_eLpNorm_one_and_q hq h₁ hqq hconvergence hF hG hU hR
    hdisplacementF hdisplacementG hsupport hrepresentation
  constructor
  · apply uniformStrongLpConvergence_of_uniform_norm ha₁
      (fun t ht ↦ h₁.limit_memLp.comp_measurePreserving (hG t ht))
    intro ε hε
    filter_upwards [huniform ε hε] with N hN
    exact fun t ht ↦ (hN t ht).1
  · apply uniformStrongLpConvergence_of_uniform_norm haq
      (fun t ht ↦ hqq.limit_memLp.comp_measurePreserving (hG t ht))
    intro ε hε
    filter_upwards [huniform ε hε] with N hN
    exact fun t ht ↦ (hN t ht).2

/-- A source-facing conditional wrapper for actual finite Euler evolutions.
Their inverse measure preservation, inverse displacement, exact representation,
initial support inheritance, and finite strong paths are derived from the given
objects. The rough limit RLF and its uniform inverse convergence remain explicit
dependencies of Lemma 6.4, not conclusions assumed inside a new structure. -/
theorem uniformStrongLp_of_evolutions_and_limit_flow
    {q : ℝ} (hq : 1 < q) {f : ℕ → Plane → ℝ} {f₀ : Plane → ℝ}
    (e : (N : ℕ) → Euler.LagrangianEulerEvolution q hq (f N))
    (h₁ : InitialLpConvergence f f₀ 1 le_rfl)
    (hqq : InitialLpConvergence f f₀ (ENNReal.ofReal q) (Euler.one_le_ofReal_of_one_lt hq))
    {v Y G : ℝ → Plane → Plane} (hlimit : Flow.IsInvertibleRegularLagrangianFlow v Y G)
    (hconvergence : UniformLocalInverseConvergence (fun N ↦ (e N).inverseFlow) G)
    {U R : ℝ} (hU : 0 ≤ U) (hR : 0 < R)
    (hspeed : ∀ N, ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖(e N).velocity z.1 z.2‖ ≤ U)
    (hlimit_speed : ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖v z.1 z.2‖ ≤ U)
    (hsupport : ∀ N, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball 0 R → f N x = 0) :
    UniformStrongLpConvergence (fun N ↦ (e N).vorticity) (fun t ↦ f₀ ∘ G t) 1 le_rfl volume ∧
      UniformStrongLpConvergence (fun N ↦ (e N).vorticity) (fun t ↦ f₀ ∘ G t) (ENNReal.ofReal q)
        (Euler.one_le_ofReal_of_one_lt hq) volume := by
  have hF : ∀ N t, t ∈ Icc (0 : ℝ) 1 → MeasurePreserving ((e N).inverseFlow t) volume volume :=
    fun N t ht ↦ ((e N).regularLagrangianFlow.inverse_at t ht).inverse_measurePreserving
  have hG : ∀ t, t ∈ Icc (0 : ℝ) 1 → MeasurePreserving (G t) volume volume :=
    fun t ht ↦ (hlimit.inverse_at t ht).inverse_measurePreserving
  have hdispF : ∀ N t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), ‖(e N).inverseFlow t x - x‖ ≤ U := by
    intro N t ht
    have hs := hspeed N
    rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at hs
    filter_upwards [(e N).regularLagrangianFlow.inverse_displacement_of_spacetime_ae_bound hU hs t ht]
      with x hx
    exact hx.trans (by nlinarith [ht.2])
  have hdispG : ∀ t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), ‖G t x - x‖ ≤ U := by
    intro t ht
    rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at hlimit_speed
    filter_upwards [hlimit.inverse_displacement_of_spacetime_ae_bound hU hlimit_speed t ht] with x hx
    exact hx.trans (by nlinarith [ht.2])
  have hrepr : ∀ N t, t ∈ Icc (0 : ℝ) 1 → ∀ᵐ x ∂(volume : Measure Plane),
      (e N).vorticity t x = f N ((e N).inverseFlow t x) := by
    intro N t ht
    exact (((e N).regularLagrangianFlow.inverse_at t ht).transport_iff _ _).mp
      ((e N).exactTransport t ht)
  exact uniformStrongLp_one_and_q_of_inverse_compositions hq h₁ hqq hconvergence hF hG hU hR
    hdispF hdispG (h₁.ae_zero_outside_of_common_support Metric.isOpen_ball.measurableSet hsupport)
    hrepr (fun N ↦ (e N).vorticity_l1) (fun N ↦ (e N).vorticity_lp)

end EulerLean.Compactness

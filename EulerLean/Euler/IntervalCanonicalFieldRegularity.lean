import EulerLean.Euler.CanonicalJointContinuity
import EulerLean.Euler.CanonicalTrajectory

/-!
# Actual canonical-field regularity on an arbitrary physical interval

The actual vorticity representatives have continuous L1 and L3 classes
on the ORIGINAL closed interval [0,T], and uniform finite L1/L-infinity
norm bounds. Genuine singular-convolution stability supplies uniform
spatial convergence in time; the existing Osgood estimate supplies spatial
continuity and the actual modulus. No field continuity, flow regularity,
ODE, Euler equation or velocity approximation is assumed.

The qualitative speed and Osgood constants may depend on the finite
vorticity bound. They supply the qualitative field inputs of the source
concentration theorem, whose quantitative constants precede those inputs.
No unit-strength PDE identity or physical time is rescaled here.
-/

noncomputable section
namespace EulerLean.Euler.IntervalCanonicalFieldRegularity

open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Actual continuous Lp classes give the finite real norm convergence of
these SAME representative differences on any topological parameter space. -/
theorem tendsto_norm_sub {α : Type*} [TopologicalSpace α]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ω : α → Plane → ℝ}
    (hω : ∀ t, MemLp (ω t) p volume)
    (hc : by
      let : Fact (1 ≤ p) := ⟨hp⟩
      exact Continuous (fun t => (hω t).toLp (ω t))) (t : α) :
    Tendsto (fun s => (eLpNorm (fun x => ω s x - ω t x) p volume).toReal)
      (𝓝 t) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have h := ((hc.tendsto t).sub_const ((hω t).toLp (ω t))).norm
  simp only [sub_self, norm_zero] at h
  simpa only [← MemLp.toLp_sub, Lp.norm_toLp, Pi.sub_def] using h

/-- The existing genuine canonical stability theorem applies to the
actual continuous classes without a unit-time path structure. -/
theorem tendstoUniformly_of_continuous_classes {α : Type*} [TopologicalSpace α]
    {ω : α → Plane → ℝ} (h1 : ∀ t, MemLp (ω t) 1 volume)
    (h3 : ∀ t, MemLp (ω t) 3 volume)
    (hc1 : Continuous (fun t => (h1 t).toLp (ω t)))
    (hc3 : by
      let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
      exact Continuous (fun t => (h3 t).toLp (ω t))) (t : α) :
    TendstoUniformly (fun s => canonicalVelocity (ω s)) (canonicalVelocity (ω t)) (𝓝 t) := by
  let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  apply tendstoUniformly_canonicalVelocity_of_strong_vorticity (q := 3) (by norm_num)
    h1 (fun s => by simpa using h3 s) (h1 t) (by simpa using h3 t)
    (tendsto_norm_sub le_rfl h1 hc1 t)
  simpa using tendsto_norm_sub (by norm_num : (1 : ℝ≥0∞) ≤ 3) h3 hc3 t

/-- Actual joint continuity, including every endpoint of any closed-time
parameter space, follows from the SAME L1/L3 classes and per-time L∞. -/
theorem continuous_joint {α : Type*} [TopologicalSpace α]
    {ω : α → Plane → ℝ} (h1 : ∀ t, MemLp (ω t) 1 volume)
    (h3 : ∀ t, MemLp (ω t) 3 volume)
    (hc1 : Continuous (fun t => (h1 t).toLp (ω t)))
    (hc3 : by
      let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
      exact Continuous (fun t => (h3 t).toLp (ω t)))
    (hTop : ∀ t, MemLp (ω t) ⊤ volume) :
    Continuous (fun p : α × Plane => canonicalVelocity (ω p.1) p.2) := by
  let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := (Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_of_continuous_classes h1 h3 hc1 hc3 p.1)) (ε / 2) (half_pos hε)
  have ht' := (continuous_fst.tendsto p).eventually ht
  have hx : Tendsto (fun q : α × Plane => canonicalVelocity (ω p.1) q.2)
      (𝓝 p) (𝓝 (canonicalVelocity (ω p.1) p.2)) :=
    (continuous_canonicalVelocity_of_memLp_one_top (h1 p.1) (hTop p.1)).continuousAt.tendsto.comp
      (continuous_snd.tendsto p)
  filter_upwards [ht', (Metric.tendsto_nhds.mp hx) (ε / 2) (half_pos hε)] with q hqt hqx
  apply (dist_triangle _ (canonicalVelocity (ω p.1) q.2) _).trans_lt
  have hqtime : dist (canonicalVelocity (ω q.1) q.2) (canonicalVelocity (ω p.1) q.2) < ε / 2 := by
    rw [dist_comm]
    exact hqt q.2
  linarith only [hqtime, hqx]

/-- Real Lp continuity on the original Icc(0,T) gives genuine canonical
joint continuity on the ambient slab, with no normalization of density. -/
theorem continuousOn_spacetime {T : ℝ} {ω : ℝ → Plane → ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 1 volume)
    (h3 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 3 volume)
    (hc1 : Continuous (fun t : Icc (0 : ℝ) T => (h1 t t.property).toLp (ω t)))
    (hc3 : by
      let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
      exact Continuous (fun t : Icc (0 : ℝ) T => (h3 t t.property).toLp (ω t)))
    (hTop : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) ⊤ volume) :
    ContinuousOn (fun p : ℝ × Plane => canonicalVelocity (ω p.1) p.2)
      (Icc (0 : ℝ) T ×ˢ univ) := by
  let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hc := continuous_joint (ω := fun t : Icc (0 : ℝ) T => ω t)
    (fun t => h1 t t.property) (fun t => h3 t t.property) hc1 hc3 (fun t => hTop t t.property)
  exact hc.comp (show Continuous (fun p : Icc (0 : ℝ) T ×ˢ (univ : Set Plane) =>
    ((⟨p.1.1, p.2.1⟩ : Icc (0 : ℝ) T), p.1.2)) by fun_prop)

/-- Uniform physical bounds and ALL observation-scale moduli follow from
actual finite vorticity norms. The constants are explicit and finite. -/
theorem field_bounds {T M : ℝ} (hT : 0 ≤ T) {ω : ℝ → Plane → ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 1 volume)
    (hTop : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) ⊤ volume)
    (hM : ∀ t ∈ Icc (0 : ℝ) T,
      (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M) :
    0 ≤ (2 * Real.pi + 1) * M ∧ 0 ≤ (28 * Real.pi + 8) * M ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖canonicalVelocity (ω t) x‖ ≤ (2 * Real.pi + 1) * M) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
        ‖canonicalVelocity (ω t) x - canonicalVelocity (ω t) y‖ ≤
          ((28 * Real.pi + 8) * M) * Osgood.osgoodModulus A ‖x - y‖ := by
  have hM0 : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
    (hM 0 ⟨le_rfl, hT⟩)
  refine ⟨by positivity, by positivity,
    fun t ht x => norm_canonicalVelocity_le_uniform_one_top (h1 t ht) (hTop t ht) (hM t ht) x, ?_⟩
  intro A hA t ht x y hxy
  exact Osgood.canonicalVelocity_sub_le_osgood (h1 t ht) (hTop t ht) (hM t ht) hA x y hxy

/-- All qualitative physical-field inputs in the source concentration
pipeline are DERIVED, with Ao=1+2UT. Their finite constants may depend on
M; they are not quantitative concentration constants. -/
theorem source_field_inputs {T M : ℝ} (hT : 0 ≤ T) {ω : ℝ → Plane → ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 1 volume)
    (h3 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 3 volume)
    (hc1 : Continuous (fun t : Icc (0 : ℝ) T => (h1 t t.property).toLp (ω t)))
    (hc3 : by
      let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
      exact Continuous (fun t : Icc (0 : ℝ) T => (h3 t t.property).toLp (ω t)))
    (hTop : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) ⊤ volume)
    (hM : ∀ t ∈ Icc (0 : ℝ) T,
      (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M) :
    ContinuousOn (fun p : ℝ × Plane => canonicalVelocity (ω p.1) p.2)
      (Icc (0 : ℝ) T ×ˢ univ) ∧
      ∃ U ≥ 0, ∃ Ao > 0, ∃ Co ≥ 0, 1 + 2 * U * T = Ao ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖canonicalVelocity (ω t) x‖ ≤ U) ∧
        ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ Ao →
          ‖canonicalVelocity (ω t) x - canonicalVelocity (ω t) y‖ ≤
            Co * Osgood.osgoodModulus Ao ‖x - y‖ := by
  let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hb := field_bounds hT h1 hTop hM
  let U := (2 * Real.pi + 1) * M
  let Ao := 1 + 2 * U * T
  let Co := (28 * Real.pi + 8) * M
  have hAo1 : 1 ≤ Ao := by dsimp only [Ao]; nlinarith only [mul_nonneg hb.1 hT]
  refine ⟨continuousOn_spacetime h1 h3 hc1 hc3 hTop,
    U, hb.1, Ao, zero_lt_one.trans_le hAo1, Co, hb.2.1, rfl, hb.2.2.1, ?_⟩
  exact hb.2.2.2 Ao hAo1

end EulerLean.Euler.IntervalCanonicalFieldRegularity

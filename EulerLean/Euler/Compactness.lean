import EulerLean.Euler.Definition
import EulerLean.Euler.Invariants
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# The Section 6.1 compactness specification

Source: arXiv:2610.40553v1, Proposition 6.1 and Lemmas 6.3–6.5, pp. 63–67.

This module defines actual strong uniform-in-time `Lp` convergence and the precise
uniform-terminal-time local convergence in measure in (6.8). `Proposition61Target`
is a proposition to be proved, not a compactness theorem or an existence postulate.
Its hypotheses are finite Euler evolutions with bounded initial vorticity, (6.1),
and one fixed test/time/gap condition (6.2). The source choice `q = max(p,3)` is kept.

The velocity/Sobolev/pressure estimates (6.3), the compactness argument of Lemma 6.3,
the rough Sobolev-flow existence and logarithmic stability proof of Lemma 6.4, and
the composition argument of Lemma 6.5 still have to be proved. They are not fields
in the finite-data hypotheses. Pressure estimates require a canonical Riesz-pressure
choice, not a global `L³` assertion about an arbitrary stored pressure representative.
No Lipschitz replacement of the rough drift is used.
The source-equivalence bridges documented in `Definition.lean` also remain open.
-/

namespace EulerLean.Compactness

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The same two branches as in Proposition 6.1. -/
inductive Branch where
  | quiet
  | trig
  deriving DecidableEq

/-- Strong `Lp` convergence of a sequence of specified initial representatives. -/
structure InitialLpConvergence (f : ℕ → ℂ → ℝ) (g : ℂ → ℝ)
    (r : ℝ≥0∞) (hr : 1 ≤ r) : Prop where
  sequence_memLp : ∀ N : ℕ, MemLp (f N) r volume
  limit_memLp : MemLp g r volume
  tendsto : by
    letI : Fact (1 ≤ r) := ⟨hr⟩
    exact Tendsto (fun N ↦ (sequence_memLp N).toLp (f N)) atTop (𝓝 (limit_memLp.toLp g))

/-- Actual convergence in `C([0,1]; Lʳ)`, using the norm of the difference of the
`Lp` classes of the given representatives and one index bound for all physical times. -/
structure UniformStrongLpConvergence {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → ℝ → ℂ → E) (g : ℝ → ℂ → E)
    (r : ℝ≥0∞) (hr : 1 ≤ r) (μ : Measure ℂ) : Prop where
  sequence_path : ∀ N : ℕ, Euler.StrongLpPath (f N) r hr μ
  limit_path : Euler.StrongLpPath g r hr μ
  uniform : by
    letI : Fact (1 ≤ r) := ⟨hr⟩
    exact ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      ‖((sequence_path N).memLp t ht).toLp (f N t) -
        (limit_path.memLp t ht).toLp (g t)‖ < ε

/-- Uniform strong local `L²` convergence, on every positive-radius ball. -/
def UniformStrongLocalL2Convergence (u : ℕ → ℝ → ℂ → ℂ) (v : ℝ → ℂ → ℂ) : Prop :=
  ∀ R : ℝ, 0 < R → UniformStrongLpConvergence u v 2 (by norm_num)
    ((volume : Measure ℂ).restrict (Metric.ball 0 R))

/-- Equation (6.8): local convergence in measure uniform over all terminal times.

For each radius and displacement threshold, the measures of the exceptional sets
become arbitrarily small with a single index bound valid for every `t ∈ [0,1]`.
This is not merely convergence for each fixed terminal time.
-/
def UniformLocalInverseConvergence (F : ℕ → ℝ → ℂ → ℂ) (G : ℝ → ℂ → ℂ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ N in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      (volume : Measure ℂ) {x | x ∈ Metric.ball 0 R ∧ ε < ‖F N t x - G t x‖} <
        ENNReal.ofReal δ

/-- The epsilon definition of strong time convergence gives mathlib's actual
uniform convergence of the quotient-valued `Lp` paths. -/
theorem UniformStrongLpConvergence.tendstoUniformly
    {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → ℝ → ℂ → E} {g : ℝ → ℂ → E}
    {r : ℝ≥0∞} {hr : 1 ≤ r} {μ : Measure ℂ}
    (h : UniformStrongLpConvergence f g r hr μ) : by
    letI : Fact (1 ≤ r) := ⟨hr⟩
    exact TendstoUniformly
      (fun N (t : Icc (0 : ℝ) 1) ↦ ((h.sequence_path N).memLp t t.2).toLp (f N t))
      (fun t : Icc (0 : ℝ) 1 ↦ (h.limit_path.memLp t t.2).toLp (g t)) atTop := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [h.uniform ε hε] with N hN
  intro t
  rw [dist_comm, dist_eq_norm]
  exact hN t t.2

/-- Passing to a subsequence preserves the uniform terminal-time estimate. -/
theorem UniformLocalInverseConvergence.subsequence
    {F : ℕ → ℝ → ℂ → ℂ} {G : ℝ → ℂ → ℂ}
    (h : UniformLocalInverseConvergence F G) {s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) :
    UniformLocalInverseConvergence (fun N ↦ F (s N)) G := by
  intro R hR ε hε δ hδ
  exact hs.eventually (h R hR ε hε δ hδ)

/-- The actual finite-data assumptions (6.1)–(6.2), without the compactness
conclusion or the analytical lemmas that still have to be proved.

Each bounded-vorticity datum may have its own `L∞` bound; no bound uniform in `N`
is imposed in `L∞`. Both branches converge strongly to the same datum in both
`L¹` and `Lᵠ`, and the same test `φ`, gap `γ`, and times `times N` compare them.
-/
structure FiniteInstabilityHypotheses (q : ℝ) (hq : 1 < q)
    (data : Branch → ℕ → ℂ → ℝ)
    (e : (κ : Branch) → (N : ℕ) → Euler.LagrangianEulerEvolution q hq (data κ N))
    (ω₀ φ : ℂ → ℝ) (t₀ γ : ℝ) (times : ℕ → ℝ) : Prop where
  q_ge_three : 3 ≤ q
  bounded_data : ∀ κ N, MemLp (data κ N) ⊤ volume
  common_support : ∃ R₀ : ℝ, 0 < R₀ ∧
    ∀ κ N, tsupport (data κ N) ⊆ Metric.closedBall (0 : ℂ) R₀
  initial_bounds : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ κ N,
    eLpNorm (data κ N) 1 volume + eLpNorm (data κ N) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal M₀
  initial_l1 : ∀ κ, InitialLpConvergence (data κ) ω₀ 1 le_rfl
  initial_lq : ∀ κ, InitialLpConvergence (data κ) ω₀ (ENNReal.ofReal q)
    (Euler.one_le_ofReal_of_one_lt hq)
  test_smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  test_compact : HasCompactSupport φ
  time_positive : 0 < t₀
  gap_positive : 0 < γ
  times_bounds : ∀ N, times N ∈ Icc t₀ 1
  gap_integrable : ∀ N, Integrable (fun x : ℂ ↦ φ x *
    ((e Branch.trig N).vorticity (times N) x - (e Branch.quiet N).vorticity (times N) x)) volume
  gap : ∀ N, γ ≤ ∫ x : ℂ, φ x *
    ((e Branch.trig N).vorticity (times N) x - (e Branch.quiet N).vorticity (times N) x)

/-- Initial bounded vorticity really gives bounded vorticity at every time for
each finite evolution, by the already proved exact-transport change of variables. -/
theorem FiniteInstabilityHypotheses.vorticity_memLp_top
    {q : ℝ} {hq : 1 < q} {data : Branch → ℕ → ℂ → ℝ}
    {e : (κ : Branch) → (N : ℕ) → Euler.LagrangianEulerEvolution q hq (data κ N)}
    {ω₀ φ : ℂ → ℝ} {t₀ γ : ℝ} {times : ℕ → ℝ}
    (h : FiniteInstabilityHypotheses q hq data e ω₀ φ t₀ γ times)
    (κ : Branch) (N : ℕ) :
    ∀ t ∈ Icc (0 : ℝ) 1, MemLp ((e κ N).vorticity t) ⊤ volume := by
  intro t ht
  exact (Invariants.memLp_iff_at_every_time (e κ N).regularLagrangianFlow
    (e κ N).exactTransport ⊤ t ht).mpr (h.bounded_data κ N)

/-- The conclusion to be established by Proposition 6.1 and Lemmas 6.3–6.5.
One subsequence is shared by the two branches, and the original fixed observable
and gap are retained at a limiting time in the original interval `[t₀,1]`. -/
def CompactnessConclusion (q : ℝ) (hq : 1 < q)
    (data : Branch → ℕ → ℂ → ℝ)
    (e : (κ : Branch) → (N : ℕ) → Euler.LagrangianEulerEvolution q hq (data κ N))
    (ω₀ φ : ℂ → ℝ) (t₀ γ : ℝ) (times : ℕ → ℝ) : Prop :=
  ∃ s : ℕ → ℕ, StrictMono s ∧
    ∃ limit : Branch → Euler.LagrangianEulerEvolution q hq ω₀,
      (∀ κ, Euler.Theorem12EvolutionConclusions (limit κ)) ∧
      (∀ κ, UniformStrongLpConvergence (fun N ↦ (e κ (s N)).vorticity)
        (limit κ).vorticity 1 le_rfl volume) ∧
      (∀ κ, UniformStrongLpConvergence (fun N ↦ (e κ (s N)).vorticity)
        (limit κ).vorticity (ENNReal.ofReal q) (Euler.one_le_ofReal_of_one_lt hq) volume) ∧
      (∀ κ, UniformStrongLocalL2Convergence (fun N ↦ (e κ (s N)).velocity)
        (limit κ).velocity) ∧
      (∀ κ, UniformLocalInverseConvergence (fun N ↦ (e κ (s N)).inverseFlow)
        (limit κ).inverseFlow) ∧
      ∃ tStar ∈ Icc t₀ 1,
        Tendsto (fun N ↦ times (s N)) atTop (𝓝 tStar) ∧
        Integrable (fun x : ℂ ↦ φ x *
          ((limit Branch.trig).vorticity tStar x - (limit Branch.quiet).vorticity tStar x)) volume ∧
        γ ≤ ∫ x : ℂ, φ x *
          ((limit Branch.trig).vorticity tStar x - (limit Branch.quiet).vorticity tStar x)

/-- The Section 6.1 criterion as a proposition to be proved. No theorem asserting
this proposition is supplied. The source parameter `q = max(p,3)` is explicit. -/
def Proposition61Target : Prop :=
  ∀ p : ℝ, ∀ _hp : 1 < p,
    let q := max p 3
    let hq : 1 < q := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) (le_max_right p 3)
    ∀ data : Branch → ℕ → ℂ → ℝ,
    ∀ e : (κ : Branch) → (N : ℕ) → Euler.LagrangianEulerEvolution q hq (data κ N),
    ∀ ω₀ φ : ℂ → ℝ, ∀ t₀ γ : ℝ, ∀ times : ℕ → ℝ,
      FiniteInstabilityHypotheses q hq data e ω₀ φ t₀ γ times →
        CompactnessConclusion q hq data e ω₀ φ t₀ γ times

end EulerLean.Compactness

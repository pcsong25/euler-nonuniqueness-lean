import EulerLean.Foundation.Plane
import EulerLean.Euler.Flow
import EulerLean.Euler.WeakEquation
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Definition 1.1 and the target statement of Theorem 1.2

Source: arXiv:2610.40553v1, p. 3, Definition 1.1 and Theorem 1.2; the explicit
renormalized identity is in Section 6.1, p. 67.

This file specifies mathematical requirements. It proves no existence or nonuniqueness
theorem. In particular, `Theorem12Target` is a proposition to be proved, not a theorem.
The actual vorticity representative is shared by the two strong `Lp` paths, by the
Biot–Savart convolution, and by exact transport. The velocity representative is shared
by the convolution, the trajectory ODE, and the distributional momentum equation.

The tested-integrability redundancy bridge is proved in `WeakIntegrability.lean`.
`PlaneMeasure.lean` identifies complex volume with real planar Lebesgue measure.
`Incompressibility.lean` proves that canonical velocity and the existing momentum
conditions imply distributional incompressibility. The explicit p.67 class is encoded here.
`FlowWeakTransport`, `RenormalizationExtension` and `BoundedRenormalization` prove its
actual initial-boundary identities, arbitrary constant offsets and all continuous bounded
renormalizations for the construction data (initial L¹/Lq, q>2, finite essential support).
No Euler/flow existence or general small-exponent equivalence follows from these interfaces.
-/

namespace EulerLean.Euler

open MeasureTheory Set
open scoped ENNReal

/-- Strong continuity on the full closed time interval of the `Lp` classes of one
specified representative. The exponent hypothesis supplies the usual norm topology. -/
structure StrongLpPath {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → ℂ → E) (r : ℝ≥0∞) (hr : 1 ≤ r) (μ : Measure ℂ) : Prop where
  memLp : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (f t) r μ
  continuous : by
    letI : Fact (1 ≤ r) := ⟨hr⟩
    exact Continuous (fun t : Icc (0 : ℝ) 1 ↦ (memLp t t.2).toLp (f t))

/-- The real exponent in Definition 1.1 gives a genuine finite Banach-space exponent. -/
theorem one_le_ofReal_of_one_lt {p : ℝ} (hp : 1 < p) : 1 ≤ ENNReal.ofReal p := by
  calc
    1 = ENNReal.ofReal 1 := by simp
    _ ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hp.le

/-- The actual normalized Biot–Savart convolution, with its a.e. integrability
obligation recorded before equality with a velocity representative. -/
def IsCanonicalVelocity (ω : ℝ → ℂ → ℝ) (u : ℝ → ℂ → ℂ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure ℂ),
    Integrable (fun y : ℂ ↦ ω t y • kernel (x - y)) volume ∧
      u t x = ∫ y : ℂ, ω t y • kernel (x - y)

/-- A real Lagrangian Euler evolution from one specified initial datum.

The fields package actual continuity, convolution, transport, flow, and weak-equation
conditions. The same representatives are jointly a.e. measurable on the physical slab.
Producing an inhabitant requires proving every listed condition. Equivalence with the
paper's Definition 1.1 still requires the bridges listed in the module documentation;
in particular `weakEuler` explicitly includes distributional incompressibility.
-/
structure LagrangianEulerEvolution (p : ℝ) (hp : 1 < p) (ω₀ : ℂ → ℝ) where
  vorticity : ℝ → ℂ → ℝ
  velocity : ℝ → ℂ → ℂ
  pressure : ℝ → ℂ → ℝ
  flow : ℝ → ℂ → ℂ
  inverseFlow : ℝ → ℂ → ℂ
  vorticity_measurable : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ vorticity z.1 z.2)
    WeakEquation.spacetimeVolume
  velocity_measurable : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ velocity z.1 z.2)
    WeakEquation.spacetimeVolume
  vorticity_l1 : StrongLpPath vorticity 1 le_rfl volume
  vorticity_lp : StrongLpPath vorticity (ENNReal.ofReal p)
    (one_le_ofReal_of_one_lt hp) volume
  canonical : IsCanonicalVelocity vorticity velocity
  regularLagrangianFlow : Flow.IsInvertibleRegularLagrangianFlow velocity flow inverseFlow
  exactTransport : Flow.ExactTransport vorticity ω₀ flow
  initialVorticity : vorticity 0 =ᵐ[volume] ω₀
  weakEuler : WeakEquation.IsWeakEuler velocity pressure

/-- Strong local `L²` continuity of the same velocity representative, measured on
every positive-radius ball centered at the origin. These balls exhaust the plane. -/
def StrongLocalL2Path (u : ℝ → ℂ → ℂ) : Prop :=
  ∀ R : ℝ, 0 < R →
    StrongLpPath u 2 (by norm_num) ((volume : Measure ℂ).restrict (Metric.ball 0 R))

/-- All initially finite vorticity norms, including the essential supremum norm,
are conserved at every physical time. The range `r ≥ 1` is the range of norms. -/
def ConservesInitiallyFiniteNorms (ω : ℝ → ℂ → ℝ) (ω₀ : ℂ → ℝ) : Prop :=
  ∀ r : ℝ≥0∞, 1 ≤ r → eLpNorm ω₀ r volume < ⊤ →
    ∀ t ∈ Icc (0 : ℝ) 1, eLpNorm (ω t) r volume = eLpNorm ω₀ r volume

/-- Every absolutely integrable Casimir of the initial datum remains absolutely
integrable and retains its integral at every physical time. -/
def ConservesCasimirs (ω : ℝ → ℂ → ℝ) (ω₀ : ℂ → ℝ) : Prop :=
  ∀ B : ℝ → ℝ, Integrable (fun x ↦ B (ω₀ x)) volume →
    ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun x ↦ B (ω t x)) volume ∧
        (∫ x : ℂ, B (ω t x)) = ∫ x : ℂ, B (ω₀ x)

/-- The renormalizations used explicitly in Lemma 6.5, p. 67. -/
structure IsRenormalization (B : ℝ → ℝ) : Prop where
  c1 : ContDiff ℝ 1 B
  bounded : ∃ C : ℝ, ∀ a : ℝ, |B a| ≤ C
  zero : B 0 = 0
  compactDerivative : HasCompactSupport (deriv B)

/-- A compact smooth spacetime test vanishing at terminal time one, as in Lemma 6.5.
Its value at time zero is permitted to be nonzero. -/
structure IsInitialTransportTest (ψ : ℝ × ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) ψ
  compactSupport : HasCompactSupport ψ
  terminal_zero : ∀ x : ℂ, ψ (1, x) = 0

/-- The transport density for a real scalar quantity with real velocity. -/
noncomputable def transportDensity (a : ℝ → ℂ → ℝ) (u : ℝ → ℂ → ℂ)
    (ψ : ℝ × ℂ → ℝ) (z : ℝ × ℂ) : ℝ :=
  a z.1 z.2 * (fderiv ℝ ψ z (1, 0) + fderiv ℝ ψ z (0, u z.1 z.2))

/-- Genuine distributional transport, including the initial boundary term.
Both displayed integrals are required to be integrable. -/
def HasWeakTransportWithInitial (a : ℝ → ℂ → ℝ) (a₀ : ℂ → ℝ)
    (u : ℝ → ℂ → ℂ) : Prop :=
  ∀ ψ : ℝ × ℂ → ℝ, IsInitialTransportTest ψ →
    Integrable (transportDensity a u ψ) WeakEquation.spacetimeVolume ∧
      Integrable (fun x : ℂ ↦ a₀ x * ψ (0, x)) volume ∧
      (∫ z, transportDensity a u ψ z ∂WeakEquation.spacetimeVolume) +
        (∫ x : ℂ, a₀ x * ψ (0, x)) = 0

/-- The explicit renormalized transport identities of Lemma 6.5 for its stated class
of bounded `C¹` renormalizations. Actual extensions to arbitrary offsets and continuous
bounded compositions for the source construction are proved in the transport modules. -/
def HasRenormalizedTransport (ω : ℝ → ℂ → ℝ) (ω₀ : ℂ → ℝ)
    (u : ℝ → ℂ → ℂ) : Prop :=
  ∀ B : ℝ → ℝ, IsRenormalization B →
    HasWeakTransportWithInitial (fun t x ↦ B (ω t x)) (fun x ↦ B (ω₀ x)) u

/-- The additional evolution conclusions stated in Theorem 1.2. These are required
conclusions of the target proposition, not hypotheses granting a construction. -/
structure Theorem12EvolutionConclusions {p : ℝ} {hp : 1 < p} {ω₀ : ℂ → ℝ}
    (e : LagrangianEulerEvolution p hp ω₀) : Prop where
  velocity_local_l2 : StrongLocalL2Path e.velocity
  vorticity_transport : HasWeakTransportWithInitial e.vorticity ω₀ e.velocity
  renormalized_transport : HasRenormalizedTransport e.vorticity ω₀ e.velocity
  finite_norms : ConservesInitiallyFiniteNorms e.vorticity ω₀
  casimirs : ConservesCasimirs e.vorticity ω₀

/-- One positive-time signed vorticity gap, tested using one real smooth compactly
supported function shared by the two branches. -/
def HasPositiveSignedGap {p : ℝ} {hp : 1 < p} {ω₀ : ℂ → ℝ}
    (quiet trig : LagrangianEulerEvolution p hp ω₀) : Prop :=
  ∃ t ∈ Ioc (0 : ℝ) 1, ∃ φ : ℂ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      ∃ γ : ℝ, 0 < γ ∧
        Integrable (fun x : ℂ ↦ φ x * (trig.vorticity t x - quiet.vorticity t x)) volume ∧
          γ ≤ ∫ x : ℂ, φ x * (trig.vorticity t x - quiet.vorticity t x)

/-- The existential target of Theorem 1.2, with no additional hypothesis beyond
the prescribed real exponent `p > 1`. This declaration is only a specification:
there is deliberately no theorem asserting it here. -/
def Theorem12Target : Prop :=
  ∀ p : ℝ, ∀ hp : 1 < p,
    ∃ ω₀ : ℂ → ℝ,
      HasCompactSupport ω₀ ∧ MemLp ω₀ 1 volume ∧ MemLp ω₀ (ENNReal.ofReal p) volume ∧
        ∃ quiet trig : LagrangianEulerEvolution p hp ω₀,
          Theorem12EvolutionConclusions quiet ∧ Theorem12EvolutionConclusions trig ∧
            HasPositiveSignedGap quiet trig

/-- The canonical-velocity condition and the actual a.e. initial trace imply the
canonical initial velocity, including integrability of the datum convolution. -/
theorem initial_canonical_velocity
    {ω : ℝ → ℂ → ℝ} {u : ℝ → ℂ → ℂ} {ω₀ : ℂ → ℝ}
    (hcanonical : IsCanonicalVelocity ω u) (hinitial : ω 0 =ᵐ[volume] ω₀) :
    ∀ᵐ x ∂(volume : Measure ℂ),
      Integrable (fun y : ℂ ↦ ω₀ y • kernel (x - y)) volume ∧
        u 0 x = ∫ y : ℂ, ω₀ y • kernel (x - y) := by
  filter_upwards [hcanonical 0 (by constructor <;> norm_num)] with x hx
  have hcongr : (fun y : ℂ ↦ ω 0 y • kernel (x - y)) =ᵐ[volume]
      (fun y : ℂ ↦ ω₀ y • kernel (x - y)) := by
    filter_upwards [hinitial] with y hy
    rw [hy]
  exact ⟨hx.1.congr hcongr, hx.2.trans (integral_congr_ae hcongr)⟩

end EulerLean.Euler

import EulerLean.Euler.BoundedEulerTransport
import EulerLean.Euler.BoundedRenormalization
import EulerLean.Euler.Incompressibility
import EulerLean.Euler.CanonicalCurl

/-!
# Actual weak and renormalized transport of the constructed bounded datum

The constructed canonical transport supplies the real RLF, exact transport,
jointly a.e. measurable representatives and strong paths. Continuity of its
actual velocity gives genuine local spacetime integrability; the proved
origin-including canonical divergence theorem gives incompressibility.
Existing AC/FTC and constant-offset arguments then give initial-boundary weak
transport, every continuous bounded renormalization, every globally Lipschitz
renormalization, and arbitrary initially integrable Casimirs. Nonzero constant
renormalizations are not required to be globally L¹.

The final existence statement requires only the actual initial L¹, L∞ and
compact-support data. Momentum, pressure and Definition1.1 remain separate.
-/

noncomputable section

namespace EulerLean.Euler.BoundedEulerWeakTransport

open Set Filter MeasureTheory CompactLabelTransport BoundedEulerTransport
open scoped ENNReal NNReal Topology

section Construction

variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
  {X : ℕ → ℝ → C(Labels R, Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))

include h1 hTop hsupport hX

/-- Genuine local spacetime integrability follows from the actual uniform
velocity limit's joint continuity on the physical slab. -/
theorem locallyIntegrable_field :
    LocallyIntegrableOn (Function.uncurry (BoundedEulerFlow.field w₀ R X))
      WeakEquation.spacetimeSlab := by
  have hc := (RegularizedVelocityLimit.limitVelocity_properties h1 hTop hsupport hX).2.1
  have hs : ContinuousOn (Function.uncurry (BoundedEulerFlow.field w₀ R X))
      WeakEquation.spacetimeSlab := hc.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  exact hs.locallyIntegrableOn (isOpen_Ioo.prod isOpen_univ).measurableSet

/-- The actual canonical integral, including the singular origin, implies
the full genuine weak spacetime incompressibility predicate. -/
theorem isWeaklyDivergenceFree : WeakEquation.IsWeaklyDivergenceFree (BoundedEulerFlow.field w₀ R X) :=
  (BoundedEulerTransport.isCanonicalVelocity h1 hTop hsupport hX).isWeaklyDivergenceFree_of_strongL1
    (strongLp h1 hTop hsupport hX 1 le_rfl (by simp))
    (locallyIntegrable_field h1 hTop hsupport hX)

/-- Source-class weak and renormalized initial-boundary transport is a
conclusion of the actual constructed flow, not an input assumption. -/
theorem weak_and_renormalized_transport :
    HasWeakTransportWithInitial (vorticity w₀ R X) w₀ (BoundedEulerFlow.field w₀ R X) ∧
      HasRenormalizedTransport (vorticity w₀ R X) w₀ (BoundedEulerFlow.field w₀ R X) :=
  weak_and_renormalized_transport_of_canonical_flow (q := 3) (by norm_num)
    (BoundedEulerFlow.flow_properties h1 hTop hsupport hX).regularFlow
    (exactTransport h1 hTop hsupport hX)
    (BoundedEulerTransport.isCanonicalVelocity h1 hTop hsupport hX)
    (vorticity_measurable h1 hTop hsupport hX) (velocity_measurable h1 hTop hsupport hX)
    h1 (initial_memLp hTop hsupport (ENNReal.ofReal 3))

/-- Arbitrary continuous bounded renormalizations are allowed, including
arbitrary constant offsets and without any derivative-support condition. -/
theorem continuous_bounded_renormalized_transport :
    HasContinuousBoundedRenormalizedTransport (vorticity w₀ R X) w₀ (BoundedEulerFlow.field w₀ R X) :=
  hasContinuousBoundedRenormalizedTransport_of_canonical_flow (q := 3) (by norm_num)
    (BoundedEulerFlow.flow_properties h1 hTop hsupport hX).regularFlow
    (exactTransport h1 hTop hsupport hX)
    (BoundedEulerTransport.isCanonicalVelocity h1 hTop hsupport hX)
    (isWeaklyDivergenceFree h1 hTop hsupport hX)
    (vorticity_measurable h1 hTop hsupport hX) (velocity_measurable h1 hTop hsupport hX)
    h1 (initial_memLp hTop hsupport (ENNReal.ofReal 3))
    measurableSet_closedBall measure_closedBall_lt_top (Eventually.of_forall hsupport)

/-- Globally Lipschitz compositions need not be bounded or zero at zero;
the genuine centered integrability argument handles their constant offsets. -/
theorem lipschitz_renormalized_transport {B : ℝ → ℝ} {K : ℝ≥0} (hB : LipschitzWith K B) :
    HasWeakTransportWithInitial (fun t x => B (vorticity w₀ R X t x)) (fun x => B (w₀ x))
      (BoundedEulerFlow.field w₀ R X) :=
  hasWeakTransportWithInitial_lipschitz_of_canonical_flow (q := 3) (by norm_num)
    (BoundedEulerFlow.flow_properties h1 hTop hsupport hX).regularFlow
    (exactTransport h1 hTop hsupport hX)
    (BoundedEulerTransport.isCanonicalVelocity h1 hTop hsupport hX)
    (isWeaklyDivergenceFree h1 hTop hsupport hX)
    (vorticity_measurable h1 hTop hsupport hX) (velocity_measurable h1 hTop hsupport hX)
    h1 (initial_memLp hTop hsupport (ENNReal.ofReal 3)) hB

/-- Explicitly, even a nonzero constant satisfies genuine tested and initial
boundary integrability and the weak identity; no whole-plane L¹ claim is made. -/
theorem constant_transport (c : ℝ) :
    HasWeakTransportWithInitial (fun _ _ => c) (fun _ => c) (BoundedEulerFlow.field w₀ R X) :=
  continuous_bounded_renormalized_transport h1 hTop hsupport hX
    (fun _ => c) continuous_const ⟨|c|, fun _ => le_rfl⟩

/-- Every actually initially integrable Casimir is integrable and conserved
at every physical time. No global continuity or boundedness of B is required. -/
theorem casimirs (B : ℝ → ℝ) (hB : Integrable (B ∘ w₀) volume) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (B ∘ vorticity w₀ R X t) volume ∧
        (∫ x : Plane, B (vorticity w₀ R X t x)) = ∫ x : Plane, B (w₀ x) :=
  Invariants.casimirs_at_every_time
    (BoundedEulerFlow.flow_properties h1 hTop hsupport hX).regularFlow
    (exactTransport h1 hTop hsupport hX) B hB

/-- The physical curl normalization is genuinely 2π times the transported
vorticity, at every physical time, with both tested integrability certificates. -/
theorem spatial_distributional_curl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x : Plane => fderiv ℝ ψ x (perp (BoundedEulerFlow.field w₀ R X t x))) volume ∧
      Integrable (fun x : Plane => vorticity w₀ R X t x * ψ x) volume ∧
      (∫ x : Plane, fderiv ℝ ψ x (perp (BoundedEulerFlow.field w₀ R X t x))) =
        2 * Real.pi * ∫ x : Plane, vorticity w₀ R X t x * ψ x :=
  (BoundedEulerTransport.isCanonicalVelocity h1 hTop hsupport hX).spatial_distributional_curl
    (memLp_vorticity h1 hTop hsupport hX 1) t ht hψ hc

end Construction

/-- Actual bounded canonical transport has weak and broad renormalized
transport, incompressibility and every initially finite Casimir. All flow,
canonical, local-integrability and renormalization prerequisites are proved
from the initial datum; no pressure or momentum equation is asserted. -/
theorem exists_bounded_weak_canonical_transport {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) :
    ∃ R > 0, (∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0) ∧
      ∃ X : ℕ → ℝ → C(Labels R, Plane),
        (∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) ∧
        BoundedEulerFlow.Conclusion w₀ R X ∧
        IsCanonicalVelocity (vorticity w₀ R X) (BoundedEulerFlow.field w₀ R X) ∧
        WeakEquation.IsWeaklyDivergenceFree (BoundedEulerFlow.field w₀ R X) ∧
        HasWeakTransportWithInitial (vorticity w₀ R X) w₀ (BoundedEulerFlow.field w₀ R X) ∧
        HasRenormalizedTransport (vorticity w₀ R X) w₀ (BoundedEulerFlow.field w₀ R X) ∧
        HasContinuousBoundedRenormalizedTransport (vorticity w₀ R X) w₀ (BoundedEulerFlow.field w₀ R X) ∧
        (∀ (B : ℝ → ℝ) (K : ℝ≥0), LipschitzWith K B →
          HasWeakTransportWithInitial (fun t x => B (vorticity w₀ R X t x)) (fun x => B (w₀ x))
            (BoundedEulerFlow.field w₀ R X)) ∧
        ∀ B : ℝ → ℝ, Integrable (B ∘ w₀) volume → ∀ t ∈ Icc (0 : ℝ) 1,
          Integrable (B ∘ vorticity w₀ R X t) volume ∧
            (∫ x : Plane, B (vorticity w₀ R X t x)) = ∫ x : Plane, B (w₀ x) := by
  obtain ⟨R, hR, hsupp, X, hX, hf⟩ := BoundedEulerFlow.exists_limit_regularFlow h1 hTop hc
  obtain ⟨hw, hr⟩ := weak_and_renormalized_transport h1 hTop hsupp hX
  exact ⟨R, hR, hsupp, X, hX, hf, BoundedEulerTransport.isCanonicalVelocity h1 hTop hsupp hX,
    isWeaklyDivergenceFree h1 hTop hsupp hX, hw, hr,
    continuous_bounded_renormalized_transport h1 hTop hsupp hX,
    fun _ _ hB => lipschitz_renormalized_transport h1 hTop hsupp hX hB,
    casimirs h1 hTop hsupp hX⟩

end EulerLean.Euler.BoundedEulerWeakTransport

import EulerLean.Euler.RegularFlowFieldCongruence
import EulerLean.Euler.CanonicalRegularFlow

/-!
# Canonical maps represent any actual bounded-vorticity evolution's flow

Exact transport and actual measure preservation derive the uniform norms
from the same initial datum. The null-field transfer and prescribed-field
Osgood uniqueness identify the given flow with the actual canonical flow
on one common conull set of labels for every physical time. Exact
transport is then transferred to that canonical map. Actual inverse
measure preservation and the pointwise canonical inverse identity give
the corresponding per-time inverse equality.

The actual strong L3 path is explicit; no compact support is used here.
These are prescribed-field identification results, not nonlinear
uniqueness of two different vorticity evolutions.
-/

namespace EulerLean.Euler.EvolutionCanonicalFlow

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {p : ℝ} {hp : 1 < p} {w₀ : Plane → ℝ}

/-- The true finite initial norms are conserved by the actual flow and
transport. No separately supplied uniform norm hypothesis is needed. -/
theorem norm_bounds (e : LagrangianEulerEvolution p hp w₀)
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) :
    ∀ t ∈ Icc (0 : ℝ) 1, MemLp (e.vorticity t) ⊤ volume ∧
      (eLpNorm (e.vorticity t) 1 volume).toReal +
        (eLpNorm (e.vorticity t) ⊤ volume).toReal =
          (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ ⊤ volume).toReal := by
  intro t ht
  have h₁ := Invariants.memLp_and_eLpNorm_at_every_time
    e.regularLagrangianFlow e.exactTransport h1 t ht
  have htop := Invariants.memLp_and_eLpNorm_at_every_time
    e.regularLagrangianFlow e.exactTransport hTop t ht
  exact ⟨htop.1, by rw [h₁.2, htop.2]⟩

/-- The actual canonical maps satisfy every regular-flow condition from
the evolution's true vorticity paths and the derived conserved norms. -/
theorem regularLagrangianFlow (e : LagrangianEulerEvolution p hp w₀)
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    (h3 : StrongLpPath e.vorticity 3 (by norm_num) volume) :
    Flow.IsInvertibleRegularLagrangianFlow (fun t => canonicalVelocity (e.vorticity t))
      (CanonicalRegularFlow.forward e.vorticity) (CanonicalRegularFlow.inverse e.vorticity) := by
  have hb := norm_bounds e h1 hTop
  exact CanonicalRegularFlow.isInvertibleRegularLagrangianFlow e.vorticity_l1 h3
    (fun t ht => (hb t ht).1) (fun t ht => (hb t ht).2.le)

/-- Prescribed-field Osgood uniqueness gives equality on one common
conull set of labels before quantifying over every physical time. -/
theorem flow_eq_canonical_forward (e : LagrangianEulerEvolution p hp w₀)
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    (h3 : StrongLpPath e.vorticity 3 (by norm_num) volume) :
    ∀ᵐ x ∂(volume : Measure Plane), ∀ t ∈ Icc (0 : ℝ) 1,
      e.flow t x = CanonicalRegularFlow.forward e.vorticity t x :=
  Osgood.canonical_regularLagrangianFlows_eq_ae_of_exactTransport
    (e.canonical_regularLagrangianFlow h3 hTop)
    (regularLagrangianFlow e h1 hTop h3) e.exactTransport h1 hTop

/-- Exact transport transfers to the actual canonical forward map.
The null set is allowed to depend on time, as in Definition 1.1. -/
theorem exactTransport_canonical_forward (e : LagrangianEulerEvolution p hp w₀)
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    (h3 : StrongLpPath e.vorticity 3 (by norm_num) volume) :
    Flow.ExactTransport e.vorticity w₀ (CanonicalRegularFlow.forward e.vorticity) := by
  intro t ht
  filter_upwards [e.exactTransport t ht, flow_eq_canonical_forward e h1 hTop h3]
    with x hx heq
  rw [← heq t ht]
  exact hx

/-- Per-time actual inverse measure preservation pulls the common flow
equality back. The true pointwise canonical inverse then identifies the
given inverse, without assuming any convergence of inverse maps. -/
theorem inverse_eq_canonical_inverse (e : LagrangianEulerEvolution p hp w₀)
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    (h3 : StrongLpPath e.vorticity 3 (by norm_num) volume)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    e.inverseFlow t =ᵐ[volume] CanonicalRegularFlow.inverse e.vorticity t := by
  have hb := norm_bounds e h1 hTop
  have hinv := e.regularLagrangianFlow.inverse_at t ht
  have hcanonical := (canonicalTwoTimeFlow_properties e.vorticity_l1 h3
    (fun s hs => (hb s hs).1) (fun s hs => (hb s hs).2.le)).2.2
      0 (by norm_num) t ht
  filter_upwards [hinv.inverse_measurePreserving.quasiMeasurePreserving.ae
    (flow_eq_canonical_forward e h1 hTop h3), hinv.right_inverse_ae] with x heq hright
  have hforward : CanonicalRegularFlow.forward e.vorticity t (e.inverseFlow t x) = x :=
    (heq t ht).symm.trans hright
  have hleft : CanonicalRegularFlow.inverse e.vorticity t
      (CanonicalRegularFlow.forward e.vorticity t (e.inverseFlow t x)) = e.inverseFlow t x :=
    (hcanonical.2 (e.inverseFlow t x)).1
  rw [hforward] at hleft
  exact hleft.symm

end EulerLean.Euler.EvolutionCanonicalFlow

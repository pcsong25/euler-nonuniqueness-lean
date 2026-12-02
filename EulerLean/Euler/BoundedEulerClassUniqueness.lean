import EulerLean.Euler.BoundedEvolutionLpRegularity
import EulerLean.Euler.EvolutionCanonicalFlow
import EulerLean.Euler.CanonicalTransportUniqueness

/-!
# Uniqueness within the actual bounded-data Lagrangian Euler class

The class is the genuine Definition 1.1 evolution, including canonical
velocity and an actual invertible measure-preserving regular flow. Equality
of its canonical maps is transferred to the given maps on one common
conull label set. Actual inverse measure preservation then identifies the
inverses at each time; exact transport identifies vorticity, and the actual
canonical integrals identify velocity. Pressure uniqueness is not asserted.
-/

noncomputable section

namespace EulerLean.Euler.BoundedEulerClassUniqueness

open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Actual inverse measure preservation transfers forward equality to
inverse equality, with its correct per-time spatial null set. -/
theorem inverse_ae_eq_of_forward_ae_eq {F F_inv G G_inv : Plane → Plane}
    (hF : Flow.IsAEMeasurePreservingInverse F F_inv)
    (hG : Flow.IsAEMeasurePreservingInverse G G_inv) (hFG : F =ᵐ[volume] G) :
    F_inv =ᵐ[volume] G_inv := by
  filter_upwards [hF.inverse_measurePreserving.quasiMeasurePreserving.ae hFG,
    hF.inverse_measurePreserving.quasiMeasurePreserving.ae hG.left_inverse_ae,
    hF.right_inverse_ae] with x hmaps hleft hright
  have hGright : G (F_inv x) = x := hmaps.symm.trans hright
  rw [hGright] at hleft
  exact hleft.symm

variable {p : ℝ} {hp : 1 < p} {w₀ : Plane → ℝ}

/-- Eulerian inverse formulas identify the specified vorticity
representatives almost everywhere at this actual physical time. -/
theorem vorticity_ae_eq_of_inverse_ae_eq (e f : LagrangianEulerEvolution p hp w₀)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hInv : e.inverseFlow t =ᵐ[volume] f.inverseFlow t) :
    e.vorticity t =ᵐ[volume] f.vorticity t := by
  have he := ((e.regularLagrangianFlow.inverse_at t ht).transport_iff _ _).mp (e.exactTransport t ht)
  have hf := ((f.regularLagrangianFlow.inverse_at t ht).transport_iff _ _).mp (f.exactTransport t ht)
  filter_upwards [he, hf, hInv] with x hex hfx hx
  exact hex.trans ((congrArg w₀ hx).trans hfx.symm)

/-- The a.e. equality of vorticities passes through the genuine singular
canonical integrals, whose integrability is part of each actual predicate. -/
theorem velocity_ae_eq_of_vorticity_ae_eq (e f : LagrangianEulerEvolution p hp w₀)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hω : e.vorticity t =ᵐ[volume] f.vorticity t) :
    e.velocity t =ᵐ[volume] f.velocity t := by
  filter_upwards [e.canonical t ht, f.canonical t ht] with x hex hfx
  refine hex.2.trans (Eq.trans ?_ hfx.2.symm)
  apply integral_congr_ae
  filter_upwards [hω] with y hy
  rw [hy]

/-- The full class derives the strong L3 paths, conserved finite bounds,
and canonical transport before applying genuine nonlinear uniqueness.
The support radius is chosen from the datum, without constructing a family. -/
theorem canonical_maps_eq (e f : LagrangianEulerEvolution p hp w₀)
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      CanonicalRegularFlow.forward e.vorticity t = CanonicalRegularFlow.forward f.vorticity t ∧
      CanonicalRegularFlow.inverse e.vorticity t = CanonicalRegularFlow.inverse f.vorticity t := by
  have he3 := BoundedEvolutionLpRegularity.strongLp_three e h1 hTop hc
  have hf3 := BoundedEvolutionLpRegularity.strongLp_three f h1 hTop hc
  have he := EvolutionCanonicalFlow.norm_bounds e h1 hTop
  have hf := EvolutionCanonicalFlow.norm_bounds f h1 hTop
  obtain ⟨R, _, hsupp⟩ := CompactLabelTransport.exists_positive_support_radius hc
  exact CanonicalTransportUniqueness.forward_inverse_eq h1 hTop hsupp
    e.vorticity_l1 he3 (fun t ht => (he t ht).1) (fun t ht => (he t ht).2.le)
    (EvolutionCanonicalFlow.exactTransport_canonical_forward e h1 hTop he3)
    f.vorticity_l1 hf3 (fun t ht => (hf t ht).1) (fun t ht => (hf t ht).2.le)
    (EvolutionCanonicalFlow.exactTransport_canonical_forward f h1 hTop hf3)

/-- One common conull set is chosen before every physical time. -/
theorem forwardFlow_eq_ae_all_times (e f : LagrangianEulerEvolution p hp w₀)
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) :
    ∀ᵐ x ∂(volume : Measure Plane), ∀ t ∈ Icc (0 : ℝ) 1, e.flow t x = f.flow t x := by
  have he3 := BoundedEvolutionLpRegularity.strongLp_three e h1 hTop hc
  have hf3 := BoundedEvolutionLpRegularity.strongLp_three f h1 hTop hc
  have hm := canonical_maps_eq e f h1 hTop hc
  filter_upwards [EvolutionCanonicalFlow.flow_eq_canonical_forward e h1 hTop he3,
    EvolutionCanonicalFlow.flow_eq_canonical_forward f h1 hTop hf3] with x hex hfx
  intro t ht
  exact (hex t ht).trans ((congrFun (hm t ht).1 x).trans (hfx t ht).symm)

theorem inverseFlow_eq_ae (e f : LagrangianEulerEvolution p hp w₀)
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : e.inverseFlow t =ᵐ[volume] f.inverseFlow t := by
  apply inverse_ae_eq_of_forward_ae_eq (e.regularLagrangianFlow.inverse_at t ht)
    (f.regularLagrangianFlow.inverse_at t ht)
  filter_upwards [forwardFlow_eq_ae_all_times e f h1 hTop hc] with x hx
  exact hx t ht

theorem vorticity_eq_ae (e f : LagrangianEulerEvolution p hp w₀)
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : e.vorticity t =ᵐ[volume] f.vorticity t :=
  vorticity_ae_eq_of_inverse_ae_eq e f ht (inverseFlow_eq_ae e f h1 hTop hc t ht)

theorem velocity_eq_ae (e f : LagrangianEulerEvolution p hp w₀)
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : e.velocity t =ᵐ[volume] f.velocity t :=
  velocity_ae_eq_of_vorticity_ae_eq e f ht (vorticity_eq_ae e f h1 hTop hc t ht)

/-- Uniqueness within the existing Definition 1.1 Lagrangian Euler class
for bounded compact datum. No strong-path, norm, transport, regular-flow
congruence or uniqueness premise is added to the datum hypotheses. The
Eulerian equalities and inverse null sets may depend on time; the forward
flow equality holds on one common conull set for the whole interval. -/
theorem uniqueness (e f : LagrangianEulerEvolution p hp w₀)
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) :
    (∀ t ∈ Icc (0 : ℝ) 1, e.vorticity t =ᵐ[volume] f.vorticity t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, e.velocity t =ᵐ[volume] f.velocity t) ∧
    (∀ᵐ x ∂(volume : Measure Plane), ∀ t ∈ Icc (0 : ℝ) 1, e.flow t x = f.flow t x) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, e.inverseFlow t =ᵐ[volume] f.inverseFlow t :=
  ⟨vorticity_eq_ae e f h1 hTop hc, velocity_eq_ae e f h1 hTop hc,
    forwardFlow_eq_ae_all_times e f h1 hTop hc, inverseFlow_eq_ae e f h1 hTop hc⟩

end EulerLean.Euler.BoundedEulerClassUniqueness

import EulerLean.Euler.CanonicalContinuity
import EulerLean.Euler.Incompressibility
import EulerLean.Imported.LeanPDE.JointRepresentative
import Mathlib.Topology.Order.ProjIcc

/-!
# Representative and distributional bridges for Definition 1.1

Source: PDF p. 3, Definition 1.1. The prescribed exponent remains any real p>1.
A continuous L1 path admits a genuine joint representative agreeing at EVERY
closed time, including both endpoints. The source velocity, pressure, forward
map and inverse map are retained literally; only the vorticity representative
is selected within the same every-time a.e. class.

The source momentum equation and its local integrability imply the extra
measurability, tested integrability and divergence conditions of the candidate
interface. Exact transport and the actual identity-starting flow imply the
initial vorticity trace. No q>2 bound, local velocity continuity, renormalized
transport, new Euler existence or Theorem 1.2 assertion is made here.
-/

noncomputable section
namespace EulerLean.Euler
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- A strong Lp path has a genuine joint representative at every closed time.
This does not assert joint measurability of arbitrary original representatives. -/
theorem StrongLpPath.exists_joint_representative
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℝ → Plane → E} {p : ℝ≥0∞} {hp : 1 ≤ p}
    (hf : StrongLpPath f p hp volume) :
    ∃ g : ℝ → Plane → E, StronglyMeasurable (Function.uncurry g) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, f t =ᵐ[volume] g t := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨G, hGm, hGe⟩ := hf.continuous.stronglyMeasurable.exists_stronglyMeasurable_jointLpRepresentative
  let g : ℝ → Plane → E := fun t x ↦ G (projIcc 0 1 zero_le_one t, x)
  refine ⟨g, ?_, ?_⟩
  · exact hGm.comp_measurable
      (((continuous_projIcc (h := zero_le_one)).measurable.comp measurable_fst).prodMk measurable_snd)
  · intro t ht
    have h := (hGe ⟨t, ht⟩).trans ((hf.memLp t ht).coeFn_toLp)
    simpa only [g, projIcc_of_mem zero_le_one ht] using h.symm

/-- Changing only the every-time vorticity a.e. representative preserves the
actual canonical convolution, including its integrability witness. -/
theorem IsCanonicalVelocity.congr_vorticity
    {ω ν : ℝ → Plane → ℝ} {u : ℝ → Plane → Plane}
    (hω : IsCanonicalVelocity ω u)
    (hων : ∀ t ∈ Icc (0 : ℝ) 1, ω t =ᵐ[volume] ν t) :
    IsCanonicalVelocity ν u := by
  intro t ht
  filter_upwards [hω t ht] with x hx
  have he : (fun y ↦ ω t y • kernel (x-y)) =ᵐ[volume]
      (fun y ↦ ν t y • kernel (x-y)) := by
    filter_upwards [hων t ht] with y hy
    rw [hy]
  exact ⟨hx.1.congr he, hx.2.trans (integral_congr_ae he)⟩

/-- The explicit initial trace in the candidate follows from actual exact
transport and the common conull identity-starting trajectories. -/
theorem initialVorticity_of_exactTransport
    {u X Y : ℝ → Plane → Plane} {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (htransport : Flow.ExactTransport ω ω₀ X) : ω 0 =ᵐ[volume] ω₀ := by
  filter_upwards [hflow.trajectories, htransport 0 ⟨le_rfl, zero_le_one⟩] with x hx he
  simpa only [hx.2.1] using he

/-- Source Definition 1.1 data produce the candidate evolution for every p>1,
without a supplied joint-vorticity representative, initial trace, divergence
identity or tested-integrability certificate. The SAME u/P/X/Y are retained. -/
theorem exists_evolution_of_source_momentum
    {p : ℝ} (hp : 1 < p) {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ}
    {u X Y : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (h1 : StrongLpPath ω 1 le_rfl volume)
    (hpPath : StrongLpPath ω (ENNReal.ofReal p) (one_le_ofReal_of_one_lt hp) volume)
    (hcanonical : IsCanonicalVelocity ω u)
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (htransport : Flow.ExactTransport ω ω₀ X)
    (hlocal : WeakEquation.LocalEulerIntegrability u P)
    (hmomentum : ∀ φ : ℝ × Plane → Plane, WeakEquation.IsInteriorTest φ →
      (∫ z, WeakEquation.momentumDensity u P φ z ∂WeakEquation.spacetimeVolume) = 0) :
    ∃ e : LagrangianEulerEvolution p hp ω₀,
      e.velocity = u ∧ e.pressure = P ∧ e.flow = X ∧ e.inverseFlow = Y ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ω t =ᵐ[volume] e.vorticity t) := by
  obtain ⟨ν, hνm, hων⟩ := h1.exists_joint_representative
  have hc : IsCanonicalVelocity ν u := hcanonical.congr_vorticity hων
  have ht : Flow.ExactTransport ν ω₀ X := by
    intro t ht
    filter_upwards [htransport t ht,
      (hflow.inverse_at t ht).measurePreserving.quasiMeasurePreserving.ae (hων t ht)] with x hx he
    exact he.symm.trans hx
  have hm : WeakEquation.HasWeakEulerMomentum u P :=
    WeakEquation.hasWeakEulerMomentum_iff_local_and_tests.mpr ⟨hlocal, hmomentum⟩
  let e : LagrangianEulerEvolution p hp ω₀ :=
    { vorticity := ν
      velocity := u
      pressure := P
      flow := X
      inverseFlow := Y
      vorticity_measurable := hνm.aestronglyMeasurable
      velocity_measurable := hlocal.velocity.aestronglyMeasurable
      vorticity_l1 := h1.congr_ae hων
      vorticity_lp := hpPath.congr_ae hων
      canonical := hc
      regularLagrangianFlow := hflow
      exactTransport := ht
      initialVorticity := initialVorticity_of_exactTransport hflow ht
      weakEuler := (isWeakEuler_iff_momentum_of_canonical hc
        (h1.congr_ae hων).memLp).mpr hm }
  exact ⟨e, rfl, rfl, rfl, rfl, hων⟩

/-- The candidate and source Definition 1.1 data are equivalent modulo the
EVERY-time vorticity a.e. classes. The velocity, pressure and both maps are
literal, and the right side contains only strong paths, canonicality, the
actual RLF/transport, and the locally well-defined unforced momentum equation. -/
theorem exists_evolution_iff_source_momentum
    {p : ℝ} (hp : 1 < p) {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ}
    {u X Y : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ} :
    (∃ e : LagrangianEulerEvolution p hp ω₀,
      e.velocity = u ∧ e.pressure = P ∧ e.flow = X ∧ e.inverseFlow = Y ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ω t =ᵐ[volume] e.vorticity t)) ↔
    StrongLpPath ω 1 le_rfl volume ∧
      StrongLpPath ω (ENNReal.ofReal p) (one_le_ofReal_of_one_lt hp) volume ∧
      IsCanonicalVelocity ω u ∧ Flow.IsInvertibleRegularLagrangianFlow u X Y ∧
      Flow.ExactTransport ω ω₀ X ∧ WeakEquation.LocalEulerIntegrability u P ∧
      (∀ φ : ℝ × Plane → Plane, WeakEquation.IsInteriorTest φ →
        (∫ z, WeakEquation.momentumDensity u P φ z ∂WeakEquation.spacetimeVolume) = 0) := by
  constructor
  · rintro ⟨e, heu, heP, heX, heY, heω⟩
    have h1 := e.vorticity_l1.congr_ae (fun t ht ↦ (heω t ht).symm)
    have hpp := e.vorticity_lp.congr_ae (fun t ht ↦ (heω t ht).symm)
    have hc : IsCanonicalVelocity ω u := by
      simpa only [heu] using e.canonical.congr_vorticity (fun t ht ↦ (heω t ht).symm)
    have hf : Flow.IsInvertibleRegularLagrangianFlow u X Y := by
      simpa only [heu, heX, heY] using e.regularLagrangianFlow
    have ht : Flow.ExactTransport ω ω₀ X := by
      intro t ht
      have he : ∀ᵐ x ∂(volume : Measure Plane), e.vorticity t (X t x) = ω₀ x := by
        simpa only [heX] using e.exactTransport t ht
      filter_upwards [he,
        (hf.inverse_at t ht).measurePreserving.quasiMeasurePreserving.ae (heω t ht)] with x hx hxe
      exact hxe.trans hx
    have hl : WeakEquation.LocalEulerIntegrability u P := by
      simpa only [heu, heP] using e.weakEuler.1.locallyIntegrable
    refine ⟨h1, hpp, hc, hf, ht, hl, ?_⟩
    simpa only [heu, heP] using e.weakEuler.1.momentum_eq
  · rintro ⟨h1, hpp, hc, hf, ht, hl, hm⟩
    exact exists_evolution_of_source_momentum hp h1 hpp hc hf ht hl hm

end EulerLean.Euler

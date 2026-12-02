import EulerLean.Patch.ClusterCompactStreamVorticity
import EulerLean.Euler.IntervalCanonicalRegularFlow
import EulerLean.Euler.ActiveLocalizedTransport

/-!
# ONE actual compact-stream canonical flow transports every component

The literal auxiliary density is the transported signed cluster plus
Delta_x Pe/(2*pi). Its memberships, strong paths and finite norm bound
are derived from the original arbitrary-velocity RLF and actual compact
smooth stream. The genuine original-interval canonical constructor gives
ONE MP inverse pair Z,Q. The actual canonical field's speed and Osgood
modulus are also derived, before active trajectory uniqueness is applied
to each original component. Nonnegative L1 mass transfer then gives full
per-time exact transport along the SAME Z. Finite AE intersection yields
ONE conull set before ALL components and ALL physical times.

Pe and genuine current-density-weighted spacetime field agreement remain
honest inputs. No auxiliary flow, path, norm, speed, modulus, centroid,
component support, global field equality or Euler law is supplied.
-/

noncomputable section
namespace EulerLean.Patch.CompactStreamClusterFlow

open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

theorem exists_regularFlow_and_transport {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T)
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ i a)
    (hμ : ∀ i, AEMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {Pe : ℝ × Plane → ℝ} (hPe : ContDiff ℝ (⊤ : ℕ∞) Pe) (hcPe : HasCompactSupport Pe)
    (hfield : ∀ i, ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μ i p.1 p.2 ≠ 0 → u p.1 p.2 =
        canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ p.1) p.2 +
          StreamTestDerivatives.streamTest Pe p) :
    let ρ := ClusterCompactStreamVorticity.vorticity ε μ Pe
    ∃ Z Q : ℝ → Plane → Plane,
      Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (ρ t)) Z Q ∧
      (∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) Z) ∧
      (∀ᵐ a ∂(volume : Measure Plane), ∀ i, μ₀ i a ≠ 0 →
        ∀ t ∈ Icc (0 : ℝ) T, X t a = Z t a) ∧
      ContinuousOn (fun p : ℝ × Plane => canonicalVelocity (ρ p.1) p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
      ∃ U ≥ 0, ∃ Ao > 0, ∃ Co ≥ 0, 1 + 2 * U * T = Ao ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖canonicalVelocity (ρ t) x‖ ≤ U) ∧
        ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ Ao →
          ‖canonicalVelocity (ρ t) x - canonicalVelocity (ρ t) y‖ ≤
            Co * Osgood.osgoodModulus Ao ‖x - y‖ := by
  let ρ := ClusterCompactStreamVorticity.vorticity ε μ Pe
  have hρ1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : MemLp (ρ t) 1 volume :=
    ClusterCompactStreamVorticity.memLp_at ε hflow htransport h1 hTop hPe hcPe le_rfl ht
  have hρ3 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : MemLp (ρ t) 3 volume :=
    ClusterCompactStreamVorticity.memLp_at ε hflow htransport h1 hTop hPe hcPe (by norm_num) ht
  have hρTop (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : MemLp (ρ t) ⊤ volume :=
    ClusterCompactStreamVorticity.memLp_at ε hflow htransport h1 hTop hPe hcPe le_top ht
  have hc1 : Continuous (fun t : Icc (0 : ℝ) T => (hρ1 t t.property).toLp (ρ t)) :=
    ClusterCompactStreamVorticity.continuous_toLp_one ε hflow htransport h1 hTop hPe hcPe
  have hc3 : by
      let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
      exact Continuous (fun t : Icc (0 : ℝ) T => (hρ3 t t.property).toLp (ρ t)) :=
    ClusterCompactStreamVorticity.continuous_toLp_three ε hflow htransport h1 hTop hPe hcPe
  obtain ⟨M, _, hM⟩ := ClusterCompactStreamVorticity.uniform_norm_bound ε hflow htransport h1 hTop hPe hcPe
  obtain ⟨Z, Q, haux⟩ := IntervalCanonicalRegularFlow.exists_regularLagrangianFlow
    hT hρ1 hρ3 hc1 hc3 hρTop hM
  obtain ⟨hcont, U, hU, Ao, hAo, Co, hCo, hrange, hspeed, hmod⟩ :=
    IntervalCanonicalFieldRegularity.source_field_inputs hT.le hρ1 hρ3 hc1 hc3 hρTop hM
  have htime : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      p.1 ∈ Icc (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hfieldρ (i : ι) : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μ i p.1 p.2 ≠ 0 → u p.1 p.2 = canonicalVelocity (ρ p.1) p.2 := by
    filter_upwards [hfield i, htime] with p hp ht
    intro ha
    exact (hp ha).trans (ClusterCompactStreamVorticity.canonicalVelocity_at
      ε hflow htransport h1 hTop hPe hcPe ht p.2).2.symm
  have htr (i : ι) := ActiveLocalizedTransport.active_agreement_and_exactTransport
    hT.le hU hAo hCo (by linarith only [hrange]) hflow haux (htransport i)
    (memLp_one_iff_integrable.mp (h1 i)) (hpos i) (hμ i) (hfieldρ i) hspeed hmod
  exact ⟨Z, Q, haux, fun i => (htr i).2, ae_all_iff.mpr (fun i => (htr i).1),
    hcont, U, hU, Ao, hAo, Co, hCo, hrange, hspeed, hmod⟩

end EulerLean.Patch.CompactStreamClusterFlow

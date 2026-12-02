import EulerLean.Patch.ShortTimePairGeometry
import EulerLean.Patch.ShiftedLocalExteriorFieldBounds
import EulerLean.Euler.RestartedIntervalFlow

/-!
# Actual right extension of strict transported-pair geometry

The endpoint density is the genuine initial datum of the actual restarted
MP flow. Its L1/L-infinity membership, positivity and unit mass are
derived from the ORIGINAL transport and inverse maps. Actual local
exterior continuity near fixed endpoint balls and the transported
cluster's genuine global canonical bound give a local physical speed.

The proved local-speed carrier theorem then supplies a positive right
interval. Returning by time TRANSLATION retains the original field and
centroids without a time factor. Endpoint half-radius carriers and strict
separation are legitimate starting data; no future carrier, original
global speed, center regularity, first-exit or extension oracle is used.
-/

noncomputable section
namespace EulerLean.Patch.RestartedPairGeometryExtension

open Set Filter MeasureTheory Euler ClusterCorrectedTransport NeutralPairCentroidDynamics
open scoped ENNReal Topology

theorem exists_extension {T t₀ Rstar r lower upper : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) T) (ht₀T : t₀ < T)
    (hRstar : 0 < Rstar) (hRr : Rstar < r)
    {μ : Fin 2 → ℝ → Plane → ℝ} {μ₀ : Fin 2 → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1)
    (hsupport : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t₀) (Rstar / 2) → μ i t₀ x = 0)
    (hsep : lower < ‖separation μ t₀‖ ∧ ‖separation μ t₀‖ < upper)
    {V : ℝ × Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContinuousOn V S)
    (hStart : ∀ i x, x ∈ Metric.closedBall (centers μ i t₀) r → (t₀, x) ∈ S)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity strengths μ t) x + V (t, x)) :
    ∃ ε > 0, t₀ + ε ≤ T ∧
      ∀ t ∈ Icc t₀ (t₀ + ε),
        (∀ i, Integrable (fun x : Plane => μ i t x • x) volume ∧
          (∀ᵐ x ∂(volume : Measure Plane),
            x ∉ Metric.closedBall (centers μ i t) Rstar → μ i t x = 0)) ∧
        lower < ‖separation μ t‖ ∧ ‖separation μ t‖ < upper := by
  have hDuration : 0 ≤ T - t₀ := sub_nonneg.mpr ht₀.2
  have hEnd : t₀ + (T - t₀) ≤ T := by linarith
  have hrestart := Flow.RestartedIntervalFlow.regularFlow hflow ht₀.1 hDuration hEnd
  have htr (i : Fin 2) :=
    Flow.RestartedIntervalFlow.exactTransport hflow ht₀.1 hDuration hEnd (htransport i)
  have hm1 (i : Fin 2) : MemLp (μ i t₀) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htransport i) (h1 i) t₀ ht₀).1
  have hmTop (i : Fin 2) : MemLp (μ i t₀) ⊤ volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htransport i) (hTop i) t₀ ht₀).1
  have hcurrent (i : Fin 2) := ActiveTransportTransfer.properties_of_original_transport
    (hflow.inverse_at t₀ ht₀) (htransport i t₀ ht₀)
    (memLp_one_iff_integrable.mp (h1 i)) (hpos i)
  obtain ⟨σ, hσ, hσT, U, hU, hspeed⟩ :=
    ShiftedLocalExteriorFieldBounds.exists_local_physical_speed_at ht₀ ht₀T strengths
      hflow htransport h1 hTop (fun i => centers μ i t₀) r hS hV hStart hfield
  obtain ⟨ε, hε, _, hεT, hgeometry⟩ :=
    ShortTimePairGeometry.exists_of_local_speed
      (μ := fun i => Flow.RestartedIntervalFlow.density t₀ (μ i))
      hσ hσT ⟨half_pos hRstar |>.le, half_lt_self hRstar⟩ hRr hU
      hrestart htr hm1 hmTop (fun i => (hcurrent i).2.1)
      (fun i => (hcurrent i).2.2.trans (hmass i)) hsupport hspeed hsep
  refine ⟨ε, hε, by linarith only [hεT], ?_⟩
  intro t ht
  have hs : t - t₀ ∈ Icc (0 : ℝ) ε :=
    ⟨sub_nonneg.mpr ht.1, by linarith only [ht.2]⟩
  have heq : t₀ + (t - t₀) = t := by abel
  simpa only [centers, CorrectedEnergyStatic.center, separation, TransportMoment.centroid,
    Flow.RestartedIntervalFlow.density, heq] using hgeometry (t - t₀) hs

end EulerLean.Patch.RestartedPairGeometryExtension

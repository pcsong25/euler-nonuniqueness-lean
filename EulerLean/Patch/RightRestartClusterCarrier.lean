import EulerLean.Patch.TransportedClusterCarrierGeometry
import EulerLean.Patch.ShiftedLocalExteriorFieldBounds
import EulerLean.Euler.RestartedIntervalFlow

/-!
# Actual right extension of a finite cluster's good carrier prefix

At an actual endpoint the original MP inverse and exact transport derive
current L1/L-infinity membership, nonnegativity and unit mass. The actual
restarted regular flow transports that SAME endpoint density. A local
exterior bound near fixed endpoint balls and the original cluster's
canonical bound give a genuine short-time speed estimate. The proved
active-trajectory carrier argument gives a positive right interval.

Time translation has factor one. The returned densities and centroids
are the original physical functions. An actual good prefix and its
improved half-radius endpoint carrier therefore extend to a strictly
larger good prefix. No pair separation, center regularity, current norm,
original global speed, future carrier or extension rule is supplied.
-/

noncomputable section
namespace EulerLean.Patch.RightRestartClusterCarrier

open Set Filter MeasureTheory Euler ClusterCorrectedTransport
open scoped ENNReal Topology

theorem exists_extension {ι : Type*} [Fintype ι] {T t₀ Rstar r : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) T) (ht₀T : t₀ < T)
    (hRstar : 0 < Rstar) (hRr : Rstar < r) (ε : ι → ℝ)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1)
    (hsupport : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t₀) (Rstar / 2) → μ i t₀ x = 0)
    {V : ℝ × Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContinuousOn V S)
    (hStart : ∀ i x, x ∈ Metric.closedBall (centers μ i t₀) r → (t₀, x) ∈ S)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V (t, x)) :
    ∃ σ > 0, t₀ + σ ≤ T ∧ ∀ t ∈ Icc t₀ (t₀ + σ), ∀ i,
      Integrable (fun x : Plane => μ i t x • x) volume ∧
      (∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (centers μ i t) Rstar → μ i t x = 0) := by
  have hDuration : 0 ≤ T - t₀ := sub_nonneg.mpr ht₀.2
  have hEnd : t₀ + (T - t₀) ≤ T := by linarith
  have hrestart := Flow.RestartedIntervalFlow.regularFlow hflow ht₀.1 hDuration hEnd
  have htr (i : ι) :=
    Flow.RestartedIntervalFlow.exactTransport hflow ht₀.1 hDuration hEnd (htransport i)
  have hm1 (i : ι) : MemLp (μ i t₀) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htransport i) (h1 i) t₀ ht₀).1
  have hmTop (i : ι) : MemLp (μ i t₀) ⊤ volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htransport i) (hTop i) t₀ ht₀).1
  have hcurrent (i : ι) := ActiveTransportTransfer.properties_of_original_transport
    (hflow.inverse_at t₀ ht₀) (htransport i t₀ ht₀)
    (memLp_one_iff_integrable.mp (h1 i)) (hpos i)
  obtain ⟨σ, hσ, hσT, U, hU, hspeed⟩ :=
    ShiftedLocalExteriorFieldBounds.exists_local_physical_speed_at ht₀ ht₀T ε
      hflow htransport h1 hTop (fun i => centers μ i t₀) r hS hV hStart hfield
  obtain ⟨τ, hτ, hCarrier, hFirst⟩ :=
    TransportedClusterCarrierGeometry.exists_of_local_speed
      (μ := fun i => Flow.RestartedIntervalFlow.density t₀ (μ i))
      hσ hσT ⟨half_pos hRstar |>.le, half_lt_self hRstar⟩ hRr hU
      hrestart htr hm1 hmTop (fun i => (hcurrent i).2.1)
      (fun i => (hcurrent i).2.2.trans (hmass i)) hsupport hspeed
  refine ⟨τ, hτ, by have hh := τ.property.2; linarith only [hh], ?_⟩
  intro t ht i
  have hs : t - t₀ ∈ Icc (0 : ℝ) (τ : ℝ) :=
    ⟨sub_nonneg.mpr ht.1, by linarith only [ht.2]⟩
  have heq : t₀ + (t - t₀) = t := by abel
  have hh := And.intro (hFirst (t - t₀) hs i).1 (hCarrier (t - t₀) hs i)
  simpa only [centers, CorrectedEnergyStatic.center, Flow.RestartedIntervalFlow.density, heq] using hh

/-- Concatenate the actual past carrier and the proved right interval.
This produces a genuinely larger good time for the ORIGINAL functions. -/
theorem exists_larger_goodTime {ι : Type*} [Fintype ι] {T Rstar r : ℝ}
    {τ : Icc (0 : ℝ) T} (hτT : (τ : ℝ) < T)
    (hRstar : 0 < Rstar) (hRr : Rstar < r) (ε : ι → ℝ)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1)
    (hgood : τ ∈ TransportedClusterCarrierGeometry.goodTimes T Rstar μ)
    (hhalf : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i τ) (Rstar / 2) → μ i τ x = 0)
    {V : ℝ × Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContinuousOn V S)
    (hStart : ∀ i x, x ∈ Metric.closedBall (centers μ i τ) r → ((τ : ℝ), x) ∈ S)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V (t, x)) :
    ∃ τ' : Icc (0 : ℝ) T, τ < τ' ∧
      τ' ∈ TransportedClusterCarrierGeometry.goodTimes T Rstar μ := by
  obtain ⟨σ, hσ, hσT, hExt⟩ := exists_extension τ.property hτT hRstar hRr ε hflow htransport
    h1 hTop hpos hmass hhalf hS hV hStart hfield
  let τ' : Icc (0 : ℝ) T := ⟨(τ : ℝ) + σ, add_nonneg τ.property.1 hσ.le, hσT⟩
  refine ⟨τ', ?_, ?_⟩
  · exact lt_add_of_pos_right (τ : ℝ) hσ
  · intro t ht i
    by_cases hpast : t ≤ (τ : ℝ)
    · exact hgood t ⟨ht.1, hpast⟩ i
    · exact (hExt t ⟨(lt_of_not_ge hpast).le, ht.2⟩ i).2

end EulerLean.Patch.RightRestartClusterCarrier

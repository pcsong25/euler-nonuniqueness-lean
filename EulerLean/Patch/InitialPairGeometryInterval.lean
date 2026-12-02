import EulerLean.Patch.ShortTimePairGeometry
import EulerLean.Patch.ClosedTransportedPairGeometry
import EulerLean.Patch.LocalExteriorFieldBounds

/-!
# A genuine initial good interval from the source exterior neighborhood

The original regular flow and exact component transport identify the
time-zero centroids. The given open exterior neighborhood of the actual
moving 2r-tubes therefore contains the fixed INITIAL r-balls. Actual local
exterior continuity and the transported cluster's canonical bound derive
a finite local physical speed. The original active-trajectory argument
then constructs a positive interval of centered carriers and STRICT pair
separation, hence a positive member of the actual closed good-prefix set.

The initial and target radii precede the qualitative speed choice. No
global original speed, future carrier/separation, centroid continuity,
auxiliary flow, or positive good-time certificate is supplied.
-/

noncomputable section
namespace EulerLean.Patch.InitialPairGeometryInterval

open Set Filter MeasureTheory Euler ClusterCorrectedTransport NeutralPairCentroidDynamics
open scoped ENNReal Topology

theorem exists_positive_goodTime {T ρ Rstar r ellMinus ellPlus : ℝ}
    (hT : 0 < T) (hρ : 0 ≤ ρ ∧ ρ < Rstar) (hRr : Rstar < r)
    (hMinus : 0 < ellMinus) (hOrder : ellMinus ≤ ellPlus)
    {μ : Fin 2 → ℝ → Plane → ℝ} {μ₀ : Fin 2 → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1)
    (hsupport : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, μ₀ i y • y) ρ → μ₀ i x = 0)
    (hinitSep : ellMinus ≤ ‖separation μ 0‖ ∧ ‖separation μ 0‖ ≤ ellPlus)
    (V : ℝ → Plane → Plane)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity strengths μ t) x + V t x)
    {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x,
      x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S) :
    ∃ τ : Icc (0 : ℝ) T, 0 < (τ : ℝ) ∧
      τ ∈ ClosedTransportedPairGeometry.goodTimes T Rstar ellMinus ellPlus μ ∧
      ∀ t ∈ Icc (0 : ℝ) (τ : ℝ),
        (∀ i, Integrable (fun x : Plane => μ i t x • x) volume) ∧
        ellMinus / 2 < ‖separation μ t‖ ∧ ‖separation μ t‖ < 2 * ellPlus := by
  let c (i : Fin 2) : Plane := ∫ y : Plane, μ₀ i y • y
  have hc (i : Fin 2) : centers μ i 0 = c i :=
    IntervalCentroidTransport.centroid_initial hT.le hflow (htransport i)
  have hr : 0 < r := hρ.1.trans_lt (hρ.2.trans hRr)
  have hInitial : ∀ i x, x ∈ Metric.closedBall (c i) r → (0, x) ∈ S := by
    intro i x hx
    apply hTube 0 ⟨le_rfl, hT.le⟩ i x
    rw [hc i]
    exact Metric.closedBall_subset_closedBall (by linarith only [hr]) hx
  obtain ⟨σ, hσ, hσT, U, hU, hspeed⟩ :=
    LocalExteriorFieldBounds.exists_local_physical_speed hT strengths hflow htransport
      h1 hTop c r hS hV.continuousOn hInitial hfield
  have hd₀ : separation μ 0 = c 0 - c 1 := by
    change centers μ 0 0 - centers μ 1 0 = c 0 - c 1
    rw [hc 0, hc 1]
  have hstrict : ellMinus / 2 < ‖c 0 - c 1‖ ∧ ‖c 0 - c 1‖ < 2 * ellPlus := by
    have hPlus : 0 < ellPlus := hMinus.trans_le hOrder
    rw [hd₀] at hinitSep
    constructor <;> linarith only [hinitSep.1, hinitSep.2, hMinus, hPlus]
  obtain ⟨τ, hτ, _, hτT, hg⟩ := ShortTimePairGeometry.exists_of_local_speed
    hσ hσT hρ hRr hU hflow htransport h1 hTop hpos hmass hsupport hspeed hstrict
  refine ⟨⟨τ, hτ.le, hτT⟩, hτ, ?_, ?_⟩
  · intro t ht
    have hh := hg t ht
    exact ⟨fun i => (hh.1 i).2, hh.2.1.le, hh.2.2.le⟩
  · intro t ht
    have hh := hg t ht
    exact ⟨fun i => (hh.1 i).1, hh.2⟩

end EulerLean.Patch.InitialPairGeometryInterval

import EulerLean.Patch.TransportedCentroidContinuity
import EulerLean.Patch.ContinuousCompactExteriorExtension
import EulerLean.Patch.ClusterCorrectedTransport
import EulerLean.Patch.CarrierFieldLocalization
import EulerLean.Patch.CompactStreamClusterFlow

/-!
# Compact exterior streams from the actual stopped rough flow

Actual original transport gives strong L1 density classes. A stopped
own-centroid carrier gives genuine first moments and centroid continuity,
without an original velocity bound. Thus the moving compact tube and its
compact smooth stream extension are constructed without assuming center
AC, a prescribed stream, global original-field regularity or a new flow.
Only the stated stopped carrier and separation are used for this step.
-/

noncomputable section
namespace EulerLean.Patch.StoppedExteriorFlowLocalization

open Set Filter MeasureTheory Euler ClusterCorrectedTransport
open scoped ENNReal Topology

theorem exists_compact_stream {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T R r ell : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hr : 0 < r)
    (hell : 0 < ell) (hrl : r ≤ ell / 16)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1)
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖)
    {V : ℝ × Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V S)
    (hdiv : ∀ p ∈ S,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (p.1, z)) p.2).toLinearMap = 0)
    (hTube : ClusterSupportTube.tube (centers μ) T (2 * r) ⊆ S) :
    ∃ (Pe : ℝ × Plane → ℝ) (N : Set (ℝ × Plane)),
      ContDiff ℝ (⊤ : ℕ∞) Pe ∧ HasCompactSupport Pe ∧ IsOpen N ∧
      ClusterSupportTube.tube (centers μ) T r ⊆ N ∧ N ⊆ S ∧
      EqOn (StreamTestDerivatives.streamTest Pe) V N := by
  have hb (i : ι) : ContinuousOn (centers μ i) (Icc (0 : ℝ) T) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact TransportedCentroidContinuity.continuous_centroid hR hflow (htransport i)
      (h1 i) (hTop i) (hmass i) (fun t ht => hsupport t ht i)
  obtain ⟨Pe, W, N, hPe, hcPe, hWdef, _, _, _, _, hN, hTubeN, hNS, heq, _⟩ :=
    ContinuousCompactExteriorExtension.exists_compact_exterior hT hr hell hrl hb hsep hS hV hdiv hTube
  exact ⟨Pe, N, hPe, hcPe, hN, hTubeN, hNS, hWdef ▸ heq⟩

/-- The actual stopped rough flow constructs a compact-stream auxiliary
canonical flow, and the SAME current densities are exactly transported by
it. Every qualitative flow and field certificate is a conclusion. -/
theorem exists_localized_flow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T R r ell : ℝ} (hT : 0 < T) (hR : 0 ≤ R) (hRr : R ≤ r) (hr : 0 < r)
    (hell : 0 < ell) (hrl : r ≤ ell / 16)
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1)
    (hμ : ∀ i, AEMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖)
    {V : ℝ × Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V S)
    (hdiv : ∀ p ∈ S,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (p.1, z)) p.2).toLinearMap = 0)
    (hTube : ClusterSupportTube.tube (centers μ) T (2 * r) ⊆ S)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V (t, x)) :
    ∃ (Pe : ℝ × Plane → ℝ) (N : Set (ℝ × Plane)),
      ContDiff ℝ (⊤ : ℕ∞) Pe ∧ HasCompactSupport Pe ∧ IsOpen N ∧
      ClusterSupportTube.tube (centers μ) T r ⊆ N ∧ N ⊆ S ∧
      EqOn (StreamTestDerivatives.streamTest Pe) V N ∧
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
  obtain ⟨Pe, N, hPe, hcPe, hN, hTubeN, hNS, heq⟩ :=
    exists_compact_stream hT.le hR hr hell hrl hflow htransport h1 hTop hmass hsupport hsep hS hV hdiv hTube
  have hagree := CarrierFieldLocalization.field_agreement_of_carrier
    hμ hsupport hRr hN hTubeN heq hfield
  exact ⟨Pe, N, hPe, hcPe, hN, hTubeN, hNS, heq,
    CompactStreamClusterFlow.exists_regularFlow_and_transport hT ε hflow htransport h1 hTop hpos hμ hPe hcPe hagree⟩

end EulerLean.Patch.StoppedExteriorFlowLocalization

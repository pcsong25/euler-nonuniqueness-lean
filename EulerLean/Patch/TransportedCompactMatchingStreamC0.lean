import EulerLean.Patch.ClusterCompactMatchingStreamC0
import EulerLean.Patch.IntervalCentroidTransport
import EulerLean.Patch.ClusterVarianceDynamics
import EulerLean.Patch.ClusterCorrectedTransport

/-!
# ONE matching compact stream from the actual transported finite family

Source: the auxiliary stream construction used by Section7, PDF pp.24,
76--80. SAME original RLF/exact transport and initial L1 compact data
first derive every raw centroid's CLOSED continuity. The proved common
spatial cutoff construction is then applied ONCE to the actual exterior
u minus the canonical field of the ENTIRE modeled finite family.

Closed spatial field data on4r and the fixed separation construct one
compact scalar, one common spatial compact carrier, genuine continuous
spatial first/second derivatives and CLOSED matching of field/actual
spatial Jacobian on EVERY3r receiver. No stream, center continuity,
matching certificate, time extension or assigned derivative is supplied.
The source field regularity/separation remain honest stopped hypotheses;
no bound, support improvement, or auxiliary Euler transport is asserted.
The cutoff's genuine curl away from the matching receivers is retained.
-/

noncomputable section
namespace EulerLean.Patch.TransportedCompactMatchingStreamC0
open Set Filter MeasureTheory Euler ClusterCorrectedTransport
open scoped ENNReal Topology

theorem exists_compact_stream {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T r ell : ℝ} (hT : 0 < T) (hr : 0 < r) (hrl : r ≤ ell / 16)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖)
    (hC : ∀ i, ContinuousOn (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4 * r)})
    (hSlice : ∀ i t, t ∈ Icc (0 : ℝ) T →
      ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t)
        (Metric.ball (centers μ i t) (4 * r)))
    (hG : ∀ i, ContinuousOn
      (fun p : ℝ × Plane => fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u p.1) p.2)
      {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4 * r)})
    (hdiv : ∀ i t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ i t) (4 * r),
      LinearMap.trace ℝ Plane (fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t) x).toLinearMap = 0) :
    ∃ (P : ℝ × Plane → ℝ) (B : Set Plane),
      Continuous P ∧ (∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t, x))) ∧
      Continuous (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1, x)) p.2) ∧
      Continuous (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1, x))) p.2) ∧
      HasCompactSupport P ∧ IsCompact B ∧ (∀ t x, x ∉ B → P (t, x) = 0) ∧
      ∀ i t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.closedBall (centers μ i t) (3 * r),
        perp (gradient (fun z => P (t, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u t x ∧
        fderiv ℝ (fun z => perp (gradient (fun y => P (t, y)) z)) x =
          fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t) x := by
  have hb (i : ι) : ContinuousOn (centers μ i) (Icc (0 : ℝ) T) := by
    change ContinuousOn (TransportMoment.centroid (μ i)) (Icc (0 : ℝ) T)
    exact (IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
      (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed).2.1.continuousOn.mono Icc_subset_uIcc
  obtain ⟨P, N, B, hP, hPs, hDP, hHP, hcomp, hB, hPB, _hN, hKN, _hNS, hmatch⟩ :=
    ClusterCompactMatchingStreamC0.exists_compact_stream hT.le (by positivity : 0 < 4 * r)
      (by linarith : 3 * r < 4 * r) (by linarith : 2 * (4 * r) < ell)
      hb hsep hC hSlice hG hdiv
  refine ⟨P, B, hP, hPs, hDP, hHP, hcomp, hB, hPB, ?_⟩
  intro i t ht x hx
  exact hmatch (t, x) (hKN i t ht x hx) ht

end EulerLean.Patch.TransportedCompactMatchingStreamC0

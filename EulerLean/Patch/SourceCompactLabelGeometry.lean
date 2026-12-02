import EulerLean.Patch.SourceEssentialSupport
import EulerLean.Patch.IntervalAdaptedMomentTransport
import EulerLean.Patch.TransportedSupportRadiusRate
import EulerLean.Patch.CompactLabelScalarMaximum

/-!
# Actual essential labels and adapted parameter geometry

Source: the stopped compact support argument, PDF page 80. The true
initial density-measure support supplies the nonempty compact labels.
Actual MP transport and genuine joint continuity promote the current
essential stopped bound to ALL such labels. Actual centroid transport
and the Omega primitive supply the AC parameter path. Separation puts
the entire compact label image in the original open scalar domain,
including center labels. No all-label containment or parameter AC is
assumed. A continuous classical representative must still be supplied
by the actual bounded-vorticity flow construction.
-/

noncomputable section
namespace EulerLean.Patch.SourceCompactLabelGeometry

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
  AdaptedParameterScalar CompactLabelScalarMaximum SourceEssentialSupport
open scoped ENNReal Topology

theorem geometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T r ell R : ℝ} (hT : 0 < T) (hell : 0 < ell) (hrl : r ≤ ell / 16) (hRr : R < r)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hX : ContinuousOn (Function.uncurry X) (Icc (0 : ℝ) T ×ˢ univ))
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T) :
    let a := parameterPath (centers μ) (TransportedSupportRadiusRate.angle Ω) Ω
    AbsolutelyContinuousOnInterval a 0 T ∧
      ∀ i, IsCompact (essentialSupport (μ₀ i)) ∧ (essentialSupport (μ₀ i)).Nonempty ∧
        (∀ᵐ x ∂(volume : Measure Plane), x ∉ essentialSupport (μ₀ i) → μ₀ i x = 0) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ essentialSupport (μ₀ i),
          X t x ∈ Metric.closedBall (centers μ i t) R ∧ (a t, X t x) ∈ domain i univ) ∧
        IsCompact (tube a X T (essentialSupport (μ₀ i))) := by
  let a := parameterPath (centers μ) (TransportedSupportRadiusRate.angle Ω) Ω
  have hb (i : ι) : AbsolutelyContinuousOnInterval (centers μ i) 0 T :=
    (IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
      (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed).2.1
  have hθ : AbsolutelyContinuousOnInterval (TransportedSupportRadiusRate.angle Ω) 0 T :=
    (hΩ.continuousOn.intervalIntegrable).absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have ha : AbsolutelyContinuousOnInterval a 0 T := IntervalAdaptedMomentTransport.ac_parameterPath hT hb hθ hΩ
  have hXslice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Continuous (X t) := by
    rw [← continuousOn_univ]
    exact hX.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩)
  refine ⟨ha, ?_⟩
  intro i
  obtain ⟨Ri, hRi, hsi⟩ := TransportMoment.exists_initial_radius (hc i)
  have hs0 : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) Ri → μ₀ i x = 0 := by
    filter_upwards [] with x
    intro hn
    by_contra hne
    exact hn (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using (hsi x hne).le))
  have hK := initial_support_properties (h1 i) (hpos i) (hmass i) hs0
  have hlabels := all_labels_mem_closedBall hflow (htransport i) (h1 i).aestronglyMeasurable hXslice
    (centers μ i) (fun t ht => hs t ht i)
  have hXK : ContinuousOn (Function.uncurry X) (Icc (0 : ℝ) T ×ˢ essentialSupport (μ₀ i)) :=
    hX.mono (prod_mono_right (subset_univ _))
  refine ⟨hK.1, hK.2.1, hK.2.2.1, ?_, isCompact_tube hT.le hK.1 ha hXK⟩
  intro t ht x hx
  have hstop := hlabels t ht x hx
  refine ⟨hstop, ?_⟩
  apply mem_domain_of_separation i hell hrl (hsep t ht i)
  · exact (show ‖X t x - centers μ i t‖ ≤ R from by simpa only [Metric.mem_closedBall, dist_eq_norm] using hstop).trans_lt hRr
  · exact mem_univ _
  · exact mem_univ _

end EulerLean.Patch.SourceCompactLabelGeometry

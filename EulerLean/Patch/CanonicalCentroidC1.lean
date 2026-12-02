import EulerLean.Patch.IntervalCentroidTransport
import EulerLean.Patch.TransportedClusterCanonicalRegularity
import EulerLean.Foundation.MovingL1CarrierIntegral
import EulerLean.Euler.PlanarACIntegralEquation
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Actual interior C1 centroids from original canonical transport

Source PDF pp.32,75, the centroid-average direction used in (4.5)/(7.1).
The SAME original canonical RLF transports total Omega and the tag.
Initial total one/top derive actual joint canonical C0 and finite speed;
initial tag L1/compact support and joint AE measurability derive genuine
centroid AC/AE jets and weighted integrability. A derived coarse carrier
and the actual strong L1 classes give C0 of the true velocity average.
Actual AC FTC then gives the TRUE centroid derivative at EVERY interior
time and interior C1. No incoming centroid ODE, geometry, derivative,
velocity/rate continuity or endpoint jet is assumed.
-/

noncomputable section
namespace EulerLean.Patch.CanonicalCentroidC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem centroid_c1 {T : ℝ} (hT : 0 < T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
    ContinuousOn (centroidRate μ (fun t => canonicalVelocity (Ω t))) (Icc 0 T) ∧
      AbsolutelyContinuousOnInterval (centroid μ) 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x : Plane => μ t x • canonicalVelocity (Ω t) x) volume) ∧
      (∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (centroid μ)
        (∫ x : Plane, μ t x • canonicalVelocity (Ω t) x) t) ∧
      ContDiffOn ℝ 1 (centroid μ) (Ioo 0 T) := by
  have hu0 := TransportedClusterCanonicalRegularity.source_field_inputs (ι := Unit) hT.le
    (fun _ => (1 : ℝ)) (μ := fun _ => Ω) (μ₀ := fun _ => Ω₀) hflow
    (fun _ => hΩtr) (fun _ => hΩ1) (fun _ => hΩTop)
  have he : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => Ω)=Ω := by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hu0
  obtain ⟨hu,U,hU,A,hA,C,hC,_,hspeed,_⟩ := hu0
  have huAE : AEStronglyMeasurable (fun p : ℝ × Plane => canonicalVelocity (Ω p.1) p.2)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [←Measure.prod_restrict,Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hTransport := IntervalCentroidTransport.centroid_transport hT hflow htr h1 hc hμ huAE hU hspeed
  obtain ⟨R,hR,hs⟩ := IntervalCentroidTransport.coarse_support hT hflow htr hc hU hspeed
  have hm (t : Icc (0 : ℝ) T) : MemLp (μ t) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr
      (memLp_one_iff_integrable.mpr h1) t t.property).1
  have hmc : Continuous (fun t : Icc (0 : ℝ) T => (hm t).toLp (μ t)) :=
    Flow.RegularFlowStrongTransport.continuous_toLp_one hflow htr (memLp_one_iff_integrable.mpr h1)
  have hsc (t : Icc (0 : ℝ) T) : ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (0 : Plane) R → μ t y=0 :=
    (hs t t.property).mono (fun y hy hn => hy (fun hin => hn (Metric.ball_subset_closedBall hin)))
  have huc : Continuous (fun p : Icc (0 : ℝ) T × Plane => canonicalVelocity (Ω p.1) p.2) :=
    hu.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property,mem_univ _⟩)
  have hMean := MovingL1CarrierIntegral.continuous_weighted (isCompact_closedBall (0 : Plane) R)
    (fun t : Icc (0 : ℝ) T => μ t) hm hmc hsc (fun t x => canonicalVelocity (Ω t) x) huc
  have hRate : ContinuousOn (centroidRate μ (fun t => canonicalVelocity (Ω t))) (Icc 0 T) :=
    continuousOn_iff_continuous_domRestrict.mpr hMean.2
  have hRateO := hRate.mono Ioo_subset_Icc_self
  have hFTC := PlanarACIntegralEquation.eq_integral hT.le hTransport.2.1 hTransport.1 hTransport.2.2.1
  have hD (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : HasDerivAt (centroid μ)
      (centroidRate μ (fun t => canonicalVelocity (Ω t)) t) t := by
    have hiT : IntervalIntegrable (centroidRate μ (fun t => canonicalVelocity (Ω t))) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hTransport.1
    have hi := hiT.mono_set (by
      rw [uIcc_of_le ht.1.le,uIcc_of_le hT.le]
      exact Icc_subset_Icc le_rfl ht.2.le)
    have hI := intervalIntegral.integral_hasDerivAt_right hi
      (hRateO.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hRateO.continuousAt (isOpen_Ioo.mem_nhds ht))
    apply (hI.const_add (centroid μ 0)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact hFTC s hs
  refine ⟨hRate,hTransport.2.1,fun t ht => hMean.1 ⟨t,ht⟩,hD,?_⟩
  exact (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
    ⟨fun t ht => (hD t ht).differentiableAt.differentiableWithinAt,
      hRateO.congr (fun t ht => (hD t ht).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn t ht))⟩

end EulerLean.Patch.CanonicalCentroidC1

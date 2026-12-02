import EulerLean.Patch.SpaceTimeScalarTransport
import EulerLean.Patch.LogEnergyCancellation

/-!
# Genuine global-stream exterior energy cancellation

For an actual globally joint-C1 exterior stream whose perpendicular
gradient is the actual transport field minus its canonical self field,
the two proved material FTC laws cancel their transport terms. The
corrected kinetic energy has rate minus the actual weighted partial-time
derivative. This is a global-stream calculus result; a source stream on
local open tubes still requires a genuine extension/jet-agreement argument.
The centroid, point Hamiltonian, and rigid-frame corrections are separate.
-/

noncomputable section

namespace EulerLean.Patch.ExteriorEnergyCancellation

open Set Filter MeasureTheory Euler LogPotentialGradient TransportMoment LogEnergyCancellation
open scoped ENNReal Topology

def correctedEnergy (P : ℝ × Plane → ℝ) (ω : ℝ → Plane → ℝ) (t : ℝ) : ℝ :=
  kineticEnergy (ω t) - SpaceTimeScalarTransport.moment P ω t

def partialTimeRate (P : ℝ × Plane → ℝ) (ω : ℝ → Plane → ℝ) (t : ℝ) : ℝ :=
  -(∫ x : Plane, ω t x * SpaceTimeScalarTransport.timeDerivative P (t, x))

/-- Both rates are actual integrals with their prior integrability
proofs. The genuine stream cross identity gives their difference. -/
theorem rate_difference_eq_ae {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hω : AEStronglyMeasurable (Function.uncurry ω) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hstream : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane,
      perp (gradient (fun y : Plane => P (t, y)) x) = exteriorField ω u t x) :
    (fun t => externalRate ω u t - SpaceTimeScalarTransport.rate P ω u t)
      =ᵐ[timeMeasure] partialTimeRate P ω := by
  obtain ⟨R, _, hs⟩ := coarse_support hflow htransport hc hU hspeed
  have hu' := hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at hu'
  have hsplit := SpaceTimeScalarTransport.rate_eq_time_add_space_ae hP hflow htransport
    (memLp_one_iff_integrable.mp h1) hc hω hu hU hspeed
  filter_upwards [hu'.prodMk_left, hsplit, ae_restrict_mem measurableSet_Icc] with t hut hst ht
  have hclosed : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → ω t x = 0 := by
    filter_upwards [hs t ht] with x hx
    exact fun hout => hx (fun hin => hout (Metric.ball_subset_closedBall hin))
  have hw := (Invariants.memLp_iff_at_every_time hflow htransport 1 t ht).mpr h1
  have hwt := (Invariants.memLp_iff_at_every_time hflow htransport ⊤ t ht).mpr hTop
  have hPs : ContDiff ℝ 1 (fun x : Plane => P (t, x)) :=
    hP.comp (contDiff_const.prodMk contDiff_id)
  have hcross := stream_cross_integrability (v := u t) hw hwt hclosed hut (hspeed t ht)
    hPs (hstream t ht)
  have hx : (∫ x : Plane, ω t x * SpaceTimeScalarTransport.spatialDerivative P (t, x) (u t x)) =
      externalRate ω u t := by
    simp_rw [SpaceTimeScalarTransport.spatialDerivative_eq_fderiv hP]
    exact hcross.2.2
  change externalRate ω u t - SpaceTimeScalarTransport.rate P ω u t = partialTimeRate P ω t
  rw [hst, hx]
  unfold partialTimeRate
  ring

/-- The corrected actual kinetic energy is AC and satisfies the source
exterior-work cancellation with an actual every-time initial FTC identity. -/
theorem correctedEnergy_transport {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hz : (∫ x : Plane, ω₀ x) = 0)
    (hω : AEStronglyMeasurable (Function.uncurry ω) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hstream : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane,
      perp (gradient (fun y : Plane => P (t, y)) x) = exteriorField ω u t x) :
    Integrable (fun p : ℝ × Plane => ω p.1 p.2 * SpaceTimeScalarTransport.timeDerivative P p)
        (timeMeasure.prod (volume : Measure Plane)) ∧
      Integrable (partialTimeRate P ω) timeMeasure ∧
      AbsolutelyContinuousOnInterval (correctedEnergy P ω) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (correctedEnergy P ω) (partialTimeRate P ω t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x : Plane => ω t x * P (t, x)) volume ∧
        Integrable (fun x : Plane => ‖canonicalVelocity (ω t) x‖ ^ 2) volume ∧
        correctedEnergy P ω t = kineticEnergy ω₀ - (∫ x : Plane, ω₀ x * P (0, x)) +
          ∫ s in 0..t, partialTimeRate P ω s := by
  have hm := SpaceTimeScalarTransport.moment_transport hP hflow htransport
    (memLp_one_iff_integrable.mp h1) hc hω hu hU hspeed
  have hk := kineticEnergy_transport hflow htransport h1 hTop hc hz hu hU hspeed
  have he := rate_difference_eq_ae hP hflow htransport h1 hTop hc hω hu hU hspeed hstream
  have hr : Integrable (partialTimeRate P ω) timeMeasure := hm.1.integral_prod_left.neg
  have hprim (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (∫ s in 0..t, partialTimeRate P ω s) =
      (∫ s in 0..t, externalRate ω u s) - ∫ s in 0..t, SpaceTimeScalarTransport.rate P ω u s := by
    have hμ : (volume : Measure ℝ).restrict (Icc 0 t) ≤ timeMeasure :=
      Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl
    have hki := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hk.1.mono_measure hμ)
    have hmi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hm.2.2.1.mono_measure hμ)
    calc
      _ = ∫ s in 0..t, externalRate ω u s - SpaceTimeScalarTransport.rate P ω u s := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae (he.filter_mono (ae_mono (Measure.restrict_mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl))).symm
      _ = _ := intervalIntegral.integral_sub hki hmi
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : correctedEnergy P ω t =
      kineticEnergy ω₀ - (∫ x : Plane, ω₀ x * P (0, x)) + ∫ s in 0..t, partialTimeRate P ω s := by
    unfold correctedEnergy
    rw [(hk.2.2.2.2 t ht).2.2, (hm.2.2.2.2.2 t ht).2, hprim t ht]
    ring
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hr heq
  exact ⟨hm.1, hr, hac, hd, fun t ht =>
    ⟨(hm.2.2.2.2.2 t ht).1, (hk.2.2.2.2 t ht).1, heq t ht⟩⟩

end EulerLean.Patch.ExteriorEnergyCancellation

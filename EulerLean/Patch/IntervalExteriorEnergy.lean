import EulerLean.Patch.IntervalLogTransport
import EulerLean.Patch.SupportedExteriorEnergyCancellation
import EulerLean.Patch.CenteredDensityEstimate

/-!
# Actual local-stream exterior energy cancellation on [0,T]

The original physical kinetic and scalar material FTCs are subtracted
after genuine slice integrability and actual mixed-work cancellation.
The exterior field remains u-canonical(omega). A compact scalar extension
preserves the ORIGINAL local scalar and its full first jet on the actual
support tube. Only per-time weighted partial-derivative integrability is
asserted here; no product-space partial-derivative L1 certificate is claimed.
-/

noncomputable section
namespace EulerLean.Patch.IntervalExteriorEnergy

open Set Filter MeasureTheory Euler TransportMoment LogEnergyCancellation ExteriorEnergyCancellation
open scoped ENNReal Topology

/-- The actual partial-time derivative is continuous in space. Genuine
bounded compact essential support gives its weighted L1 at EVERY slice. -/
theorem partialTimeDensity_integrable {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {w : Plane → ℝ} (hTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0) (t : ℝ) :
    Integrable (fun x : Plane => w x * SpaceTimeScalarTransport.timeDerivative P (t, x)) volume := by
  have hc : Continuous (fun x : Plane => SpaceTimeScalarTransport.timeDerivative P (t, x)) :=
    ((hP.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  exact CenteredDensityEstimate.integrable_weighted hTop hs hc.continuousOn

/-- Genuine integrable slices justify the original full time-plus-space
split. The stream relation is required only on nonzero actual vorticity. -/
theorem rate_difference_eq_ae {T : ℝ} (hT : 0 < T) {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hstream : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane), ω t x ≠ 0 →
      perp (gradient (fun y : Plane => P (t, y)) x) = exteriorField ω u t x) :
    (fun t => externalRate ω u t - SpaceTimeScalarTransport.rate P ω u t)
      =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)] partialTimeRate P ω := by
  obtain ⟨R, _, hp⟩ := IntervalLogTransport.memLp_support_mass hT hflow htransport h1 hTop hc hU hspeed
  filter_upwards [hu.prodMk_left, ae_restrict_mem measurableSet_Icc] with t hut ht
  have hpt := hp t ht
  have hiPt := partialTimeDensity_integrable hP hpt.2.1 hpt.2.2.1 t
  have hPs : ContDiff ℝ 1 (fun x : Plane => P (t, x)) := hP.comp (contDiff_const.prodMk contDiff_id)
  have hcross := SupportedExteriorEnergyCancellation.stream_cross_integrability_supported
    (v := u t) hpt.1 hpt.2.1 hpt.2.2.1 hut (hspeed t ht) hPs (hstream t ht)
  have hiSpace : Integrable (fun x : Plane => ω t x *
      SpaceTimeScalarTransport.spatialDerivative P (t, x) (u t x)) volume := by
    simpa only [SpaceTimeScalarTransport.spatialDerivative_eq_fderiv hP] using hcross.2.1
  have hx : (∫ x : Plane, ω t x * SpaceTimeScalarTransport.spatialDerivative P (t, x) (u t x)) =
      externalRate ω u t := by
    simpa only [SpaceTimeScalarTransport.spatialDerivative_eq_fderiv hP, externalRate, exteriorField] using hcross.2.2
  have hsplit : SpaceTimeScalarTransport.rate P ω u t =
      (∫ x : Plane, ω t x * SpaceTimeScalarTransport.timeDerivative P (t, x)) + externalRate ω u t := by
    change (∫ x : Plane, SpaceTimeScalarTransport.materialDensity P ω u (t, x)) = _
    simp_rw [SpaceTimeScalarTransport.materialDensity_eq_sum]
    rw [integral_add hiPt hiSpace, hx]
  rw [hsplit]
  unfold partialTimeRate
  ring

/-- Original-time global-C1 helper with only the support-weighted stream
relation. The partial-time rate L1 follows from the two ACTUAL material
rates, not from an unproved joint partial-derivative integrability claim. -/
theorem correctedEnergy_transport {T : ℝ} (hT : 0 < T) {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hz : (∫ x : Plane, ω₀ x) = 0)
    (hω : AEStronglyMeasurable (Function.uncurry ω)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hstream : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane), ω t x ≠ 0 →
      perp (gradient (fun y : Plane => P (t, y)) x) = exteriorField ω u t x) :
    Integrable (partialTimeRate P ω) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval (correctedEnergy P ω) 0 T ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (correctedEnergy P ω) (partialTimeRate P ω t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x : Plane => ω t x * P (t, x)) volume ∧
        Integrable (fun x : Plane => ω t x * SpaceTimeScalarTransport.timeDerivative P (t, x)) volume ∧
        Integrable (fun x : Plane => ‖canonicalVelocity (ω t) x‖ ^ 2) volume ∧
        correctedEnergy P ω t = kineticEnergy ω₀ - (∫ x : Plane, ω₀ x * P (0, x)) +
          ∫ s in 0..t, partialTimeRate P ω s := by
  have hm := IntervalScalarTransport.moment_transport hT hP hflow htransport
    (memLp_one_iff_integrable.mp h1) hc hω hu hU hspeed
  have hk := IntervalLogTransport.kineticEnergy_transport hT hflow htransport h1 hTop hc hz hu hU hspeed
  have he := rate_difference_eq_ae hT hP hflow htransport h1 hTop hc hu hU hspeed hstream
  have hr : Integrable (partialTimeRate P ω) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    (hk.1.sub hm.1).congr he
  have hprim (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : (∫ s in 0..t, partialTimeRate P ω s) =
      (∫ s in 0..t, externalRate ω u s) - ∫ s in 0..t, SpaceTimeScalarTransport.rate P ω u s := by
    have hμ : (volume : Measure ℝ).restrict (Icc 0 t) ≤ (volume : Measure ℝ).restrict (Icc 0 T) :=
      Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl
    have hki := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hk.1.mono_measure hμ)
    have hmi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hm.1.mono_measure hμ)
    calc
      _ = ∫ s in 0..t, externalRate ω u s - SpaceTimeScalarTransport.rate P ω u s := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae (he.filter_mono (ae_mono (Measure.restrict_mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl))).symm
      _ = _ := intervalIntegral.integral_sub hki hmi
  have hFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : correctedEnergy P ω t =
      kineticEnergy ω₀ - (∫ x : Plane, ω₀ x * P (0, x)) + ∫ s in 0..t, partialTimeRate P ω s := by
    unfold correctedEnergy
    rw [(hk.2.2.2.2 t ht).2.2, (hm.2.2.2 t ht).2, hprim t ht]
    ring
  obtain ⟨hac, hd⟩ := IntervalScalarTransport.regularity_of_integral_equation hT.le hr hFTC
  obtain ⟨R, _, hp⟩ := IntervalLogTransport.memLp_support_mass hT hflow htransport h1 hTop hc hU hspeed
  exact ⟨hr, hac, hd, fun t ht => ⟨(hm.2.2.2 t ht).1,
    partialTimeDensity_integrable hP (hp t ht).2.1 (hp t ht).2.2.1 t, (hk.2.2.2.2 t ht).1, hFTC t ht⟩⟩

/-- The ACTUAL local scalar suffices on an open neighborhood of one
compact support tube. The genuine extension transfers weighted values,
full first jets, per-time L1 and the entire original-time FTC back to P.
The physical stream relation remains support-only throughout. -/
theorem correctedEnergy_transport_local {T : ℝ} (hT : 0 < T)
    {P : ℝ × Plane → ℝ} {K S : Set (ℝ × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hz : (∫ x : Plane, ω₀ x) = 0)
    (hω : AEStronglyMeasurable (Function.uncurry ω)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane), ω t x ≠ 0 → (t, x) ∈ K)
    (hstream : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane), ω t x ≠ 0 →
      perp (gradient (fun y : Plane => P (t, y)) x) = exteriorField ω u t x) :
    Integrable (partialTimeRate P ω) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval (correctedEnergy P ω) 0 T ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (correctedEnergy P ω) (partialTimeRate P ω t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x : Plane => ω t x * P (t, x)) volume ∧
        Integrable (fun x : Plane => ω t x * SpaceTimeScalarTransport.timeDerivative P (t, x)) volume ∧
        Integrable (fun x : Plane => ‖canonicalVelocity (ω t) x‖ ^ 2) volume ∧
        correctedEnergy P ω t = kineticEnergy ω₀ - (∫ x : Plane, ω₀ x * P (0, x)) +
          ∫ s in 0..t, partialTimeRate P ω s := by
  obtain ⟨Pe, N, hPe, _, _, hN, hKN, _, heq, hjet⟩ :=
    CompactScalarExtension.exists_spacetime_extension hK hS hKS hP
  have hstreamPe : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane), ω t x ≠ 0 →
      perp (gradient (fun y : Plane => Pe (t, y)) x) = exteriorField ω u t x := by
    intro t ht
    filter_upwards [hTube t ht, hstream t ht] with x hx hv
    intro hn
    rw [SupportedExteriorEnergyCancellation.gradient_slice_eq_of_eqOn hN heq (hKN (hx hn))]
    exact hv hn
  obtain ⟨hrPe, _, _, hallPe⟩ := correctedEnergy_transport hT hPe hflow htransport
    h1 hTop hc hz hω hu hU hspeed hstreamPe
  have hval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (fun x : Plane => ω t x * Pe (t, x)) =ᵐ[volume] (fun x => ω t x * P (t, x)) := by
    filter_upwards [hTube t ht] with x hx
    by_cases hn : ω t x = 0
    · simp only [hn, zero_mul]
    · rw [heq (hKN (hx hn))]
  have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (fun x : Plane => ω t x * SpaceTimeScalarTransport.timeDerivative Pe (t, x)) =ᵐ[volume]
        (fun x => ω t x * SpaceTimeScalarTransport.timeDerivative P (t, x)) := by
    filter_upwards [hTube t ht] with x hx
    by_cases hn : ω t x = 0
    · simp only [hn, zero_mul]
    · simp only [SpaceTimeScalarTransport.timeDerivative, hjet (hKN (hx hn))]
  have hrate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : partialTimeRate Pe ω t = partialTimeRate P ω t :=
    congrArg Neg.neg (integral_congr_ae (htime t ht))
  have hrateAE : partialTimeRate Pe ω =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)] partialTimeRate P ω := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hrate t ht
  have hr : Integrable (partialTimeRate P ω) ((volume : Measure ℝ).restrict (Icc 0 T)) := hrPe.congr hrateAE
  have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hinit : ω 0 =ᵐ[volume] ω₀ := by
    filter_upwards [htransport 0 ht0, hflow.trajectories] with x hx hX
    simpa only [hX.2.1] using hx
  have hval0 : (fun x : Plane => ω₀ x * Pe (0, x)) =ᵐ[volume] (fun x => ω₀ x * P (0, x)) := by
    filter_upwards [hinit, hval 0 ht0] with x hx hv
    simpa only [hx] using hv
  have henergy (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : correctedEnergy Pe ω t = correctedEnergy P ω t := by
    unfold correctedEnergy SpaceTimeScalarTransport.moment
    rw [integral_congr_ae (hval t ht)]
  have hprim (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : (∫ s in 0..t, partialTimeRate Pe ω s) =
      ∫ s in 0..t, partialTimeRate P ω s := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hrateAE.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl)))
  have hFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : correctedEnergy P ω t =
      kineticEnergy ω₀ - (∫ x : Plane, ω₀ x * P (0, x)) + ∫ s in 0..t, partialTimeRate P ω s := by
    calc
      _ = correctedEnergy Pe ω t := (henergy t ht).symm
      _ = _ := (hallPe t ht).2.2.2
      _ = _ := by rw [integral_congr_ae hval0, hprim t ht]
  obtain ⟨hac, hd⟩ := IntervalScalarTransport.regularity_of_integral_equation hT.le hr hFTC
  exact ⟨hr, hac, hd, fun t ht => ⟨(hallPe t ht).1.congr (hval t ht),
    (hallPe t ht).2.1.congr (htime t ht), (hallPe t ht).2.2.1, hFTC t ht⟩⟩

end EulerLean.Patch.IntervalExteriorEnergy

import EulerLean.Patch.ExteriorEnergyCancellation
import EulerLean.Patch.CompactScalarExtension

/-!
# Actual exterior energy cancellation on the true support tube

The physical transport velocity and RLF remain unchanged. An actual stream
relation is required only where the actual transported density is nonzero,
with per-time AE exceptional sets. The local scalar is extended by the
proved compact cutoff; genuine value/first-jet agreement then transfers
all weighted integrabilities and every-time FTC back to the original scalar.
No global exterior-stream relation, divergence assertion for a cutoff field,
or desired transport law is assumed.
-/

noncomputable section
namespace EulerLean.Patch.SupportedExteriorEnergyCancellation

open Set Filter MeasureTheory Measure Euler LogPotentialGradient TransportMoment
open LogEnergyCancellation ExteriorEnergyCancellation
open scoped ENNReal Topology

/-- Genuine weighted static cross cancellation needs the stream relation
only on nonzero density; the complement contributes literal zero. -/
theorem stream_cross_integrability_supported {w : Plane → ℝ}
    (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0)
    {v : Plane → Plane} (hv : AEStronglyMeasurable v volume)
    {U : ℝ} (hspeed : ∀ x : Plane, ‖v x‖ ≤ U)
    {P : Plane → ℝ} (hP : ContDiff ℝ 1 P)
    (hstream : ∀ᵐ x ∂(volume : Measure Plane), w x ≠ 0 →
      perp (gradient P x) = v x - canonicalVelocity w x) :
    Integrable (fun x : Plane => w x * (fderiv ℝ P x) (canonicalVelocity w x)) volume ∧
      Integrable (fun x : Plane => w x * (fderiv ℝ P x) (v x)) volume ∧
      (∫ x : Plane, w x * (fderiv ℝ P x) (v x)) =
        -(∫ x : Plane, w x * (fderiv ℝ (potential w) x) (v x - canonicalVelocity w x)) := by
  have hi := (split_integrability h1 hTop hs hv hspeed).2.2
  have he : ∀ᵐ x ∂(volume : Measure Plane),
      w x * (fderiv ℝ P x) (canonicalVelocity w x) =
        -(w x * (fderiv ℝ (potential w) x) (v x - canonicalVelocity w x)) ∧
      w x * (fderiv ℝ P x) (v x) =
        -(w x * (fderiv ℝ (potential w) x) (v x - canonicalVelocity w x)) := by
    filter_upwards [hstream] with x hx
    by_cases hz : w x = 0
    · simp only [hz, zero_mul, neg_zero, and_self]
    · have hc := stream_cross_identity h1 hTop hs
        ((hP.differentiable (by norm_num) x).hasFDerivAt) (hx hz)
      have hd : (fderiv ℝ P x) (v x) = (fderiv ℝ P x) (canonicalVelocity w x) := by
        have hh := hc.2
        rw [map_sub] at hh
        linarith
      rw [hd, hc.1]
      constructor <;> ring
  exact ⟨hi.neg.congr (he.mono fun _ hx => hx.1.symm),
    hi.neg.congr (he.mono fun _ hx => hx.2.symm),
    (integral_congr_ae (he.mono fun _ hx => hx.2)).trans (integral_neg _)⟩

/-- The actual global-C1 helper retains only the support-weighted stream relation. -/
theorem rate_difference_eq_ae {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hω : AEStronglyMeasurable (Function.uncurry ω) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hstream : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane), ω t x ≠ 0 →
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
  have hcross := stream_cross_integrability_supported (v := u t) hw hwt hclosed hut (hspeed t ht)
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
    (hstream : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane), ω t x ≠ 0 →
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



/-- Joint measurability of the ACTUAL density and a measurable tube justify
passing the per-time AE support statement to a true product-AE statement. -/
theorem ae_support_tube {ω : ℝ → Plane → ℝ} {K : Set (ℝ × Plane)}
    (hK : MeasurableSet K)
    (hω : AEStronglyMeasurable (Function.uncurry ω) WeakEquation.spacetimeVolume)
    (hTube : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      ω t x ≠ 0 → (t, x) ∈ K) :
    ∀ᵐ p ∂(timeMeasure.prod (volume : Measure Plane)), ω p.1 p.2 ≠ 0 → p ∈ K := by
  have hω' := hω
  rw [spacetimeVolume_eq_timeMeasure_prod] at hω'
  let B : ℝ × Plane → ℝ := Kᶜ.indicator (Function.uncurry ω)
  have hB : AEStronglyMeasurable B (timeMeasure.prod (volume : Measure Plane)) :=
    hω'.indicator hK.compl
  have hzero : B =ᵐ[timeMeasure.prod (volume : Measure Plane)] 0 := by
    apply RadialMomentRate.ae_eq_of_ae_ae (g := (0 : ℝ × Plane → ℝ)) hB aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [hTube t ht] with x hx
    by_cases hin : (t, x) ∈ K
    · simp only [B, indicator_of_notMem (notMem_compl_iff.mpr hin), Pi.zero_apply]
    · have hz : ω t x = 0 := by_contra fun hn => hin (hx hn)
      have hic : (t, x) ∈ Kᶜ := hin
      simp only [B, indicator_of_mem hic, Function.uncurry, hz, Pi.zero_apply]
  filter_upwards [hzero] with p hp
  intro hn
  by_contra hout
  have hic : p ∈ Kᶜ := hout
  have hz : ω p.1 p.2 = 0 := by
    simpa only [B, indicator_of_mem hic, Function.uncurry, Pi.zero_apply] using hp
  exact hn hz

/-- Full-jet agreement on the actual measurable support transfers a weighted
differential for ANY direction. No global measurability of the local scalar
outside its genuine regularity neighborhood is required. -/
theorem weighted_fderiv_congr {P Q : ℝ × Plane → ℝ} {ω : ℝ → Plane → ℝ}
    {K : Set (ℝ × Plane)} (hK : MeasurableSet K)
    (hω : AEStronglyMeasurable (Function.uncurry ω) WeakEquation.spacetimeVolume)
    (hTube : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      ω t x ≠ 0 → (t, x) ∈ K)
    (hjet : EqOn (fderiv ℝ Q) (fderiv ℝ P) K) (d : ℝ × Plane → ℝ × Plane) :
    (fun p => ω p.1 p.2 * fderiv ℝ Q p (d p))
      =ᵐ[timeMeasure.prod (volume : Measure Plane)]
        (fun p => ω p.1 p.2 * fderiv ℝ P p (d p)) := by
  filter_upwards [ae_support_tube hK hω hTube] with p hp
  by_cases hz : ω p.1 p.2 = 0
  · simp only [hz, zero_mul]
  · rw [hjet (hp hz)]

/-- Actual local value agreement yields actual spatial-gradient agreement,
by the germ of the literal slice through the queried spacetime point. -/
theorem gradient_slice_eq_of_eqOn {P Q : ℝ × Plane → ℝ} {N : Set (ℝ × Plane)}
    (hN : IsOpen N) (heq : EqOn Q P N) {t : ℝ} {x : Plane} (hx : (t, x) ∈ N) :
    gradient (fun y : Plane => Q (t, y)) x = gradient (fun y : Plane => P (t, y)) x := by
  have he : Q =ᶠ[𝓝 (t, x)] P := by
    filter_upwards [hN.mem_nhds hx] with p hp
    exact heq hp
  have hparam : Continuous (fun y : Plane => (t, y)) := continuous_const.prodMk continuous_id
  exact (he.comp_tendsto (hparam.tendsto x)).gradient_eq

/-- Full source-local exterior cancellation. The original P is only C1 on
its actual OPEN neighborhood S of the single compact support tube K. The
stream relation is imposed solely on nonzero transported density, per time
and AE in space. All returned moments, derivatives and FTC use ORIGINAL P. -/
theorem correctedEnergy_transport_local {P : ℝ × Plane → ℝ} {K S : Set (ℝ × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hz : (∫ x : Plane, ω₀ x) = 0)
    (hω : AEStronglyMeasurable (Function.uncurry ω) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hTube : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      ω t x ≠ 0 → (t, x) ∈ K)
    (hstream : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane), ω t x ≠ 0 →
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
  obtain ⟨Pe, N, hPe, _, _, hN, hKN, _, heq, hjet⟩ :=
    CompactScalarExtension.exists_spacetime_extension hK hS hKS hP
  have hstreamPe : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane), ω t x ≠ 0 →
      perp (gradient (fun y : Plane => Pe (t, y)) x) = exteriorField ω u t x := by
    intro t ht
    filter_upwards [hTube t ht, hstream t ht] with x hx hv
    intro hn
    rw [gradient_slice_eq_of_eqOn hN heq (hKN (hx hn))]
    exact hv hn
  obtain ⟨hiPe, hrPe, _, _, hallPe⟩ := correctedEnergy_transport hPe hflow htransport
    h1 hTop hc hz hω hu hU hspeed hstreamPe
  have hval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (fun x : Plane => ω t x * Pe (t, x)) =ᵐ[volume] (fun x => ω t x * P (t, x)) := by
    filter_upwards [hTube t ht] with x hx
    by_cases hn : ω t x = 0
    · simp only [hn, zero_mul]
    · rw [heq (hKN (hx hn))]
  have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (fun x : Plane => ω t x * SpaceTimeScalarTransport.timeDerivative Pe (t, x))
        =ᵐ[volume] (fun x => ω t x * SpaceTimeScalarTransport.timeDerivative P (t, x)) := by
    filter_upwards [hTube t ht] with x hx
    by_cases hn : ω t x = 0
    · simp only [hn, zero_mul]
    · simp only [SpaceTimeScalarTransport.timeDerivative, hjet (hKN (hx hn))]
  have hrate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : partialTimeRate Pe ω t = partialTimeRate P ω t :=
    congrArg Neg.neg (integral_congr_ae (htime t ht))
  have hrateAE : partialTimeRate Pe ω =ᵐ[timeMeasure] partialTimeRate P ω := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hrate t ht
  have hr : Integrable (partialTimeRate P ω) timeMeasure := hrPe.congr hrateAE
  have htimeAE := weighted_fderiv_congr hK.measurableSet hω hTube (hjet.mono hKN)
    (fun _ => ((1 : ℝ), (0 : Plane)))
  have hi : Integrable (fun p : ℝ × Plane => ω p.1 p.2 * SpaceTimeScalarTransport.timeDerivative P p)
      (timeMeasure.prod (volume : Measure Plane)) := hiPe.congr htimeAE
  have hinit : ω 0 =ᵐ[volume] ω₀ := by
    filter_upwards [htransport 0 (by simp), hflow.trajectories] with x hx hX
    simpa only [hX.2.1] using hx
  have hval0 : (fun x : Plane => ω₀ x * Pe (0, x)) =ᵐ[volume] (fun x => ω₀ x * P (0, x)) := by
    filter_upwards [hinit, hval 0 (by simp)] with x hx hv
    simpa only [hx] using hv
  have henergy (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : correctedEnergy Pe ω t = correctedEnergy P ω t := by
    unfold correctedEnergy SpaceTimeScalarTransport.moment
    rw [integral_congr_ae (hval t ht)]
  have hprim (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (∫ s in 0..t, partialTimeRate Pe ω s) =
      ∫ s in 0..t, partialTimeRate P ω s := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hrateAE.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl)))
  have heqE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : correctedEnergy P ω t =
      kineticEnergy ω₀ - (∫ x : Plane, ω₀ x * P (0, x)) + ∫ s in 0..t, partialTimeRate P ω s := by
    calc
      _ = correctedEnergy Pe ω t := (henergy t ht).symm
      _ = _ := (hallPe t ht).2.2
      _ = _ := by rw [integral_congr_ae hval0, hprim t ht]
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hr heqE
  exact ⟨hi, hr, hac, hd, fun t ht =>
    ⟨(hallPe t ht).1.congr (hval t ht), (hallPe t ht).2.1, heqE t ht⟩⟩

end EulerLean.Patch.SupportedExteriorEnergyCancellation

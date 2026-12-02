import EulerLean.Patch.IntervalScalarTransport
import EulerLean.Patch.MaterialMoment
import EulerLean.Foundation.TimeScalingFTC

/-!
# Actual centroid and variance transport on a positive finite interval

The ORIGINAL physical flow and exact transport are given on [0,T].
Normalization multiplies the ENTIRE velocity by T. Genuine MP transport
first supplies joint density/velocity integrability. The proved unit-time
centroid law is pulled back through the positive inverse time map, with
the inverse derivative factor canceled explicitly. The variance's actual
rate and primitive are changed back with their full T factor.
No canonical-field identity, centroid ODE or variance law is an input.
-/

noncomputable section
namespace EulerLean.Patch.IntervalCentroidTransport

open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem centroid_normalized (T : ℝ) (μ : ℝ → Plane → ℝ) (t : ℝ) :
    centroid (Flow.normalizedDensity T μ) t = centroid μ (T * t) := rfl

theorem centeredMoment_normalized (k : ℕ) (T : ℝ) (μ : ℝ → Plane → ℝ) (t : ℝ) :
    MaterialMoment.centeredMoment k (Flow.normalizedDensity T μ) t =
      MaterialMoment.centeredMoment k μ (T * t) := rfl

theorem centroidRate_normalized (T : ℝ) (μ : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) :
    centroidRate (Flow.normalizedDensity T μ) (Flow.normalizedVelocity T u) t =
      T • centroidRate μ u (T * t) := by
  unfold centroidRate
  simp only [Flow.normalizedDensity, Flow.normalizedVelocity, smul_comm (μ (T * t) _) T]
  exact integral_smul T _

/-- Actual finite norms at every original physical time, including the
essential supremum, transfer through the same genuine normalized flow. -/
theorem memLp_and_eLpNorm_at_every_time {T : ℝ} (hT : 0 < T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X)
    {p : ℝ≥0∞} (hμ₀ : MemLp μ₀ p volume) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    MemLp (μ t) p volume ∧ eLpNorm (μ t) p volume = eLpNorm μ₀ p volume := by
  have ht' : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have hn := Invariants.memLp_and_eLpNorm_at_every_time (hflow.normalize hT) (htransport.normalize hT) hμ₀ (t / T) ht'
  have hs : Flow.normalizedDensity T μ (t / T) = μ t := by
    funext x
    change μ (T * (t / T)) x = μ t x
    congr 1
    field_simp
  rwa [hs] at hn

/-- One genuine physical coarse support radius is fixed before all
original times. No support confinement estimate is assumed. -/
theorem coarse_support {T : ℝ} (hT : 0 < T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (hc : HasCompactSupport μ₀) {U : ℝ} (hU : 0 ≤ U)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∃ R > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (0 : Plane) R → μ t x = 0 := by
  have hspeedn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
      ‖Flow.normalizedVelocity T u t x‖ ≤ T * U := by
    simp only [Flow.normalizedVelocity, norm_smul, Real.norm_of_nonneg hT.le]
    exact mul_le_mul_of_nonneg_left (hspeed _ (Flow.normalizedTime hT ⟨t, ht⟩).property x) hT.le
  obtain ⟨R, hR, hs⟩ := TransportMoment.coarse_support (hflow.normalize hT) (htransport.normalize hT)
    hc (mul_nonneg hT.le hU) hspeedn
  refine ⟨R, hR, fun t ht => ?_⟩
  have ht' : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have he : T * (t / T) = t := by field_simp
  simpa only [Flow.normalizedDensity, he] using hs (t / T) ht'

/-- Actual finite L1 sections and genuine norm conservation on the
original interval, without any original-time PDE scaling assertion. -/
theorem integrable_density_at {T : ℝ} (hT : 0 < T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Integrable (μ t) volume ∧ (∫ x : Plane, ‖μ t x‖) = ∫ x : Plane, ‖μ₀ x‖ := by
  have ht' : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have he : T * (t / T) = t := by field_simp
  have hi := (Invariants.memLp_iff_at_every_time (hflow.normalize hT) (htransport.normalize hT)
    1 (t / T) ht').mpr (memLp_one_iff_integrable.mpr hμ₀)
  have hn := (Invariants.casimirs_at_every_time (hflow.normalize hT) (htransport.normalize hT)
    (fun r : ℝ => ‖r‖) hμ₀.norm (t / T) ht').2
  have hslice : Flow.normalizedDensity T μ (t / T) = μ t := by
    funext x
    simp only [Flow.normalizedDensity, he]
  rw [hslice] at hi
  exact ⟨memLp_one_iff_integrable.mp hi,
    by simpa only [Flow.normalizedDensity, he] using hn⟩

/-- Joint actual density measurability and the finite MP-preserved L1
norm justify Fubini on the ORIGINAL time-space product. -/
theorem integrable_density {T : ℝ} (hT : 0 < T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
    Integrable (Function.uncurry μ) (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
  apply (integrable_prod_iff hμ).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (integrable_density_at hT hflow htransport hμ₀ ht).1
  · apply (integrable_const (∫ x : Plane, ‖μ₀ x‖)).congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (integrable_density_at hT hflow htransport hμ₀ ht).2.symm

/-- The actual bounded physical speed yields absolute joint weighted
velocity integrability before taking the actual centroid-rate integral. -/
theorem integrable_velocity_density {T : ℝ} (hT : 0 < T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (fun p : ℝ × Plane => μ p.1 p.2 • u p.1 p.2)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
  apply (integrable_density hT hflow htransport hμ₀ hμ).smul_bdd U hu
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with p hp
  exact hspeed p.1 hp p.2

theorem centroid_initial {T : ℝ} (hT : 0 ≤ T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X) :
    centroid μ 0 = ∫ x : Plane, μ₀ x • x := by
  apply integral_congr_ae
  filter_upwards [hflow.trajectories, htransport 0 ⟨le_rfl, hT⟩] with x hx hh
  rw [hx.2.1] at hh
  rw [hh]

/-- Original centroid AC and a.e. actual velocity-average derivative.
The inverse linear time QMP pullback and T-inverse cancellation are
proved; no centroid dynamics is assumed. Absolute joint velocity and
every-time weighted position integrability are also conclusions. -/
theorem centroid_transport {T : ℝ} (hT : 0 < T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (centroidRate μ u) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval (centroid μ) 0 T ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt (centroid μ) (centroidRate μ u t) t) ∧
      Integrable (fun p : ℝ × Plane => μ p.1 p.2 • u p.1 p.2)
        (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) ∧
      ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x : Plane => μ t x • x) volume := by
  let μn := Flow.normalizedDensity T μ
  let un := Flow.normalizedVelocity T u
  have hμn : AEStronglyMeasurable (Function.uncurry μn) WeakEquation.spacetimeVolume := by
    rw [spacetimeVolume_eq_timeMeasure_prod]
    exact TimeScalingMeasure.aestronglyMeasurable_normalize (volume : Measure Plane) hT hμ
  have hun : AEStronglyMeasurable (Function.uncurry un) WeakEquation.spacetimeVolume := by
    rw [spacetimeVolume_eq_timeMeasure_prod]
    exact (TimeScalingMeasure.aestronglyMeasurable_normalize (volume : Measure Plane) hT hu).const_smul T
  have hspeedn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) : ‖un t x‖ ≤ T * U := by
    calc
      _ = T * ‖u (T * t) x‖ := by simp only [un, Flow.normalizedVelocity, norm_smul, Real.norm_of_nonneg hT.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hspeed _ (Flow.normalizedTime hT ⟨t, ht⟩).property x) hT.le
  have hn := TransportMoment.centroid_transport (hflow.normalize hT) (htransport.normalize hT)
    hμ₀ hc hμn hun (mul_nonneg hT.le hU) hspeedn
  have hvel := integrable_velocity_density hT hflow htransport hμ₀ hμ hu hspeed
  have hacN : AbsolutelyContinuousOnInterval (centroid μn) (T⁻¹ * 0) (T⁻¹ * T) := by
    simpa only [mul_zero, inv_mul_cancel₀ hT.ne'] using hn.2.1
  have hac := ACTimeScaling.precomp_positive_mul (inv_pos.mpr hT) hacN
  have hacO : AbsolutelyContinuousOnInterval (centroid μ) 0 T := by
    simpa only [μn, centroid_normalized, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul] using hac
  have hdN : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (centroid μn) (centroidRate μn un s) s :=
    (ae_restrict_iff' measurableSet_Ioo).mp hn.2.2.1
  have hpull := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hT.ne')).ae hdN
  have hdO : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (centroid μ) (centroidRate μ u t) t := by
    filter_upwards [hpull.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t hdt ht
    have hs : T⁻¹ * t ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos (inv_pos.mpr hT) ht.1,
      by rw [mul_comm, ← div_eq_mul_inv]; exact (div_lt_one hT).mpr ht.2⟩
    have h := (hdt hs).scomp t ((hasDerivAt_id t).const_mul T⁻¹)
    convert! h using 1
    · funext s
      change centroid μ s = centroid μ (T * (T⁻¹ * s))
      rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
    · change centroidRate μ u t = (T⁻¹ * 1) •
        centroidRate (Flow.normalizedDensity T μ) (Flow.normalizedVelocity T u) (T⁻¹ * t)
      rw [centroidRate_normalized, smul_smul]
      simp only [mul_one, inv_mul_cancel₀ hT.ne', one_smul, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  refine ⟨hvel.integral_prod_left, hacO, hdO, hvel, fun t ht => ?_⟩
  have ht' : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have he : T * (t / T) = t := by field_simp
  simpa only [μn, Flow.normalizedDensity, he] using hn.2.2.2 (t / T) ht'

/-- Literal actual variance normalization, with the full physical
velocity factor T retained before returning to original time. -/
theorem varianceRate_normalized (T : ℝ) (μ : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) :
    MaterialMoment.varianceRate (Flow.normalizedDensity T μ) (Flow.normalizedVelocity T u) t =
      T * MaterialMoment.varianceRate μ u (T * t) := by
  unfold MaterialMoment.varianceRate
  simp only [Flow.normalizedDensity, Flow.normalizedVelocity, centroid_normalized, real_inner_smul_right]
  have he (x : Plane) : μ (T * t) x * (T * inner ℝ (x - centroid μ (T * t)) (u (T * t) x)) =
      T * (μ (T * t) x * inner ℝ (x - centroid μ (T * t)) (u (T * t) x)) := by ring
  simp_rw [he]
  rw [integral_const_mul]
  ring

/-- The ORIGINAL actual centered variance has genuine temporal L1,
AC, its actual a.e. physical rate and every-time initial FTC. Unit mass
removes the moving-center derivative through the proved material law. -/
theorem variance_transport {T : ℝ} (hT : 0 < T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀) (hmass : (∫ x : Plane, μ₀ x) = 1)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (MaterialMoment.varianceRate μ u) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval (MaterialMoment.centeredMoment 1 μ) 0 T ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (MaterialMoment.centeredMoment 1 μ) (MaterialMoment.varianceRate μ u t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        Integrable (fun x : Plane => μ t x * ‖x - centroid μ t‖ ^ 2) volume ∧
        MaterialMoment.centeredMoment 1 μ t = (∫ x : Plane, μ₀ x * ‖x - (∫ y : Plane, μ₀ y • y)‖ ^ 2) +
          ∫ s in 0..t, MaterialMoment.varianceRate μ u s := by
  let μn := Flow.normalizedDensity T μ
  let un := Flow.normalizedVelocity T u
  have hμn : AEStronglyMeasurable (Function.uncurry μn) WeakEquation.spacetimeVolume := by
    rw [spacetimeVolume_eq_timeMeasure_prod]
    exact TimeScalingMeasure.aestronglyMeasurable_normalize (volume : Measure Plane) hT hμ
  have hun : AEStronglyMeasurable (Function.uncurry un) WeakEquation.spacetimeVolume := by
    rw [spacetimeVolume_eq_timeMeasure_prod]
    exact (TimeScalingMeasure.aestronglyMeasurable_normalize (volume : Measure Plane) hT hu).const_smul T
  have hspeedn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) : ‖un t x‖ ≤ T * U := by
    calc
      _ = T * ‖u (T * t) x‖ := by simp only [un, Flow.normalizedVelocity, norm_smul, Real.norm_of_nonneg hT.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hspeed _ (Flow.normalizedTime hT ⟨t, ht⟩).property x) hT.le
  have hn := MaterialMoment.variance_transport (hflow.normalize hT) (htransport.normalize hT)
    hμ₀ hc hmass hμn hun (mul_nonneg hT.le hU) hspeedn
  have hscale := varianceRate_normalized T μ u
  have hi := TimeScalingFTC.integrable_original hT hn.1 hscale
  have hFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      Integrable (fun x : Plane => μ t x * ‖x - centroid μ t‖ ^ 2) volume ∧
        MaterialMoment.centeredMoment 1 μ t = (∫ x : Plane, μ₀ x * ‖x - (∫ y : Plane, μ₀ y • y)‖ ^ 2) +
          ∫ s in 0..t, MaterialMoment.varianceRate μ u s := by
    have ht' : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
    have he : T * (t / T) = t := by field_simp
    have hh := hn.2.2.2 (t / T) ht'
    have hprim := TimeScalingFTC.integral_original hT hscale t
    rw [hprim] at hh
    simpa only [μn, Flow.normalizedDensity, centroid_normalized, centeredMoment_normalized, he, mul_zero,
      centroid_initial hT.le hflow htransport] using hh
  obtain ⟨hac, hd⟩ := IntervalScalarTransport.regularity_of_integral_equation hT.le hi
    (fun t ht => (hFTC t ht).2)
  exact ⟨hi, hac, hd, hFTC⟩

end EulerLean.Patch.IntervalCentroidTransport

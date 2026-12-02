import EulerLean.Patch.IntervalScalarTransport
import EulerLean.Patch.LogEnergyCancellation
import EulerLean.Foundation.TimeScalingFTC

/-!
# Actual singular logarithmic transport on a positive finite interval

The SAME actual flow transports the SAME actual density on [0,T]. Its
time normalization multiplies the entire physical velocity by T. Actual
singular energy transport on [0,1], genuine temporal integrability and
the true integral substitution give the original-time law. No canonical
unit-circulation scaling or energy-transport identity is supplied as input.
For neutral data the actual spatial kinetic identity and proved potential
derivative self-cancellation identify the ORIGINAL exterior-work rate
before its genuine temporal FTC is derived.
-/

noncomputable section
namespace EulerLean.Patch.IntervalLogTransport

open Set Filter MeasureTheory Euler TransportMoment LogPotentialGradient
open scoped ENNReal Topology

/-- Linearity of the actual potential derivative supplies the FULL time
factor. The normalized density itself is not multiplied by T. -/
theorem rate_normalized (T : ℝ) (ω : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) :
    SingularLogTransport.rate (Flow.normalizedDensity T ω) (Flow.normalizedVelocity T u) t =
      T * SingularLogTransport.rate ω u (T * t) := by
  simp only [SingularLogTransport.rate, Flow.normalizedDensity, Flow.normalizedVelocity,
    map_smul, smul_eq_mul]
  change 2 * (∫ x : Plane, ω (T * t) x *
      (T * fderiv ℝ (potential (ω (T * t))) x (u (T * t) x))) =
    T * (2 * ∫ x : Plane, ω (T * t) x * fderiv ℝ (potential (ω (T * t))) x (u (T * t) x))
  have heq (x : Plane) : ω (T * t) x *
      (T * fderiv ℝ (potential (ω (T * t))) x (u (T * t) x)) =
      T * (ω (T * t) x * fderiv ℝ (potential (ω (T * t))) x (u (T * t) x)) := by ring
  simp_rw [heq]
  rw [integral_const_mul]
  ring

/-- Genuine signed singular self-energy transport for the ORIGINAL
physical interval, with true rate L1, AC, actual a.e. derivative and FTC. -/
theorem selfEnergy_transport {T : ℝ} (hT : 0 < T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (fun t => -(SingularLogTransport.rate ω u t)) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval (fun t => LogEnergyIntegrability.selfEnergy (ω t)) 0 T ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (fun s => LogEnergyIntegrability.selfEnergy (ω s)) (-(SingularLogTransport.rate ω u t)) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T, LogEnergyIntegrability.selfEnergy (ω t) =
        LogEnergyIntegrability.selfEnergy ω₀ - ∫ s in 0..t, SingularLogTransport.rate ω u s := by
  let ωn := Flow.normalizedDensity T ω
  let un := Flow.normalizedVelocity T u
  have hun : AEStronglyMeasurable (Function.uncurry un) WeakEquation.spacetimeVolume := by
    rw [spacetimeVolume_eq_timeMeasure_prod]
    exact (TimeScalingMeasure.aestronglyMeasurable_normalize (volume : Measure Plane) hT hu).const_smul T
  have hspeedn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) : ‖un t x‖ ≤ T * U := by
    calc
      _ = T * ‖u (T * t) x‖ := by simp only [un, Flow.normalizedVelocity, norm_smul, Real.norm_of_nonneg hT.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hspeed _ (Flow.normalizedTime hT ⟨t, ht⟩).property x) hT.le
  have hn := SingularLogTransport.selfEnergy_transport (hflow.normalize hT) (htransport.normalize hT)
    h1 hTop hc hun (mul_nonneg hT.le hU) hspeedn
  have hscale (t : ℝ) : -(SingularLogTransport.rate ωn un t) =
      T * (-(SingularLogTransport.rate ω u (T * t))) := by rw [rate_normalized]; ring
  have hi := TimeScalingFTC.integrable_original hT (g := fun t => -(SingularLogTransport.rate ω u t)) hn.1 hscale
  have hFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : LogEnergyIntegrability.selfEnergy (ω t) =
      LogEnergyIntegrability.selfEnergy ω₀ + ∫ s in 0..t, -(SingularLogTransport.rate ω u s) := by
    have ht' : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
    have hmul : T * (t / T) = t := by field_simp
    calc
      _ = LogEnergyIntegrability.selfEnergy ω₀ - ∫ s in 0..t / T, SingularLogTransport.rate ωn un s := by
        have hω : Flow.normalizedDensity T ω (t / T) = ω t := by
          funext x
          change ω (T * (t / T)) x = ω t x
          rw [hmul]
        have hh := hn.2.2.2 (t / T) ht'
        rw [hω] at hh
        exact hh
      _ = LogEnergyIntegrability.selfEnergy ω₀ + ∫ s in 0..t / T, -(SingularLogTransport.rate ωn un s) := by
        rw [intervalIntegral.integral_neg]
        ring
      _ = _ := by rw [TimeScalingFTC.integral_original hT
        (g := fun s => -(SingularLogTransport.rate ω u s)) hscale]
  obtain ⟨hac, hd⟩ := IntervalScalarTransport.regularity_of_integral_equation hT.le hi hFTC
  refine ⟨hi, hac, hd, fun t ht => ?_⟩
  simpa only [intervalIntegral.integral_neg, sub_eq_add_neg] using hFTC t ht

/-- Actual per-time finite norms, one common coarse essential support
and conserved integral, derived from the same original RLF. -/
theorem memLp_support_mass {T : ℝ} (hT : 0 < T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∃ R > 0, ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 1 volume ∧ MemLp (ω t) ⊤ volume ∧
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → ω t x = 0) ∧
      (∫ x : Plane, ω t x) = ∫ x : Plane, ω₀ x := by
  have hf := hflow.normalize hT
  have ht := htransport.normalize hT
  have hspeedn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
      ‖Flow.normalizedVelocity T u t x‖ ≤ T * U := by
    calc
      _ = T * ‖u (T * t) x‖ := by simp only [Flow.normalizedVelocity, norm_smul, Real.norm_of_nonneg hT.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hspeed _ (Flow.normalizedTime hT ⟨t, ht⟩).property x) hT.le
  obtain ⟨R, hR, hs⟩ := coarse_support hf ht hc (mul_nonneg hT.le hU) hspeedn
  refine ⟨R, hR, fun t htm => ?_⟩
  have ht' : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg htm.1 hT.le, (div_le_one hT).mpr htm.2⟩
  have hω : Flow.normalizedDensity T ω (t / T) = ω t := by
    funext x
    change ω (T * (t / T)) x = ω t x
    rw [show T * (t / T) = t by field_simp]
  have hw1 := (Invariants.memLp_iff_at_every_time hf ht 1 (t / T) ht').mpr h1
  have hwTop := (Invariants.memLp_iff_at_every_time hf ht ⊤ (t / T) ht').mpr hTop
  have hm := (Invariants.casimirs_at_every_time hf ht id (memLp_one_iff_integrable.mp h1)
    (t / T) ht').2
  have hs' : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → Flow.normalizedDensity T ω (t / T) x = 0 := by
    filter_upwards [hs (t / T) ht'] with x hx
    exact fun hn => hx (fun hin => hn (Metric.ball_subset_closedBall hin))
  rw [hω] at hw1 hwTop hm hs'
  exact ⟨hw1, hwTop, hs', hm⟩

/-- Neutral physical kinetic energy on the ORIGINAL interval. The actual
potential derivative annihilates the actual canonical field, so exterior
work is recovered from the original singular rate. No scaling identity
for u-canonical(omega), and no kinetic-energy law, is an assumption. -/
theorem kineticEnergy_transport {T : ℝ} (hT : 0 < T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hz : (∫ x : Plane, ω₀ x) = 0)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (LogEnergyCancellation.externalRate ω u) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval (fun t => LogEnergyCancellation.kineticEnergy (ω t)) 0 T ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (fun s => LogEnergyCancellation.kineticEnergy (ω s))
          (LogEnergyCancellation.externalRate ω u t) t) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), Integrable (fun x : Plane => ω t x *
        (fderiv ℝ (potential (ω t)) x) (LogEnergyCancellation.exteriorField ω u t x)) volume) ∧
      ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x : Plane => ‖canonicalVelocity (ω t) x‖ ^ 2) volume ∧
        Integrable (fun x : Plane => ω t x * potential (ω t) x) volume ∧
        LogEnergyCancellation.kineticEnergy (ω t) = LogEnergyCancellation.kineticEnergy ω₀ +
          ∫ s in 0..t, LogEnergyCancellation.externalRate ω u s := by
  have hS := selfEnergy_transport hT hflow htransport h1 hTop hc hu hU hspeed
  obtain ⟨R, _, hp⟩ := memLp_support_mass hT hflow htransport h1 hTop hc hU hspeed
  have hr : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      Integrable (fun x : Plane => ω t x * (fderiv ℝ (potential (ω t)) x)
        (LogEnergyCancellation.exteriorField ω u t x)) volume ∧
      LogEnergyCancellation.externalRate ω u t = -(1 / 2 : ℝ) * SingularLogTransport.rate ω u t := by
    filter_upwards [hu.prodMk_left, ae_restrict_mem measurableSet_Icc] with t hut ht
    have hpt := hp t ht
    have hi := LogEnergyCancellation.split_integrability hpt.1 hpt.2.1 hpt.2.2.1 hut (hspeed t ht)
    refine ⟨hi.2.2, ?_⟩
    unfold LogEnergyCancellation.externalRate SingularLogTransport.rate LogEnergyCancellation.exteriorField
    rw [LogEnergyCancellation.integral_eq_exterior (v := u t) hpt.1 hpt.2.1 hpt.2.2.1 hut (hspeed t ht)]
    ring
  have he : LogEnergyCancellation.externalRate ω u =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)]
      (fun t => -(1 / 2 : ℝ) * SingularLogTransport.rate ω u t) := hr.mono fun _ ht => ht.2
  have hrate : Integrable (LogEnergyCancellation.externalRate ω u)
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
    apply (hS.1.const_mul (1 / 2 : ℝ)).congr
    filter_upwards [he] with t ht
    rw [ht]
    ring
  have hk (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
    LogEnergyCancellation.kineticEnergy_eq_half_selfEnergy (hp t ht).1 (hp t ht).2.1 (hp t ht).2.2.1
      ((hp t ht).2.2.2.trans hz)
  obtain ⟨R₀, _, hs₀⟩ := exists_initial_radius hc
  have hclosed₀ : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R₀ → ω₀ x = 0 :=
    Eventually.of_forall fun x hx => by
      by_contra hn
      exact hx (by simpa only [Metric.mem_closedBall, dist_zero_right] using (hs₀ x hn).le)
  have hk₀ := (LogEnergyCancellation.kineticEnergy_eq_half_selfEnergy h1 hTop hclosed₀ hz).2.2
  have hprim (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (∫ s in 0..t, LogEnergyCancellation.externalRate ω u s) =
        -(1 / 2 : ℝ) * ∫ s in 0..t, SingularLogTransport.rate ω u s := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (he.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl)))
  have hFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : LogEnergyCancellation.kineticEnergy (ω t) =
      LogEnergyCancellation.kineticEnergy ω₀ + ∫ s in 0..t, LogEnergyCancellation.externalRate ω u s := by
    rw [(hk t ht).2.2, hk₀, hprim t ht, hS.2.2.2 t ht]
    ring
  obtain ⟨hac, hd⟩ := IntervalScalarTransport.regularity_of_integral_equation hT.le hrate hFTC
  exact ⟨hrate, hac, hd, hr.mono (fun _ ht => ht.1), fun t ht =>
    ⟨(hk t ht).1, (hk t ht).2.1, hFTC t ht⟩⟩

end EulerLean.Patch.IntervalLogTransport

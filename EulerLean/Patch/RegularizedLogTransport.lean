import EulerLean.Patch.RadialMomentRate
import EulerLean.Patch.LogPotentialGradient

/-!
# Genuine fixed-regularization logarithmic transport

The interaction is the literal positive logarithmic pair integral; its
negative is the regularized self-energy convention. Actual regular-flow
trajectories and the globally bounded fixed-epsilon differential give the
two-label AC chain rule. Absolute time/product integrability is proved
before Fubini. No singular limit or material energy equation is assumed.
-/

noncomputable section

namespace EulerLean.Patch.RegularizedLogTransport

open Set Filter MeasureTheory Measure Euler LogPotentialGradient TransportMoment
open scoped ENNReal Topology NNReal

abbrev pairVolume : Measure (Plane × Plane) := (volume : Measure Plane).prod volume

def labelEnergyDensity (ε : ℝ) (X : ℝ → Plane → Plane) (ω₀ : Plane → ℝ)
    (t : ℝ) (q : Plane × Plane) : ℝ :=
  (ω₀ q.1 * ω₀ q.2) * regularizedLog ε (X t q.1 - X t q.2)

def initialEnergyDensity (ε : ℝ) (ω₀ : Plane → ℝ) (q : Plane × Plane) : ℝ :=
  (ω₀ q.1 * ω₀ q.2) * regularizedLog ε (q.1 - q.2)

def labelRateDensity (ε : ℝ) (u X : ℝ → Plane → Plane) (ω₀ : Plane → ℝ)
    (p : ℝ × (Plane × Plane)) : ℝ :=
  (ω₀ p.2.1 * ω₀ p.2.2) *
    regularizedDifferential ε (extendedFlow X p.1 p.2.1 - extendedFlow X p.1 p.2.2)
      (u p.1 (extendedFlow X p.1 p.2.1) - u p.1 (extendedFlow X p.1 p.2.2))

def labelEnergy (ε : ℝ) (X : ℝ → Plane → Plane) (ω₀ : Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ q : Plane × Plane, labelEnergyDensity ε X ω₀ t q ∂pairVolume

def initialEnergy (ε : ℝ) (ω₀ : Plane → ℝ) : ℝ :=
  ∫ q : Plane × Plane, initialEnergyDensity ε ω₀ q ∂pairVolume

def labelRate (ε : ℝ) (u X : ℝ → Plane → Plane) (ω₀ : Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ q : Plane × Plane, labelRateDensity ε u X ω₀ (t, q) ∂pairVolume

/-- The mean-value theorem gives genuine global Lipschitz continuity
for each fixed positive regularization. -/
theorem lipschitz_regularizedLog {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith ⟨ε⁻¹, (inv_pos.mpr hε).le⟩ (regularizedLog ε) := by
  apply lipschitzWith_of_nnnorm_fderiv_le ((contDiff_regularizedLog hε).differentiable (by simp))
  intro z
  rw [(hasFDerivAt_regularizedLog hε z).fderiv]
  exact_mod_cast norm_regularizedDifferential_le hε z

/-- One common conull set of label pairs obeys the genuine two-trajectory
chain rule and scalar AC FTC at every physical time. -/
theorem pair_FTC_along_trajectories {ε : ℝ} (hε : 0 < ε)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (ω₀ : Plane → ℝ) :
    ∀ᵐ q ∂pairVolume, ∀ t ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun s => (ω₀ q.1 * ω₀ q.2) *
        regularizedDifferential ε (X s q.1 - X s q.2)
          (u s (X s q.1) - u s (X s q.2))) volume 0 t ∧
      (∫ s in 0..t, (ω₀ q.1 * ω₀ q.2) *
        regularizedDifferential ε (X s q.1 - X s q.2)
          (u s (X s q.1) - u s (X s q.2))) =
        labelEnergyDensity ε X ω₀ t q - initialEnergyDensity ε ω₀ q := by
  filter_upwards [quasiMeasurePreserving_fst.ae hflow.trajectories,
    quasiMeasurePreserving_snd.ae hflow.trajectories] with q hqa hqb
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le ht.1, uIcc_of_le zero_le_one] using Icc_subset_Icc le_rfl ht.2
  have hg : AbsolutelyContinuousOnInterval (fun s => (ω₀ q.1 * ω₀ q.2) *
      regularizedLog ε (X s q.1 - X s q.2)) 0 t :=
    ((RadialMomentRate.ac_comp_lipschitzOn (hqa.1.sub hqb.1)
      (lipschitz_regularizedLog hε).lipschitzOnWith
      (fun _ _ => mem_univ _)).const_mul (ω₀ q.1 * ω₀ q.2)).mono hsub
  have hderiv : deriv (fun s => (ω₀ q.1 * ω₀ q.2) * regularizedLog ε (X s q.1 - X s q.2))
      =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 t)] (fun s => (ω₀ q.1 * ω₀ q.2) *
        regularizedDifferential ε (X s q.1 - X s q.2)
          (u s (X s q.1) - u s (X s q.2))) := by
    filter_upwards [(hqa.2.2.and hqb.2.2).filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl))] with s hs
    exact (((hasFDerivAt_regularizedLog hε _).comp_hasDerivAt s
      (hs.1.sub hs.2)).const_mul (ω₀ q.1 * ω₀ q.2)).deriv
  have hint : Integrable (deriv (fun s => (ω₀ q.1 * ω₀ q.2) * regularizedLog ε (X s q.1 - X s q.2)))
      ((volume : Measure ℝ).restrict (Ioo 0 t)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hg.intervalIntegrable_deriv
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr (hint.congr hderiv), ?_⟩
  calc
    _ = ∫ s in Ioo 0 t, deriv (fun s => (ω₀ q.1 * ω₀ q.2) * regularizedLog ε (X s q.1 - X s q.2)) s := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hderiv.symm
    _ = ∫ s in 0..t, deriv (fun s => (ω₀ q.1 * ω₀ q.2) * regularizedLog ε (X s q.1 - X s q.2)) s := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    _ = _ := by rw [hg.integral_deriv_eq_sub, hqa.2.1, hqb.2.1]; rfl

/-- Actual joint measurability follows from the MP spacetime skew map,
then the two product-label projections; no field values along a flow are
postulated to be measurable. -/
theorem aestronglyMeasurable_labelRateDensity {ε : ℝ} (hε : 0 < ε)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω₀ : Plane → ℝ} (hω₀ : Integrable ω₀ volume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume) :
    AEStronglyMeasurable (labelRateDensity ε u X ω₀) (timeMeasure.prod pairVolume) := by
  have hu' := hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at hu'
  have hv := hu'.comp_quasiMeasurePreserving
    (extendedFlow_measurePreserving hflow).quasiMeasurePreserving
  have hpa : Measure.QuasiMeasurePreserving
      (fun p : ℝ × (Plane × Plane) => (p.1, p.2.1))
      (timeMeasure.prod pairVolume) (timeMeasure.prod (volume : Measure Plane)) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap
      (MeasurePreserving.id timeMeasure).quasiMeasurePreserving quasiMeasurePreserving_fst
  have hpb : Measure.QuasiMeasurePreserving
      (fun p : ℝ × (Plane × Plane) => (p.1, p.2.2))
      (timeMeasure.prod pairVolume) (timeMeasure.prod (volume : Measure Plane)) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap
      (MeasurePreserving.id timeMeasure).quasiMeasurePreserving quasiMeasurePreserving_snd
  have hXa := (measurable_extendedFlow hflow).comp hpa.measurable
  have hXb := (measurable_extendedFlow hflow).comp hpb.measurable
  have hD := (continuous_regularizedDifferential hε).measurable.comp (hXa.sub hXb)
  have hV := (hv.comp_quasiMeasurePreserving hpa).sub (hv.comp_quasiMeasurePreserving hpb)
  have hwpair : AEStronglyMeasurable (fun q : Plane × Plane => ω₀ q.1 * ω₀ q.2) pairVolume :=
    hω₀.aestronglyMeasurable.comp_fst.mul hω₀.aestronglyMeasurable.comp_snd
  have hw : AEStronglyMeasurable (fun p : ℝ × (Plane × Plane) => ω₀ p.2.1 * ω₀ p.2.2)
      (timeMeasure.prod pairVolume) := hwpair.comp_snd
  exact hw.mul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (hD.aestronglyMeasurable.prodMk hV))

/-- The fixed-epsilon bound gives a genuine absolute time/product
majorant `(2U/ε)|ω₀(a)ω₀(b)|`, before any interchange of integrals. -/
theorem integrable_labelRateDensity {ε : ℝ} (hε : 0 < ε)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω₀ : Plane → ℝ} (hω₀ : Integrable ω₀ volume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (labelRateDensity ε u X ω₀) (timeMeasure.prod pairVolume) := by
  have hw : Integrable (fun p : ℝ × (Plane × Plane) => ‖ω₀ p.2.1‖ * ‖ω₀ p.2.2‖)
      (timeMeasure.prod pairVolume) := by
    simpa only [one_mul] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) timeMeasure).mul_prod
        (hω₀.norm.mul_prod hω₀.norm)
  apply (hw.const_mul (ε⁻¹ * (2 * U))).mono'
    (aestronglyMeasurable_labelRateDensity hε hflow hω₀ hu)
  filter_upwards [(quasiMeasurePreserving_fst (μ := timeMeasure) (ν := pairVolume)).ae
    (ae_restrict_mem measurableSet_Icc)] with p ht
  have hva := hspeed p.1 ht (extendedFlow X p.1 p.2.1)
  have hvb := hspeed p.1 ht (extendedFlow X p.1 p.2.2)
  have hV : ‖u p.1 (extendedFlow X p.1 p.2.1) - u p.1 (extendedFlow X p.1 p.2.2)‖ ≤ 2 * U :=
    (norm_sub_le _ _).trans (by linarith)
  change ‖(ω₀ p.2.1 * ω₀ p.2.2) * _‖ ≤ (ε⁻¹ * (2 * U)) * (‖ω₀ p.2.1‖ * ‖ω₀ p.2.2‖)
  rw [norm_mul, norm_mul]
  have hD := norm_regularizedDifferential_le hε
    (extendedFlow X p.1 p.2.1 - extendedFlow X p.1 p.2.2)
  have hval := (regularizedDifferential ε
    (extendedFlow X p.1 p.2.1 - extendedFlow X p.1 p.2.2)).le_opNorm
      (u p.1 (extendedFlow X p.1 p.2.1) - u p.1 (extendedFlow X p.1 p.2.2))
  exact (mul_le_mul_of_nonneg_left (hval.trans
    (mul_le_mul hD hV (norm_nonneg _) (inv_pos.mpr hε).le))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_comm _ _)

/-- Actual bounded displacement gives a coarse compact label image.
This is sufficient for integrability of each pair energy, with no
concentration or future support-margin assumption. -/
theorem integrable_labelEnergyDensity {ε : ℝ} (hε : 0 < ε)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω₀ : Plane → ℝ} (hω₀ : Integrable ω₀ volume) (hc : HasCompactSupport ω₀)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (labelEnergyDensity ε X ω₀ t) pairVolume := by
  obtain ⟨R, _, hball⟩ := RadialMomentRate.exists_coarse_label_ball hflow hc hU hspeed
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) (2 * R)).exists_bound_of_continuousOn
    (contDiff_regularizedLog hε).continuous.continuousOn
  have hXt := (hflow.inverse_at t ht).measurePreserving.measurable
  have hw : AEStronglyMeasurable (fun q : Plane × Plane => ω₀ q.1 * ω₀ q.2) pairVolume :=
    hω₀.aestronglyMeasurable.comp_fst.mul hω₀.aestronglyMeasurable.comp_snd
  have hg : Measurable (fun q : Plane × Plane => regularizedLog ε (X t q.1 - X t q.2)) :=
    (contDiff_regularizedLog hε).continuous.measurable.comp
      ((hXt.comp measurable_fst).sub (hXt.comp measurable_snd))
  apply ((hω₀.norm.mul_prod hω₀.norm).const_mul C).mono' (hw.mul hg.aestronglyMeasurable)
  filter_upwards [quasiMeasurePreserving_fst.ae hball, quasiMeasurePreserving_snd.ae hball] with q hqa hqb
  change ‖(ω₀ q.1 * ω₀ q.2) * regularizedLog ε (X t q.1 - X t q.2)‖ ≤ C * (‖ω₀ q.1‖ * ‖ω₀ q.2‖)
  by_cases hz : ω₀ q.1 * ω₀ q.2 = 0
  · have hn : ‖ω₀ q.1‖ * ‖ω₀ q.2‖ = 0 := by rw [← norm_mul, hz, norm_zero]
    simp only [hz, zero_mul, norm_zero, hn, mul_zero, le_refl]
  have hXa : ‖X t q.1‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hqa t ht (mul_ne_zero_iff.mp hz).1
  have hXb : ‖X t q.2‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hqb t ht (mul_ne_zero_iff.mp hz).2
  have hxy : X t q.1 - X t q.2 ∈ Metric.closedBall (0 : Plane) (2 * R) := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [norm_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hC _ hxy) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_comm _ _)

theorem integrable_initialEnergyDensity {ε : ℝ} (hε : 0 < ε)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω₀ : Plane → ℝ} (hω₀ : Integrable ω₀ volume) (hc : HasCompactSupport ω₀)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (initialEnergyDensity ε ω₀) pairVolume := by
  apply (integrable_labelEnergyDensity hε hflow hω₀ hc hU hspeed (t := 0) (by simp)).congr
  filter_upwards [quasiMeasurePreserving_fst.ae hflow.trajectories,
    quasiMeasurePreserving_snd.ae hflow.trajectories] with q hqa hqb
  simp only [labelEnergyDensity, initialEnergyDensity, hqa.2.1, hqb.2.1]

/-- Genuine product integrability and pathwise FTC prove the actual
pair-energy integral equation at every physical time. -/
theorem labelEnergy_integral_equation {ε : ℝ} (hε : 0 < ε)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω₀ : Plane → ℝ} (hω₀ : Integrable ω₀ volume) (hc : HasCompactSupport ω₀)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    labelEnergy ε X ω₀ t = initialEnergy ε ω₀ + ∫ s in 0..t, labelRate ε u X ω₀ s := by
  have hD := integrable_labelRateDensity hε hflow hω₀ hu hspeed
  have hDt : Integrable (labelRateDensity ε u X ω₀)
      (((volume : Measure ℝ).restrict (Icc 0 t)).prod pairVolume) :=
    hD.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl) le_rfl)
  have hm := integrable_labelEnergyDensity hε hflow hω₀ hc hU hspeed ht
  have hi := integrable_initialEnergyDensity hε hflow hω₀ hc hU hspeed
  have heq : (∫ s in 0..t, labelRate ε u X ω₀ s) = labelEnergy ε X ω₀ t - initialEnergy ε ω₀ := by
    calc
      _ = ∫ s in Icc 0 t, ∫ q : Plane × Plane, labelRateDensity ε u X ω₀ (s, q) ∂pairVolume := by
        rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
        rfl
      _ = ∫ q : Plane × Plane, (∫ s in Icc 0 t, labelRateDensity ε u X ω₀ (s, q)) ∂pairVolume :=
        integral_integral_swap hDt
      _ = ∫ q : Plane × Plane, labelEnergyDensity ε X ω₀ t q - initialEnergyDensity ε ω₀ q ∂pairVolume := by
        apply integral_congr_ae
        filter_upwards [pair_FTC_along_trajectories hε hflow ω₀] with q hq
        calc
          _ = ∫ s in Icc 0 t, (ω₀ q.1 * ω₀ q.2) *
              regularizedDifferential ε (X s q.1 - X s q.2)
                (u s (X s q.1) - u s (X s q.2)) := by
            apply setIntegral_congr_fun measurableSet_Icc
            intro s hs
            simp only [labelRateDensity, extendedFlow_eq X (show s ∈ Icc (0 : ℝ) 1 from ⟨hs.1, hs.2.trans ht.2⟩)]
          _ = ∫ s in 0..t, (ω₀ q.1 * ω₀ q.2) *
              regularizedDifferential ε (X s q.1 - X s q.2)
                (u s (X s q.1) - u s (X s q.2)) := by
            rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
          _ = _ := (hq t ht).2
      _ = _ := integral_sub hm hi
  linarith

/-- The actual regularized energy is AC and its a.e. derivative is the
proved integrable two-label rate, rather than a supplied material law. -/
theorem labelEnergy_transport {ε : ℝ} (hε : 0 < ε)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω₀ : Plane → ℝ} (hω₀ : Integrable ω₀ volume) (hc : HasCompactSupport ω₀)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (labelRate ε u X ω₀) timeMeasure ∧
      AbsolutelyContinuousOnInterval (labelEnergy ε X ω₀) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (labelEnergy ε X ω₀) (labelRate ε u X ω₀ t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Integrable (labelEnergyDensity ε X ω₀ t) pairVolume ∧
        labelEnergy ε X ω₀ t = initialEnergy ε ω₀ + ∫ s in 0..t, labelRate ε u X ω₀ s := by
  have hr : Integrable (labelRate ε u X ω₀) timeMeasure :=
    (integrable_labelRateDensity hε hflow hω₀ hu hspeed).integral_prod_left
  have heq := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) =>
    labelEnergy_integral_equation hε hflow hω₀ hc hu hU hspeed ht
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hr heq
  exact ⟨hr, hac, hd, fun t ht => ⟨integrable_labelEnergyDensity hε hflow hω₀ hc hU hspeed ht, heq t ht⟩⟩

end EulerLean.Patch.RegularizedLogTransport

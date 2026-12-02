import EulerLean.Patch.RadialMomentRate

/-!
# Material moments about the actual moving centroid

Source: Section7.1, PDF pp.75–80. The auxiliary moving-center theorem uses
an actual AC center and its proved integrable derivative; the final centroid
wrapper derives these properties from the actual RLF and exact transport.
All support bounds here are coarse bounds from actual bounded speed.
-/

noncomputable section

namespace EulerLean.Patch.MaterialMoment

open Set Filter MeasureTheory EulerLean.Euler TransportMoment RadialMomentRate
open scoped Topology NNReal

theorem exists_center_bound {b : ℝ → Plane} (hb : AbsolutelyContinuousOnInterval b 0 1) :
    ∃ B ≥ 0, ∀ t ∈ Icc (0 : ℝ) 1, ‖b t‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (by simpa only [uIcc_of_le zero_le_one] using hb.continuousOn)
  exact ⟨max 0 B, le_max_left _ _, fun t ht => (hB t ht).trans (le_max_right _ _)⟩

theorem aestronglyMeasurable_center {b : ℝ → Plane}
    (hb : AbsolutelyContinuousOnInterval b 0 1) : AEStronglyMeasurable b timeMeasure := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Icc
  simpa only [uIcc_of_le zero_le_one] using hb.continuousOn

def movingLabelDensity (φ : Plane → ℝ) (b b' : ℝ → Plane)
    (u X : ℝ → Plane → Plane) (a₀ : Plane → ℝ) (p : ℝ × Plane) : ℝ :=
  a₀ p.2 * fderiv ℝ φ (extendedFlow X p.1 p.2 - b p.1)
    (u p.1 (extendedFlow X p.1 p.2) - b' p.1)

def movingDensity (φ : Plane → ℝ) (b b' : ℝ → Plane)
    (a : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (p : ℝ × Plane) : ℝ :=
  a p.1 p.2 * fderiv ℝ φ (p.2 - b p.1) (u p.1 p.2 - b' p.1)

def movingMoment (φ : Plane → ℝ) (b : ℝ → Plane) (a : ℝ → Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Plane, a t x * φ (x - b t)

def movingRate (φ : Plane → ℝ) (b b' : ℝ → Plane)
    (a : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  ∫ x : Plane, movingDensity φ b b' a u (t, x)

theorem integrable_movingLabelDensity {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {b b' : ℝ → Plane} (hb : AbsolutelyContinuousOnInterval b 0 1)
    (hb' : Integrable b' timeMeasure)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (movingLabelDensity φ b b' u X a₀) (timeMeasure.prod (volume : Measure Plane)) := by
  obtain ⟨R, hR, hball⟩ := exists_coarse_label_ball hflow hc hU hspeed
  obtain ⟨B, hB, hcenter⟩ := exists_center_bound hb
  obtain ⟨C, hC, hbounds, _⟩ := exists_test_bounds hφ (show 0 < R + B by linarith)
  have hu' := hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at hu'
  have hvelocity := (hu'.comp_quasiMeasurePreserving
    (extendedFlow_measurePreserving hflow).quasiMeasurePreserving).sub hb'.aestronglyMeasurable.comp_fst
  have hposition : AEStronglyMeasurable
      (fun p : ℝ × Plane => extendedFlow X p.1 p.2 - b p.1)
      (timeMeasure.prod (volume : Measure Plane)) :=
    (measurable_extendedFlow hflow).aestronglyMeasurable.sub (aestronglyMeasurable_center hb).comp_fst
  have hgrad := (hφ.continuous_fderiv (by norm_num)).comp_aestronglyMeasurable hposition
  have hmeas : AEStronglyMeasurable (movingLabelDensity φ b b' u X a₀)
      (timeMeasure.prod (volume : Measure Plane)) :=
    ha₀.aestronglyMeasurable.comp_snd.mul
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hgrad.prodMk hvelocity))
  have hscalar : Integrable (fun t : ℝ => U + ‖b' t‖) timeMeasure := (integrable_const U).add hb'.norm
  have hmajor := (hscalar.mul_prod ha₀.norm).const_mul C
  apply hmajor.mono' hmeas
  filter_upwards [(Measure.quasiMeasurePreserving_snd
      (μ := timeMeasure) (ν := (volume : Measure Plane))).ae hball,
    (Measure.quasiMeasurePreserving_fst
      (μ := timeMeasure) (ν := (volume : Measure Plane))).ae (ae_restrict_mem measurableSet_Icc)]
      with p hp ht
  change ‖a₀ p.2 * fderiv ℝ φ (extendedFlow X p.1 p.2 - b p.1)
    (u p.1 (extendedFlow X p.1 p.2) - b' p.1)‖ ≤ C * ((U + ‖b' p.1‖) * ‖a₀ p.2‖)
  by_cases hz : a₀ p.2 = 0
  · simp only [hz, zero_mul, norm_zero, mul_zero, le_refl]
  · have hnorm : ‖extendedFlow X p.1 p.2 - b p.1‖ ≤ R + B := by
      rw [extendedFlow_eq X ht]
      exact (norm_sub_le _ _).trans (add_le_add
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hp p.1 ht hz) (hcenter p.1 ht))
    have hgradBound : ‖fderiv ℝ φ (extendedFlow X p.1 p.2 - b p.1)‖ ≤ C :=
      (hbounds _ (by simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm)).2
    have hvBound : ‖u p.1 (extendedFlow X p.1 p.2) - b' p.1‖ ≤ U + ‖b' p.1‖ :=
      (norm_sub_le _ _).trans (add_le_add (hspeed p.1 ht _) le_rfl)
    rw [norm_mul]
    have heval := (fderiv ℝ φ (extendedFlow X p.1 p.2 - b p.1)).le_opNorm
      (u p.1 (extendedFlow X p.1 p.2) - b' p.1)
    exact (mul_le_mul_of_nonneg_left (heval.trans
      (mul_le_mul hgradBound hvBound (norm_nonneg _) hC)) (norm_nonneg _)).trans_eq (by ring)

/-- The center term comes from subtracting the center's actual derivative
in the pathwise chain rule; it is not a postulated centered moment law. -/
theorem moving_FTC_along_trajectories {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {b b' : ℝ → Plane} (hb : AbsolutelyContinuousOnInterval b 0 1)
    (hbd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), HasDerivAt b (b' t) t)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (hc : HasCompactSupport a₀) {U : ℝ} (hU : 0 ≤ U)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∀ᵐ x ∂(volume : Measure Plane), ∀ t ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun s => a₀ x * fderiv ℝ φ (X s x - b s) (u s (X s x) - b' s)) volume 0 t ∧
      (∫ s in 0..t, a₀ x * fderiv ℝ φ (X s x - b s) (u s (X s x) - b' s)) =
        a₀ x * (φ (X t x - b t) - φ (x - b 0)) := by
  obtain ⟨R, hR, hball⟩ := exists_coarse_label_ball hflow hc hU hspeed
  obtain ⟨B, hB, hcenter⟩ := exists_center_bound hb
  obtain ⟨_, _, _, K, hLip⟩ := exists_test_bounds hφ (show 0 < R + B by linarith)
  filter_upwards [hflow.trajectories, hball] with x hx hballx
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le ht.1, uIcc_of_le zero_le_one] using Icc_subset_Icc le_rfl ht.2
  have hg : AbsolutelyContinuousOnInterval (fun s => a₀ x * φ (X s x - b s)) 0 t := by
    by_cases hz : a₀ x = 0
    · simp only [hz, zero_mul]
      exact (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
    · apply (ac_comp_lipschitzOn (hx.1.sub hb) hLip ?_).const_mul (a₀ x) |>.mono hsub
      intro s hs
      have hsphys : s ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hs
      have hX : ‖X s x‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hballx s hsphys hz
      simpa only [Metric.mem_closedBall, dist_zero_right, Pi.sub_apply] using
        (norm_sub_le (X s x) (b s)).trans (add_le_add hX (hcenter s hsphys))
  have hderiv : deriv (fun s => a₀ x * φ (X s x - b s)) =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 t)]
      (fun s => a₀ x * fderiv ℝ φ (X s x - b s) (u s (X s x) - b' s)) := by
    have hmono : ae ((volume : Measure ℝ).restrict (Ioo 0 t)) ≤
        ae ((volume : Measure ℝ).restrict (Ioo 0 1)) :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl)
    filter_upwards [hx.2.2.filter_mono hmono, hbd.filter_mono hmono] with s hs hbs
    exact (((hφ.differentiable (by norm_num) (X s x - b s)).hasFDerivAt.comp_hasDerivAt s
      (hs.sub hbs)).const_mul (a₀ x)).deriv
  have hint : Integrable (deriv (fun s => a₀ x * φ (X s x - b s)))
      ((volume : Measure ℝ).restrict (Ioo 0 t)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hg.intervalIntegrable_deriv
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr (hint.congr hderiv), ?_⟩
  calc
    _ = ∫ s in Ioo 0 t, deriv (fun s => a₀ x * φ (X s x - b s)) s := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hderiv.symm
    _ = ∫ s in 0..t, deriv (fun s => a₀ x * φ (X s x - b s)) s := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    _ = _ := by
      rw [hg.integral_deriv_eq_sub, hx.2.1]
      ring

theorem integrable_moving_label_moment {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {b : ℝ → Plane} (hb : AbsolutelyContinuousOnInterval b 0 1)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x : Plane => a₀ x * φ (X t x - b t)) volume := by
  obtain ⟨R, hR, hball⟩ := exists_coarse_label_ball hflow hc hU hspeed
  obtain ⟨B, hB, hcenter⟩ := exists_center_bound hb
  obtain ⟨C, _, hbounds, _⟩ := exists_test_bounds hφ (show 0 < R + B by linarith)
  have hmeas : AEStronglyMeasurable (fun x : Plane => a₀ x * φ (X t x - b t)) volume :=
    ha₀.aestronglyMeasurable.mul (hφ.continuous.measurable.comp
      (((hflow.inverse_at t ht).measurePreserving.measurable).sub measurable_const)).aestronglyMeasurable
  apply (ha₀.norm.const_mul C).mono' hmeas
  filter_upwards [hball] with x hx
  by_cases hz : a₀ x = 0
  · simp only [hz, zero_mul, norm_zero, mul_zero, le_refl]
  · have hX : ‖X t x‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx t ht hz
    have hm : X t x - b t ∈ Metric.closedBall 0 (R + B) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (norm_sub_le (X t x) (b t)).trans (add_le_add hX (hcenter t ht))
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hbounds _ hm).1 (norm_nonneg _)).trans_eq (mul_comm _ _)

def movingLabelMoment (φ : Plane → ℝ) (b : ℝ → Plane)
    (X : ℝ → Plane → Plane) (a₀ : Plane → ℝ) (t : ℝ) : ℝ := ∫ x : Plane, a₀ x * φ (X t x - b t)

def integratedMovingLabelRate (φ : Plane → ℝ) (b b' : ℝ → Plane)
    (u X : ℝ → Plane → Plane) (a₀ : Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Plane, movingLabelDensity φ b b' u X a₀ (t, x)

theorem movingLabelMoment_integral_equation {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {b b' : ℝ → Plane} (hb : AbsolutelyContinuousOnInterval b 0 1)
    (hb' : Integrable b' timeMeasure)
    (hbd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), HasDerivAt b (b' t) t)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    movingLabelMoment φ b X a₀ t = (∫ x : Plane, a₀ x * φ (x - b 0)) +
      ∫ s in 0..t, integratedMovingLabelRate φ b b' u X a₀ s := by
  have hD := integrable_movingLabelDensity hφ hb hb' hflow ha₀ hc hu hU hspeed
  have hDt : Integrable (movingLabelDensity φ b b' u X a₀)
      (((volume : Measure ℝ).restrict (Icc 0 t)).prod (volume : Measure Plane)) :=
    hD.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl) le_rfl)
  have hinit : Integrable (fun x : Plane => a₀ x * φ (x - b 0)) volume := by
    have hm := integrable_moving_label_moment hφ hb hflow ha₀ hc hU hspeed (t := 0) (by simp)
    apply hm.congr
    filter_upwards [hflow.trajectories] with x hx
    rw [hx.2.1]
  have hm := integrable_moving_label_moment hφ hb hflow ha₀ hc hU hspeed ht
  have hFubini : (∫ s in 0..t, integratedMovingLabelRate φ b b' u X a₀ s) =
      movingLabelMoment φ b X a₀ t - ∫ x : Plane, a₀ x * φ (x - b 0) := by
    calc
      _ = ∫ s in Icc 0 t, ∫ x : Plane, movingLabelDensity φ b b' u X a₀ (s, x) := by
        rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
          integral_Icc_eq_integral_Ioo]
        rfl
      _ = ∫ x : Plane, ∫ s in Icc 0 t, movingLabelDensity φ b b' u X a₀ (s, x) :=
        integral_integral_swap hDt
      _ = ∫ x : Plane, a₀ x * (φ (X t x - b t) - φ (x - b 0)) := by
        apply integral_congr_ae
        filter_upwards [moving_FTC_along_trajectories hφ hb hbd hflow hc hU hspeed] with x hx
        calc
          _ = ∫ s in Icc 0 t, a₀ x * fderiv ℝ φ (X s x - b s) (u s (X s x) - b' s) := by
            apply setIntegral_congr_fun measurableSet_Icc
            intro s hs
            change a₀ x * fderiv ℝ φ (extendedFlow X s x - b s) (u s (extendedFlow X s x) - b' s) =
              a₀ x * fderiv ℝ φ (X s x - b s) (u s (X s x) - b' s)
            rw [extendedFlow_eq X ⟨hs.1, hs.2.trans ht.2⟩]
          _ = ∫ s in 0..t, a₀ x * fderiv ℝ φ (X s x - b s) (u s (X s x) - b' s) := by
            rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
              integral_Icc_eq_integral_Ioo]
          _ = _ := (hx t ht).2
      _ = _ := by
        simp only [mul_sub]
        exact integral_sub hm hinit
  dsimp only [movingLabelMoment] at hFubini ⊢
  linarith

theorem integrable_movingDensity {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {b b' : ℝ → Plane} (hb : AbsolutelyContinuousOnInterval b 0 1)
    (hb' : Integrable b' timeMeasure)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (movingDensity φ b b' a u) (timeMeasure.prod (volume : Measure Plane)) := by
  have ha' := ha
  have hu' := hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at ha' hu'
  have hposition : AEStronglyMeasurable (fun p : ℝ × Plane => p.2 - b p.1)
      (timeMeasure.prod (volume : Measure Plane)) :=
    measurable_snd.aestronglyMeasurable.sub (aestronglyMeasurable_center hb).comp_fst
  have hgrad := (hφ.continuous_fderiv (by norm_num)).comp_aestronglyMeasurable hposition
  have hmeas : AEStronglyMeasurable (movingDensity φ b b' a u)
      (timeMeasure.prod (volume : Measure Plane)) :=
    ha'.mul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hgrad.prodMk (hu'.sub hb'.aestronglyMeasurable.comp_fst)))
  have hD := integrable_movingLabelDensity hφ hb hb' hflow ha₀ hc hu hU hspeed
  have hcomp := hmeas.comp_quasiMeasurePreserving
    (extendedFlow_measurePreserving hflow).quasiMeasurePreserving
  have heq : (movingDensity φ b b' a u ∘ (fun p : ℝ × Plane => (p.1, extendedFlow X p.1 p.2)))
      =ᵐ[timeMeasure.prod (volume : Measure Plane)] movingLabelDensity φ b b' u X a₀ := by
    apply ae_eq_of_ae_ae hcomp hD.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [htransport t ht] with x hx
    change a t (extendedFlow X t x) * fderiv ℝ φ (extendedFlow X t x - b t)
      (u t (extendedFlow X t x) - b' t) = a₀ x * fderiv ℝ φ (extendedFlow X t x - b t)
        (u t (extendedFlow X t x) - b' t)
    rw [extendedFlow_eq X ht, hx]
  exact ((extendedFlow_measurePreserving hflow).integrable_comp hmeas).mp (hD.congr heq.symm)

theorem movingRate_eq_integratedMovingLabelRate_ae {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {b b' : ℝ → Plane} (hb : AbsolutelyContinuousOnInterval b 0 1)
    (hb' : Integrable b' timeMeasure)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    movingRate φ b b' a u =ᵐ[timeMeasure] integratedMovingLabelRate φ b b' u X a₀ := by
  have hD := integrable_movingDensity hφ hb hb' hflow htransport ha₀ hc ha hu hU hspeed
  filter_upwards [hD.prod_right_ae, ae_restrict_mem measurableSet_Icc] with t ht htphys
  have hchange := integral_comp_measurePreserving (hflow.inverse_at t htphys).measurePreserving
    ht.aestronglyMeasurable
  change (∫ x : Plane, a t (X t x) * fderiv ℝ φ (X t x - b t) (u t (X t x) - b' t)) =
    movingRate φ b b' a u t at hchange
  rw [← hchange]
  apply integral_congr_ae
  filter_upwards [htransport t htphys] with x hx
  change a t (X t x) * fderiv ℝ φ (X t x - b t) (u t (X t x) - b' t) =
    a₀ x * fderiv ℝ φ (extendedFlow X t x - b t) (u t (extendedFlow X t x) - b' t)
  rw [hx, extendedFlow_eq X htphys]

/-- Genuine moving-center differentiation from pathwise AC/chain rule and
absolute Fubini. The center's derivative is an actual a.e. derivative,
not a moment evolution assumption. -/
theorem movingMoment_transport {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {b b' : ℝ → Plane} (hb : AbsolutelyContinuousOnInterval b 0 1)
    (hb' : Integrable b' timeMeasure)
    (hbd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), HasDerivAt b (b' t) t)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (movingRate φ b b' a u) timeMeasure ∧
    AbsolutelyContinuousOnInterval (movingMoment φ b a) 0 1 ∧
    (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
      HasDerivAt (movingMoment φ b a) (movingRate φ b b' a u t) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun x : Plane => a t x * φ (x - b t)) volume ∧
      movingMoment φ b a t = (∫ x : Plane, a₀ x * φ (x - b 0)) +
        ∫ s in 0..t, movingRate φ b b' a u s := by
  have hD := integrable_movingDensity hφ hb hb' hflow htransport ha₀ hc ha hu hU hspeed
  have hr : Integrable (movingRate φ b b' a u) timeMeasure := hD.integral_prod_left
  have hreq := movingRate_eq_integratedMovingLabelRate_ae hφ hb hb' hflow htransport ha₀ hc ha hu hU hspeed
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    weighted_transport hflow htransport ha₀ ht (fun x => φ (x - b t))
      (hφ.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (integrable_moving_label_moment hφ hb hflow ha₀ hc hU hspeed ht)
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      movingMoment φ b a t = (∫ x : Plane, a₀ x * φ (x - b 0)) + ∫ s in 0..t, movingRate φ b b' a u s := by
    rw [show movingMoment φ b a t = movingLabelMoment φ b X a₀ t from (hm t ht).2,
      movingLabelMoment_integral_equation hφ hb hb' hbd hflow ha₀ hc hu hU hspeed ht]
    congr 1
    simp only [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      ← integral_Icc_eq_integral_Ioo]
    apply integral_congr_ae
    exact (hreq.filter_mono
      (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))).symm
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hr heq
  exact ⟨hr, hac, hd, fun t ht => ⟨(hm t ht).1, heq t ht⟩⟩

/-- All center regularity and center-rate integrability are derived from
the actual transported first moment. For the source mass-one densities,
this first moment is exactly the centroid. -/
theorem centroid_testMoment_transport {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (movingRate φ (centroid a) (centroidRate a u) a u) timeMeasure ∧
    AbsolutelyContinuousOnInterval (movingMoment φ (centroid a) a) 0 1 ∧
    (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
      HasDerivAt (movingMoment φ (centroid a) a)
        (movingRate φ (centroid a) (centroidRate a u) a u t) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun x : Plane => a t x * φ (x - centroid a t)) volume ∧
      movingMoment φ (centroid a) a t = (∫ x : Plane, a₀ x * φ (x - centroid a 0)) +
        ∫ s in 0..t, movingRate φ (centroid a) (centroidRate a u) a u s := by
  obtain ⟨hb', hb, hbd, _⟩ := centroid_transport hflow htransport ha₀ hc ha hu hU hspeed
  exact movingMoment_transport hφ hb hb' hbd hflow htransport ha₀ hc ha hu hU hspeed

def centeredMoment (k : ℕ) (a : ℝ → Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Plane, a t x * ‖x - centroid a t‖ ^ (2 * k)

def centeredRate (k : ℕ) (a : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  ∫ x : Plane, a t x * ((2 * k : ℕ) : ℝ) * ‖x - centroid a t‖ ^ (2 * (k - 1)) *
    inner ℝ (x - centroid a t) (u t x - centroidRate a u t)

theorem centeredMoment_eq_movingMoment (k : ℕ) (a : ℝ → Plane → ℝ) :
    centeredMoment k a = movingMoment (radialTest 0 k) (centroid a) a := by
  funext t
  simp only [centeredMoment, movingMoment, radialTest, sub_zero, pow_mul]

theorem centeredRate_eq_movingRate (k : ℕ) (a : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) :
    centeredRate k a u = movingRate (radialTest 0 k) (centroid a) (centroidRate a u) a u := by
  funext t
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [movingDensity, fderiv_radialTest_apply, sub_zero, Nat.cast_mul, Nat.cast_ofNat, pow_mul]
    ring

/-- The genuine moving-centroid even-moment material laws. In particular
k=1 is the variance and k=12 is the exact source24th moment. -/
theorem centeredMoment_transport {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (k : ℕ) :
    Integrable (centeredRate k a u) timeMeasure ∧
    AbsolutelyContinuousOnInterval (centeredMoment k a) 0 1 ∧
    (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
      HasDerivAt (centeredMoment k a) (centeredRate k a u t) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun x : Plane => a t x * ‖x - centroid a t‖ ^ (2 * k)) volume ∧
      centeredMoment k a t = (∫ x : Plane, a₀ x * ‖x - centroid a 0‖ ^ (2 * k)) +
        ∫ s in 0..t, centeredRate k a u s := by
  simpa only [← centeredRate_eq_movingRate, ← centeredMoment_eq_movingMoment,
    radialTest, sub_zero, ← pow_mul] using
    centroid_testMoment_transport (contDiff_radialTest 0 k) hflow htransport ha₀ hc ha hu hU hspeed

theorem centeredTwentyFour_transport {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    let M := fun t => ∫ x : Plane, a t x * ‖x - centroid a t‖ ^ 24
    let D := fun t => ∫ x : Plane, a t x * 24 * ‖x - centroid a t‖ ^ 22 *
      inner ℝ (x - centroid a t) (u t x - centroidRate a u t)
    Integrable D timeMeasure ∧ AbsolutelyContinuousOnInterval M 0 1 ∧
    (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), HasDerivAt M (D t) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun x : Plane => a t x * ‖x - centroid a t‖ ^ 24) volume ∧
      M t = (∫ x : Plane, a₀ x * ‖x - centroid a 0‖ ^ 24) + ∫ s in 0..t, D s := by
  have h := centeredMoment_transport hflow htransport ha₀ hc ha hu hU hspeed 12
  unfold centeredMoment centeredRate at h
  norm_num only [Nat.reduceMul, Nat.reduceSub, Nat.cast_ofNat] at h
  exact h

/-- The initial centroid is computed from the actual initial datum; this
uses the true initial trajectory identity and exact transport at time0. -/
theorem centroid_initial {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X) :
    centroid a 0 = ∫ x : Plane, a₀ x • x := by
  apply integral_congr_ae
  filter_upwards [hflow.trajectories, htransport 0 (by simp)] with x hx ht
  rw [hx.2.1] at ht
  rw [ht]

/-- The centered first moment of the actual transported mass-one density
is zero at every physical time. Integrability is part of the conclusion. -/
theorem centered_first_moment {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀) (hmass : (∫ x : Plane, a₀ x) = 1)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x : Plane => a t x • (x - centroid a t)) volume ∧
      (∫ x : Plane, a t x • (x - centroid a t)) = 0 := by
  obtain ⟨haint, hmass_t⟩ := Invariants.casimirs_at_every_time hflow htransport id ha₀ t ht
  change Integrable (a t) volume at haint
  change (∫ x : Plane, a t x) = ∫ x : Plane, a₀ x at hmass_t
  have hpos := integrable_position_density hflow htransport ha₀ hc hU hspeed ht
  have hconst := haint.smul_const (centroid a t)
  have heq : (fun x : Plane => a t x • (x - centroid a t)) =
      (fun x : Plane => a t x • x - a t x • centroid a t) := by
    funext x
    exact smul_sub _ _ _
  rw [heq]
  refine ⟨hpos.sub hconst, ?_⟩
  rw [integral_sub hpos hconst, integral_smul_const, hmass_t, hmass, one_smul]
  exact sub_self _

/-- Thus the translation term in the actual quadratic-moment derivative
has zero integral for every fixed vector, including the actual center rate. -/
theorem centered_linear_correction {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀) (hmass : (∫ x : Plane, a₀ x) = 1)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : Plane) :
    Integrable (fun x : Plane => a t x * inner ℝ (x - centroid a t) v) volume ∧
      (∫ x : Plane, a t x * inner ℝ (x - centroid a t) v) = 0 := by
  obtain ⟨hint, hzero⟩ := centered_first_moment hflow htransport ha₀ hc hmass hU hspeed ht
  have hL := (innerSL ℝ v).integral_comp_comm hint
  have hi := (innerSL ℝ v).integrable_comp hint
  rw [hzero, map_zero] at hL
  constructor
  · simpa only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm] using hi
  · simpa only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm] using hL

def varianceRate (a : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  2 * ∫ x : Plane, a t x * inner ℝ (x - centroid a t) (u t x)

/-- The proved mass-one centering identity removes the center derivative
from the actual quadratic rate. The required outer integrability follows
from the already proved moving-density product bound. -/
theorem centeredRate_one_eq_varianceRate_ae {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀) (hmass : (∫ x : Plane, a₀ x) = 1)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    centeredRate 1 a u =ᵐ[timeMeasure] varianceRate a u := by
  obtain ⟨hb', hb, _, _⟩ := centroid_transport hflow htransport ha₀ hc ha hu hU hspeed
  have hD := integrable_movingDensity (contDiff_radialTest 0 1) hb hb'
    hflow htransport ha₀ hc ha hu hU hspeed
  filter_upwards [hD.prod_right_ae, ae_restrict_mem measurableSet_Icc] with t ht htphys
  have hinner : Integrable (fun x : Plane => a t x * 2 *
      inner ℝ (x - centroid a t) (u t x - centroidRate a u t)) volume := by
    apply ht.congr
    exact Eventually.of_forall fun x => by
      simp only [movingDensity, fderiv_radialTest_apply, sub_zero, Nat.cast_one, Nat.sub_self,
        pow_zero, one_mul]
      ring
  obtain ⟨hcorrection, hzero⟩ := centered_linear_correction hflow htransport ha₀ hc hmass
    hU hspeed htphys (centroidRate a u t)
  have hsum := integral_add hinner (hcorrection.const_mul 2)
  have heq : (fun x : Plane => a t x * 2 *
      inner ℝ (x - centroid a t) (u t x - centroidRate a u t) +
      2 * (a t x * inner ℝ (x - centroid a t) (centroidRate a u t))) =
      (fun x : Plane => 2 * (a t x * inner ℝ (x - centroid a t) (u t x))) := by
    funext x
    rw [inner_sub_right]
    ring
  rw [heq, integral_const_mul, integral_const_mul, hzero, mul_zero, add_zero] at hsum
  change (∫ x : Plane, a t x * ((2 * 1 : ℕ) : ℝ) * ‖x - centroid a t‖ ^ (2 * (1 - 1)) *
    inner ℝ (x - centroid a t) (u t x - centroidRate a u t)) = varianceRate a u t
  simpa only [varianceRate, Nat.reduceMul, Nat.sub_self, mul_zero, pow_zero, mul_one, Nat.cast_ofNat] using hsum.symm

/-- The literal source variance law, derived from actual mass-one transport:
I'=2∫(x-b)·u dμ. The a.e. derivative, temporal L1 and every-time FTC are
conclusions, and no concentration or support estimate is assumed. -/
theorem variance_transport {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀) (hmass : (∫ x : Plane, a₀ x) = 1)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (varianceRate a u) timeMeasure ∧
    AbsolutelyContinuousOnInterval (centeredMoment 1 a) 0 1 ∧
    (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
      HasDerivAt (centeredMoment 1 a) (varianceRate a u t) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun x : Plane => a t x * ‖x - centroid a t‖ ^ 2) volume ∧
      centeredMoment 1 a t = (∫ x : Plane, a₀ x * ‖x - centroid a 0‖ ^ 2) +
        ∫ s in 0..t, varianceRate a u s := by
  obtain ⟨hr, hac, hd, hm⟩ := centeredMoment_transport hflow htransport ha₀ hc ha hu hU hspeed 1
  have heq := centeredRate_one_eq_varianceRate_ae hflow htransport ha₀ hc hmass ha hu hU hspeed
  refine ⟨hr.congr heq, hac, ?_, ?_⟩
  · filter_upwards [hd, heq.filter_mono
      (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))] with t ht hrate
    rwa [hrate] at ht
  · intro t ht
    refine ⟨by simpa only [Nat.reduceMul] using (hm t ht).1, ?_⟩
    rw [show (∫ x : Plane, a₀ x * ‖x - centroid a 0‖ ^ 2) =
        (∫ x : Plane, a₀ x * ‖x - centroid a 0‖ ^ (2 * 1)) by rfl, (hm t ht).2]
    congr 1
    simp only [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      ← integral_Icc_eq_integral_Ioo]
    exact integral_congr_ae (heq.filter_mono
      (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)))

/-- Actual canonical self-transport has zero variance rate about its actual
moving centroid. The singular self-cancellation, center regularity and
variance differentiation are all proved dependencies. -/
theorem self_transport_variance_conserved {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hTop₀ : MemLp a₀ ⊤ volume) (hc : HasCompactSupport a₀)
    (hmass : (∫ x : Plane, a₀ x) = 1)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hcanonical : ∀ t ∈ Icc (0 : ℝ) 1, u t =ᵐ[volume] canonicalVelocity (a t)) :
    AbsolutelyContinuousOnInterval (centeredMoment 1 a) 0 1 ∧
    (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), HasDerivAt (centeredMoment 1 a) 0 t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, centeredMoment 1 a t = ∫ x : Plane, a₀ x * ‖x - centroid a 0‖ ^ 2 := by
  obtain ⟨_, hac, hd, hm⟩ := variance_transport hflow htransport ha₀ hc hmass ha hu hU hspeed
  have hrate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : varianceRate a u t = 0 := by
    have hcancellation := transported_self_quadratic_cancellation hflow htransport ha₀ hTop₀ hc
      hU hspeed (centroid a t) t ht
    change 2 * (∫ x : Plane, a t x * inner ℝ (x - centroid a t) (u t x)) = 0
    calc
      _ = 2 * ∫ x : Plane, a t x * inner ℝ (x - centroid a t) (canonicalVelocity (a t) x) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hcanonical t ht] with x hx
        rw [hx]
      _ = 0 := by rw [hcancellation.2, mul_zero]
  refine ⟨hac, ?_, ?_⟩
  · filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t ht htphys
    simpa only [hrate t (Ioo_subset_Icc_self htphys)] using ht
  · intro t ht
    rw [(hm t ht).2]
    have hz : (∫ s in 0..t, varianceRate a u s) = 0 := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hrate s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    rw [hz, add_zero]

end EulerLean.Patch.MaterialMoment

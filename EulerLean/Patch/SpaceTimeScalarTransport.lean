import EulerLean.Patch.RadialMomentRate

/-!
# Material FTC for an actual globally C1 spacetime scalar

The scalar is genuinely C1 on the full real time-plane product. Compact
initial support and actual bounded speed choose one finite coarse tube
before all physical times. Scalar and first-derivative bounds, composition
AC, absolute product integrability and weighted change of variables are
proved on that tube. A scalar defined only on an open source tube needs a
separate genuine extension and jet-agreement argument.
-/

noncomputable section

namespace EulerLean.Patch.SpaceTimeScalarTransport

open Set Filter MeasureTheory Measure Euler TransportMoment
open scoped ENNReal Topology NNReal

def timeDerivative (P : ℝ × Plane → ℝ) (p : ℝ × Plane) : ℝ :=
  fderiv ℝ P p (1, 0)

def spatialDerivative (P : ℝ × Plane → ℝ) (p : ℝ × Plane) (v : Plane) : ℝ :=
  fderiv ℝ P p (0, v)

def labelDifferentialDensity (P : ℝ × Plane → ℝ) (d : ℝ × Plane → ℝ × Plane)
    (X : ℝ → Plane → Plane) (a₀ : Plane → ℝ) (p : ℝ × Plane) : ℝ :=
  a₀ p.2 * fderiv ℝ P (p.1, extendedFlow X p.1 p.2) (d (p.1, extendedFlow X p.1 p.2))

def differentialDensity (P : ℝ × Plane → ℝ) (d : ℝ × Plane → ℝ × Plane)
    (a : ℝ → Plane → ℝ) (p : ℝ × Plane) : ℝ := a p.1 p.2 * fderiv ℝ P p (d p)

def materialDirection (u : ℝ → Plane → Plane) (p : ℝ × Plane) : ℝ × Plane := (1, u p.1 p.2)

def materialDensity (P : ℝ × Plane → ℝ) (a : ℝ → Plane → ℝ)
    (u : ℝ → Plane → Plane) := differentialDensity P (materialDirection u) a

def moment (P : ℝ × Plane → ℝ) (a : ℝ → Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Plane, a t x * P (t, x)

def rate (P : ℝ × Plane → ℝ) (a : ℝ → Plane → ℝ)
    (u : ℝ → Plane → Plane) (t : ℝ) : ℝ := ∫ x : Plane, materialDensity P a u (t, x)

def labelMoment (P : ℝ × Plane → ℝ) (X : ℝ → Plane → Plane) (a₀ : Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Plane, a₀ x * P (t, X t x)

def labelRate (P : ℝ × Plane → ℝ) (u X : ℝ → Plane → Plane) (a₀ : Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Plane, labelDifferentialDensity P (materialDirection u) X a₀ (t, x)

theorem hasDerivAt_time {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P) (p : ℝ × Plane) :
    HasDerivAt (fun s : ℝ => P (s, p.2)) (timeDerivative P p) p.1 := by
  convert!
    ((hP.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))) using 1

theorem hasFDerivAt_space {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P) (p : ℝ × Plane) :
    HasFDerivAt (fun x : Plane => P (p.1, x))
      ((fderiv ℝ P p).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) p.2 := by
  have hpair : HasFDerivAt (fun x : Plane => (p.1, x))
      (ContinuousLinearMap.inr ℝ ℝ Plane) p.2 := by
    convert! ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) p.2)) using 1
  exact (hP.differentiable (by norm_num) p).hasFDerivAt.comp p.2 hpair

theorem spatialDerivative_eq_fderiv {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    (p : ℝ × Plane) (v : Plane) :
    spatialDerivative P p v = fderiv ℝ (fun x : Plane => P (p.1, x)) p.2 v := by
  rw [(hasFDerivAt_space hP p).fderiv]
  rfl

theorem materialDensity_eq_sum (P : ℝ × Plane → ℝ) (a : ℝ → Plane → ℝ)
    (u : ℝ → Plane → Plane) (p : ℝ × Plane) :
    materialDensity P a u p = a p.1 p.2 * timeDerivative P p +
      a p.1 p.2 * spatialDerivative P p (u p.1 p.2) := by
  simp only [materialDensity, differentialDensity, materialDirection, timeDerivative, spatialDerivative]
  rw [show ((1 : ℝ), u p.1 p.2) = (1, 0) + (0, u p.1 p.2) by simp, map_add, mul_add]

theorem mem_coarse_tube {t R : ℝ} {x : Plane} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Metric.closedBall (0 : Plane) R) :
    (t, x) ∈ Metric.closedBall (0 : ℝ × Plane) (max 1 R) := by
  simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  rw [Prod.norm_def, Real.norm_of_nonneg ht.1]
  exact max_le (ht.2.trans (le_max_left _ _)) (hx.trans (le_max_right _ _))

theorem exists_scalar_bounds {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P) (S : ℝ) :
    ∃ C ≥ 0, (∀ p ∈ Metric.closedBall (0 : ℝ × Plane) S,
      ‖P p‖ ≤ C ∧ ‖fderiv ℝ P p‖ ≤ C) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K P (Metric.closedBall 0 S) := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℝ × Plane) S).exists_bound_of_continuousOn
    hP.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : ℝ × Plane) S).exists_bound_of_continuousOn
    (hP.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨K, hK⟩ := hP.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : ℝ × Plane) S) (isCompact_closedBall 0 S)
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, ?_, K, hK⟩
  intro p hp
  exact ⟨(hC₁ p hp).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hC₂ p hp).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Every actual differential direction with a genuine physical bound
has an absolutely integrable weighted label density on the fixed tube. -/
theorem integrable_labelDifferentialDensity {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {d : ℝ × Plane → ℝ × Plane} (hd : AEStronglyMeasurable d WeakEquation.spacetimeVolume)
    {D : ℝ} (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖d (t, x)‖ ≤ D) :
    Integrable (labelDifferentialDensity P d X a₀) (timeMeasure.prod (volume : Measure Plane)) := by
  obtain ⟨R, _, hball⟩ := RadialMomentRate.exists_coarse_label_ball hflow hc hU hspeed
  obtain ⟨C, hC, hb, _⟩ := exists_scalar_bounds hP (max 1 R)
  have hd' := hd
  rw [spacetimeVolume_eq_timeMeasure_prod] at hd'
  have hdir := hd'.comp_quasiMeasurePreserving (extendedFlow_measurePreserving hflow).quasiMeasurePreserving
  have hp : Measurable (fun p : ℝ × Plane => (p.1, extendedFlow X p.1 p.2)) :=
    measurable_fst.prodMk (measurable_extendedFlow hflow)
  have hgrad := (hP.continuous_fderiv (by norm_num)).measurable.comp hp
  have hm : AEStronglyMeasurable (labelDifferentialDensity P d X a₀)
      (timeMeasure.prod (volume : Measure Plane)) :=
    ha₀.aestronglyMeasurable.comp_snd.mul
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hgrad.aestronglyMeasurable.prodMk hdir))
  have hi : Integrable (fun p : ℝ × Plane => ‖a₀ p.2‖) (timeMeasure.prod (volume : Measure Plane)) := by
    simpa only [one_mul] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) timeMeasure).mul_prod ha₀.norm
  apply (hi.const_mul (C * D)).mono' hm
  filter_upwards [quasiMeasurePreserving_snd.ae hball,
    quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with p hp ht
  change ‖a₀ p.2 * _‖ ≤ (C * D) * ‖a₀ p.2‖
  by_cases hz : a₀ p.2 = 0
  · simp only [hz, zero_mul, norm_zero, mul_zero, le_refl]
  have hx : (p.1, extendedFlow X p.1 p.2) ∈ Metric.closedBall (0 : ℝ × Plane) (max 1 R) := by
    rw [extendedFlow_eq X ht]
    exact mem_coarse_tube ht (hp p.1 ht hz)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left
    (((fderiv ℝ P (p.1, extendedFlow X p.1 p.2)).le_opNorm _).trans
      (mul_le_mul (hb _ hx).2 (hD p.1 ht _) (norm_nonneg _) hC)) (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- The single common conull family of actual trajectories obeys the
weighted spacetime chain rule and AC FTC at every physical time. -/
theorem FTC_along_trajectories {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (hc : HasCompactSupport a₀) {U : ℝ} (hU : 0 ≤ U)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∀ᵐ x ∂(volume : Measure Plane), ∀ t ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun s => a₀ x * fderiv ℝ P (s, X s x) (1, u s (X s x))) volume 0 t ∧
      (∫ s in 0..t, a₀ x * fderiv ℝ P (s, X s x) (1, u s (X s x))) =
        a₀ x * (P (t, X t x) - P (0, x)) := by
  obtain ⟨R, _, hball⟩ := RadialMomentRate.exists_coarse_label_ball hflow hc hU hspeed
  obtain ⟨_, _, _, K, hLip⟩ := exists_scalar_bounds hP (max 1 R)
  filter_upwards [hflow.trajectories, hball] with x hx hb
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le ht.1, uIcc_of_le zero_le_one] using Icc_subset_Icc le_rfl ht.2
  have hac : AbsolutelyContinuousOnInterval (fun s => a₀ x * P (s, X s x)) 0 t := by
    by_cases hz : a₀ x = 0
    · simp only [hz, zero_mul]
      exact (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
    have hid : AbsolutelyContinuousOnInterval (fun s : ℝ => s) 0 1 :=
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    apply ((RadialMomentRate.ac_comp_lipschitzOn
      (absolutelyContinuousOnInterval_prodMk hid hx.1) hLip ?_).const_mul (a₀ x)).mono hsub
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hs
    exact mem_coarse_tube hs' (hb s hs' hz)
  have hd : deriv (fun s => a₀ x * P (s, X s x)) =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 t)]
      (fun s => a₀ x * fderiv ℝ P (s, X s x) (1, u s (X s x))) := by
    filter_upwards [hx.2.2.filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl))] with s hs
    exact (((hP.differentiable (by norm_num) (s, X s x)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk hs)).const_mul (a₀ x)).deriv
  have hi : Integrable (deriv (fun s => a₀ x * P (s, X s x)))
      ((volume : Measure ℝ).restrict (Ioo 0 t)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hac.intervalIntegrable_deriv
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr (hi.congr hd), ?_⟩
  calc
    _ = ∫ s in Ioo 0 t, deriv (fun s => a₀ x * P (s, X s x)) s := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hd.symm
    _ = ∫ s in 0..t, deriv (fun s => a₀ x * P (s, X s x)) s := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    _ = _ := by rw [hac.integral_deriv_eq_sub, hx.2.1]; ring

theorem materialDirection_bound {u : ℝ → Plane → Plane} {U : ℝ} (hU : 0 ≤ U)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    ‖materialDirection u (t, x)‖ ≤ 1 + U := by
  simp only [materialDirection, Prod.norm_def, norm_one]
  exact max_le (by linarith) ((hspeed t ht x).trans (by linarith))

theorem integrable_label_material {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (labelDifferentialDensity P (materialDirection u) X a₀)
      (timeMeasure.prod (volume : Measure Plane)) :=
  integrable_labelDifferentialDensity hP hflow ha₀ hc hU hspeed
    (aestronglyMeasurable_const.prodMk hu) (fun _ ht x => materialDirection_bound hU hspeed ht x)

theorem integrable_label_moment {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x : Plane => a₀ x * P (t, X t x)) volume := by
  obtain ⟨R, _, hball⟩ := RadialMomentRate.exists_coarse_label_ball hflow hc hU hspeed
  obtain ⟨C, _, hb, _⟩ := exists_scalar_bounds hP (max 1 R)
  have hp : Measurable (fun x : Plane => (t, X t x)) :=
    measurable_const.prodMk (hflow.inverse_at t ht).measurePreserving.measurable
  apply (ha₀.norm.const_mul C).mono'
    (ha₀.aestronglyMeasurable.mul (hP.continuous.measurable.comp hp).aestronglyMeasurable)
  filter_upwards [hball] with x hx
  change ‖a₀ x * P (t, X t x)‖ ≤ C * ‖a₀ x‖
  by_cases hz : a₀ x = 0
  · simp only [hz, zero_mul, norm_zero, mul_zero, le_refl]
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hb _ (mem_coarse_tube ht (hx t ht hz))).1
    (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- True label-product integrability precedes this Fubini/FTC step. -/
theorem labelMoment_integral_equation {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    labelMoment P X a₀ t = (∫ x : Plane, a₀ x * P (0, x)) + ∫ s in 0..t, labelRate P u X a₀ s := by
  have hD := integrable_label_material hP hflow ha₀ hc hu hU hspeed
  have hDt : Integrable (labelDifferentialDensity P (materialDirection u) X a₀)
      (((volume : Measure ℝ).restrict (Icc 0 t)).prod (volume : Measure Plane)) :=
    hD.mono_measure (Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl) le_rfl)
  have hm := integrable_label_moment hP hflow ha₀ hc hU hspeed ht
  have hi : Integrable (fun x : Plane => a₀ x * P (0, x)) volume := by
    apply (integrable_label_moment hP hflow ha₀ hc hU hspeed (t := 0) (by simp)).congr
    filter_upwards [hflow.trajectories] with x hx
    rw [hx.2.1]
  have heq : (∫ s in 0..t, labelRate P u X a₀ s) = labelMoment P X a₀ t - ∫ x : Plane, a₀ x * P (0, x) := by
    calc
      _ = ∫ s in Icc 0 t, ∫ x : Plane, labelDifferentialDensity P (materialDirection u) X a₀ (s, x) := by
        rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
        rfl
      _ = ∫ x : Plane, (∫ s in Icc 0 t, labelDifferentialDensity P (materialDirection u) X a₀ (s, x)) :=
        integral_integral_swap hDt
      _ = ∫ x : Plane, a₀ x * (P (t, X t x) - P (0, x)) := by
        apply integral_congr_ae
        filter_upwards [FTC_along_trajectories hP hflow hc hU hspeed] with x hx
        calc
          _ = ∫ s in Icc 0 t, a₀ x * fderiv ℝ P (s, X s x) (1, u s (X s x)) := by
            apply setIntegral_congr_fun measurableSet_Icc
            intro s hs
            simp only [labelDifferentialDensity, materialDirection,
              extendedFlow_eq X (show s ∈ Icc (0 : ℝ) 1 from ⟨hs.1, hs.2.trans ht.2⟩)]
          _ = ∫ s in 0..t, a₀ x * fderiv ℝ P (s, X s x) (1, u s (X s x)) := by
            rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
          _ = _ := (hx t ht).2
      _ = _ := by simp only [mul_sub]; exact integral_sub hm hi
  linarith

/-- Joint measurable modifications are used before reversing Fubini;
per-time exact-transport exceptional sets retain their original scope. -/
theorem integrable_differentialDensity {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (Function.uncurry a) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {d : ℝ × Plane → ℝ × Plane} (hd : AEStronglyMeasurable d WeakEquation.spacetimeVolume)
    {D : ℝ} (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖d (t, x)‖ ≤ D) :
    Integrable (differentialDensity P d a) (timeMeasure.prod (volume : Measure Plane)) := by
  have ha' := ha
  have hd' := hd
  rw [spacetimeVolume_eq_timeMeasure_prod] at ha' hd'
  have hm : AEStronglyMeasurable (differentialDensity P d a)
      (timeMeasure.prod (volume : Measure Plane)) :=
    ha'.mul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hP.continuous_fderiv (by norm_num)).aestronglyMeasurable.prodMk hd'))
  have hl := integrable_labelDifferentialDensity hP hflow ha₀ hc hU hspeed hd hD
  have hp := hm.comp_quasiMeasurePreserving (extendedFlow_measurePreserving hflow).quasiMeasurePreserving
  have heq : (differentialDensity P d a ∘ (fun p : ℝ × Plane => (p.1, extendedFlow X p.1 p.2)))
      =ᵐ[timeMeasure.prod (volume : Measure Plane)] labelDifferentialDensity P d X a₀ := by
    apply RadialMomentRate.ae_eq_of_ae_ae hp hl.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [htransport t ht] with x hx
    simp only [Function.comp_def, differentialDensity, labelDifferentialDensity,
      extendedFlow_eq X ht, hx]
  exact ((extendedFlow_measurePreserving hflow).integrable_comp hm).mp (hl.congr heq.symm)

/-- Time and spatial transport pieces have separate genuine absolute
time-plane integrability certificates. -/
theorem integrable_components {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (Function.uncurry a) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (fun p : ℝ × Plane => a p.1 p.2 * timeDerivative P p)
        (timeMeasure.prod (volume : Measure Plane)) ∧
      Integrable (fun p : ℝ × Plane => a p.1 p.2 * spatialDerivative P p (u p.1 p.2))
        (timeMeasure.prod (volume : Measure Plane)) ∧
      Integrable (materialDensity P a u) (timeMeasure.prod (volume : Measure Plane)) := by
  have ht := integrable_differentialDensity hP hflow htransport ha₀ hc ha hU hspeed
    (d := fun _ => ((1 : ℝ), (0 : Plane))) aestronglyMeasurable_const
    (D := 1) (fun _ _ _ => by simp)
  have hx := integrable_differentialDensity hP hflow htransport ha₀ hc ha hU hspeed
    (d := fun p => ((0 : ℝ), u p.1 p.2)) (aestronglyMeasurable_const.prodMk hu)
    (D := U) (fun t ht x => by
      simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] using hspeed t ht x)
  exact ⟨ht, hx, (ht.add hx).congr
    (Eventually.of_forall fun p => (materialDensity_eq_sum P a u p).symm)⟩

theorem rate_eq_labelRate_ae {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (Function.uncurry a) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    rate P a u =ᵐ[timeMeasure] labelRate P u X a₀ := by
  have hi := (integrable_components hP hflow htransport ha₀ hc ha hu hU hspeed).2.2
  filter_upwards [hi.prod_right_ae, ae_restrict_mem measurableSet_Icc] with t hit ht
  have hc := integral_comp_measurePreserving (hflow.inverse_at t ht).measurePreserving hit.aestronglyMeasurable
  change (∫ x : Plane, materialDensity P a u (t, X t x)) = rate P a u t at hc
  rw [← hc]
  apply integral_congr_ae
  filter_upwards [htransport t ht] with x hx
  simp only [materialDensity, differentialDensity, labelDifferentialDensity,
    materialDirection, extendedFlow_eq X ht, hx]

theorem AC_along_trajectories {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (hc : HasCompactSupport a₀) {U : ℝ} (hU : 0 ≤ U)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∀ᵐ x ∂(volume : Measure Plane),
      AbsolutelyContinuousOnInterval (fun t => a₀ x * P (t, X t x)) 0 1 ∧
        ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
          HasDerivAt (fun s => a₀ x * P (s, X s x))
            (a₀ x * fderiv ℝ P (t, X t x) (1, u t (X t x))) t := by
  filter_upwards [FTC_along_trajectories hP hflow hc hU hspeed] with x hx
  have hi : Integrable (fun t => a₀ x * fderiv ℝ P (t, X t x) (1, u t (X t x))) timeMeasure :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (hx 1 (by simp)).1
  apply regularity_of_integral_equation (m₀ := a₀ x * P (0, x)) hi
  intro t ht
  have hh := (hx t ht).2
  linarith

/-- Separate spatial/time integrability justifies the actual split of
the Eulerian material rate, on one conull set of physical times. -/
theorem rate_eq_time_add_space_ae {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (Function.uncurry a) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∀ᵐ t ∂timeMeasure, rate P a u t =
      (∫ x : Plane, a t x * timeDerivative P (t, x)) +
        ∫ x : Plane, a t x * spatialDerivative P (t, x) (u t x) := by
  have hi := integrable_components hP hflow htransport ha₀ hc ha hu hU hspeed
  filter_upwards [hi.1.prod_right_ae, hi.2.1.prod_right_ae] with t ht hx
  change (∫ x : Plane, materialDensity P a u (t, x)) = _
  simp_rw [materialDensity_eq_sum]
  exact integral_add ht hx

/-- The genuine joint-C1 scalar moment has its actual material rate,
absolute time-plane bounds for both terms, and FTC at every physical time. -/
theorem moment_transport {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (Function.uncurry a) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (fun p : ℝ × Plane => a p.1 p.2 * timeDerivative P p)
        (timeMeasure.prod (volume : Measure Plane)) ∧
      Integrable (fun p : ℝ × Plane => a p.1 p.2 * spatialDerivative P p (u p.1 p.2))
        (timeMeasure.prod (volume : Measure Plane)) ∧
      Integrable (rate P a u) timeMeasure ∧
      AbsolutelyContinuousOnInterval (moment P a) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), HasDerivAt (moment P a) (rate P a u t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x : Plane => a t x * P (t, x)) volume ∧
        moment P a t = (∫ x : Plane, a₀ x * P (0, x)) + ∫ s in 0..t, rate P a u s := by
  have hi := integrable_components hP hflow htransport ha₀ hc ha hu hU hspeed
  have hr : Integrable (rate P a u) timeMeasure := hi.2.2.integral_prod_left
  have hreq := rate_eq_labelRate_ae hP hflow htransport ha₀ hc ha hu hU hspeed
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := weighted_transport hflow htransport ha₀ ht
    (fun x => P (t, x)) (hP.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (integrable_label_moment hP hflow ha₀ hc hU hspeed ht)
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : moment P a t =
      (∫ x : Plane, a₀ x * P (0, x)) + ∫ s in 0..t, rate P a u s := by
    rw [show moment P a t = labelMoment P X a₀ t from (hm t ht).2,
      labelMoment_integral_equation hP hflow ha₀ hc hu hU hspeed ht]
    congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hreq.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl))).symm
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hr heq
  exact ⟨hi.1, hi.2.1, hr, hac, hd, fun t ht => ⟨(hm t ht).1, heq t ht⟩⟩

end EulerLean.Patch.SpaceTimeScalarTransport

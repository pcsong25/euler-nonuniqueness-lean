import EulerLean.Patch.TransportMoment
import EulerLean.Patch.HighMoment

/-!
# Actual material differentiation of spatial C1 tests

Source: Section 7.1, PDF pp.75–80. The test's derivative is its genuine
real Fréchet derivative. Its bounds and Lipschitz constant are obtained on
the coarse support ball derived from initial compact support and actual
bounded speed. No concentration or high-moment estimate is assumed.
-/

noncomputable section

namespace EulerLean.Patch.RadialMomentRate

open Set Filter MeasureTheory EulerLean.Euler TransportMoment
open scoped Topology NNReal

/-- A local Lipschitz bound on the actual curve image suffices for AC
composition. Both endpoints in every AC interval lie in that image. -/
theorem ac_comp_lipschitzOn {F : Type*} [PseudoMetricSpace F]
    {f : ℝ → F} {g : F → ℝ} {s : Set F} {a b : ℝ} {K : ℝ≥0}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : LipschitzOnWith K g s)
    (hmap : MapsTo f (uIcc a b) s) :
    AbsolutelyContinuousOnInterval (fun t => g (f t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hf (ε / (K + 1)) (by positivity)
  refine ⟨δ, hδ, fun S hS hlen => ?_⟩
  have hsum := hbound S hS hlen
  calc
    _ ≤ (K : ℝ) * ∑ i ∈ Finset.range S.1, dist (f (S.2 i).1) (f (S.2 i).2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      exact hg.dist_le_mul _ (hmap (hS.1 i hi).1) _ (hmap (hS.1 i hi).2)
    _ ≤ (K : ℝ) * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hsum.le K.coe_nonneg
    _ < (K + 1 : ℝ) * (ε / (K + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-- Per-time a.e. identities become product-a.e. identities once the two
actual product functions have been proved a.e. measurable. -/
theorem ae_eq_of_ae_ae {f g : ℝ × Plane → ℝ}
    (hf : AEStronglyMeasurable f (timeMeasure.prod (volume : Measure Plane)))
    (hg : AEStronglyMeasurable g (timeMeasure.prod (volume : Measure Plane)))
    (h : ∀ᵐ t ∂timeMeasure, ∀ᵐ x ∂(volume : Measure Plane), f (t, x) = g (t, x)) :
    f =ᵐ[timeMeasure.prod (volume : Measure Plane)] g := by
  have hmk : ∀ᵐ t ∂timeMeasure, ∀ᵐ x ∂(volume : Measure Plane),
      hf.mk f (t, x) = hg.mk g (t, x) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk, Measure.ae_ae_of_ae_prod hg.ae_eq_mk, h]
      with t htF htG ht
    filter_upwards [htF, htG, ht] with x hxF hxG hx
    exact hxF.symm.trans (hx.trans hxG)
  have hmkprod : hf.mk f =ᵐ[timeMeasure.prod (volume : Measure Plane)] hg.mk g :=
    (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun hf.stronglyMeasurable_mk.measurable hg.stronglyMeasurable_mk.measurable)).mpr hmk
  exact hf.ae_eq_mk.trans (hmkprod.trans hg.ae_eq_mk.symm)

theorem exists_coarse_label_ball {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (hc : HasCompactSupport a₀) {U : ℝ} (hU : 0 ≤ U)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∃ R > 0, ∀ᵐ x ∂(volume : Measure Plane), ∀ t ∈ Icc (0 : ℝ) 1,
      a₀ x ≠ 0 → X t x ∈ Metric.closedBall 0 R := by
  obtain ⟨R, hR, hsup⟩ := exists_initial_radius hc
  refine ⟨R + U, by linarith, ?_⟩
  filter_upwards [hflow.displacement_of_pointwise_bound hU hspeed] with x hx
  intro t ht hnonzero
  have htri := norm_add_le (X t x - x) x
  rw [sub_add_cancel] at htri
  have hUt : U * t ≤ U := by nlinarith [ht.2]
  simp only [Metric.mem_closedBall, dist_zero_right]
  linarith [hx t ht, hsup x hnonzero]

/-- All test bounds are proved on a finite coarse ball; no globally bounded
derivative is imposed on a polynomial test. -/
theorem exists_test_bounds {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) {R : ℝ} (_hR : 0 < R) :
    ∃ C ≥ 0, (∀ x ∈ Metric.closedBall (0 : Plane) R,
      ‖φ x‖ ≤ C ∧ ‖fderiv ℝ φ x‖ ≤ C) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K φ (Metric.closedBall 0 R) := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : Plane) R).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : Plane) R).exists_bound_of_continuousOn
    (hφ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨K, hK⟩ := hφ.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : Plane) R) (isCompact_closedBall 0 R)
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, ?_, K, hK⟩
  intro x hx
  exact ⟨(hC₁ x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hC₂ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

def testLabelDensity (φ : Plane → ℝ) (u X : ℝ → Plane → Plane) (a₀ : Plane → ℝ)
    (p : ℝ × Plane) : ℝ := a₀ p.2 * fderiv ℝ φ (extendedFlow X p.1 p.2)
      (u p.1 (extendedFlow X p.1 p.2))

def testDensity (φ : Plane → ℝ) (a : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (p : ℝ × Plane) : ℝ := a p.1 p.2 * fderiv ℝ φ p.2 (u p.1 p.2)

def testMoment (φ : Plane → ℝ) (a : ℝ → Plane → ℝ) (t : ℝ) : ℝ := ∫ x : Plane, a t x * φ x

def testRate (φ : Plane → ℝ) (a : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  ∫ x : Plane, testDensity φ a u (t, x)

theorem integrable_testLabelDensity {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (testLabelDensity φ u X a₀) (timeMeasure.prod (volume : Measure Plane)) := by
  obtain ⟨R, hR, hball⟩ := exists_coarse_label_ball hflow hc hU hspeed
  obtain ⟨C, hC, hbounds, _⟩ := exists_test_bounds hφ hR
  have hu' := hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at hu'
  have hvelocity := hu'.comp_quasiMeasurePreserving
    (extendedFlow_measurePreserving hflow).quasiMeasurePreserving
  have hgrad : AEStronglyMeasurable (fun p : ℝ × Plane => fderiv ℝ φ (extendedFlow X p.1 p.2))
      (timeMeasure.prod (volume : Measure Plane)) :=
    (hφ.continuous_fderiv (by norm_num)).comp_aestronglyMeasurable
    (measurable_extendedFlow hflow).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (testLabelDensity φ u X a₀)
      (timeMeasure.prod (volume : Measure Plane)) :=
    ha₀.aestronglyMeasurable.comp_snd.mul
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hgrad.prodMk hvelocity))
  have ha₀prod : Integrable (fun p : ℝ × Plane => ‖a₀ p.2‖)
      (timeMeasure.prod (volume : Measure Plane)) := by
    simpa only [one_mul] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) timeMeasure).mul_prod ha₀.norm
  apply (ha₀prod.const_mul (C * U)).mono' hmeas
  filter_upwards [(Measure.quasiMeasurePreserving_snd
      (μ := timeMeasure) (ν := (volume : Measure Plane))).ae hball,
    (Measure.quasiMeasurePreserving_fst
      (μ := timeMeasure) (ν := (volume : Measure Plane))).ae (ae_restrict_mem measurableSet_Icc)]
      with p hp ht
  change ‖a₀ p.2 * fderiv ℝ φ (extendedFlow X p.1 p.2) (u p.1 (extendedFlow X p.1 p.2))‖ ≤
    (C * U) * ‖a₀ p.2‖
  by_cases hz : a₀ p.2 = 0
  · simp only [hz, zero_mul, norm_zero, mul_zero, le_refl]
  · have hgradBound : ‖fderiv ℝ φ (extendedFlow X p.1 p.2)‖ ≤ C := by
      rw [extendedFlow_eq X ht]
      exact (hbounds _ (hp p.1 ht hz)).2
    rw [norm_mul]
    have heval := (fderiv ℝ φ (extendedFlow X p.1 p.2)).le_opNorm
      (u p.1 (extendedFlow X p.1 p.2))
    exact (mul_le_mul_of_nonneg_left (heval.trans
      (mul_le_mul hgradBound (hspeed p.1 ht _) (norm_nonneg _) hC)) (norm_nonneg _)).trans_eq
        (mul_comm _ _)

/-- The actual chain rule on the common conull family of AC trajectories,
followed by the scalar AC fundamental theorem. -/
theorem test_FTC_along_trajectories {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (hc : HasCompactSupport a₀) {U : ℝ} (hU : 0 ≤ U)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∀ᵐ x ∂(volume : Measure Plane), ∀ t ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun s => a₀ x * fderiv ℝ φ (X s x) (u s (X s x))) volume 0 t ∧
      (∫ s in 0..t, a₀ x * fderiv ℝ φ (X s x) (u s (X s x))) =
        a₀ x * (φ (X t x) - φ x) := by
  obtain ⟨R, hR, hball⟩ := exists_coarse_label_ball hflow hc hU hspeed
  obtain ⟨_, _, _, K, hLip⟩ := exists_test_bounds hφ hR
  filter_upwards [hflow.trajectories, hball] with x hx hb
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le ht.1, uIcc_of_le zero_le_one] using Icc_subset_Icc le_rfl ht.2
  have hg : AbsolutelyContinuousOnInterval (fun s => a₀ x * φ (X s x)) 0 t := by
    by_cases hz : a₀ x = 0
    · simp only [hz, zero_mul]
      exact (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
    · apply (ac_comp_lipschitzOn hx.1 hLip ?_).const_mul (a₀ x) |>.mono hsub
      intro s hs
      exact hb s (by simpa only [uIcc_of_le zero_le_one] using hs) hz
  have hderiv : deriv (fun s => a₀ x * φ (X s x)) =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 t)]
      (fun s => a₀ x * fderiv ℝ φ (X s x) (u s (X s x))) := by
    filter_upwards [hx.2.2.filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl))] with s hs
    exact (((hφ.differentiable (by norm_num) (X s x)).hasFDerivAt.comp_hasDerivAt s hs).const_mul (a₀ x)).deriv
  have hint : Integrable (deriv (fun s => a₀ x * φ (X s x)))
      ((volume : Measure ℝ).restrict (Ioo 0 t)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hg.intervalIntegrable_deriv
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr (hint.congr hderiv), ?_⟩
  calc
    _ = ∫ s in Ioo 0 t, deriv (fun s => a₀ x * φ (X s x)) s := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hderiv.symm
    _ = ∫ s in 0..t, deriv (fun s => a₀ x * φ (X s x)) s := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    _ = _ := by
      rw [hg.integral_deriv_eq_sub, hx.2.1]
      ring

theorem integrable_test_label_moment {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x : Plane => a₀ x * φ (X t x)) volume := by
  obtain ⟨R, hR, hball⟩ := exists_coarse_label_ball hflow hc hU hspeed
  obtain ⟨C, _, hbounds, _⟩ := exists_test_bounds hφ hR
  have hmeas : AEStronglyMeasurable (fun x : Plane => a₀ x * φ (X t x)) volume :=
    ha₀.aestronglyMeasurable.mul
      (hφ.continuous.measurable.comp (hflow.inverse_at t ht).measurePreserving.measurable).aestronglyMeasurable
  apply (ha₀.norm.const_mul C).mono' hmeas
  filter_upwards [hball] with x hx
  by_cases hz : a₀ x = 0
  · simp only [hz, zero_mul, norm_zero, mul_zero, le_refl]
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hbounds _ (hx t ht hz)).1 (norm_nonneg _)).trans_eq (mul_comm _ _)

def testLabelMoment (φ : Plane → ℝ) (X : ℝ → Plane → Plane) (a₀ : Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Plane, a₀ x * φ (X t x)

def integratedTestLabelRate (φ : Plane → ℝ) (u X : ℝ → Plane → Plane) (a₀ : Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Plane, testLabelDensity φ u X a₀ (t, x)

/-- Fubini is applied only after absolute product integrability has been
proved for the actual initial-density-weighted derivative. -/
theorem testLabelMoment_integral_equation {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    testLabelMoment φ X a₀ t = (∫ x : Plane, a₀ x * φ x) +
      ∫ s in 0..t, integratedTestLabelRate φ u X a₀ s := by
  have hD := integrable_testLabelDensity hφ hflow ha₀ hc hu hU hspeed
  have hDt : Integrable (testLabelDensity φ u X a₀)
      (((volume : Measure ℝ).restrict (Icc 0 t)).prod (volume : Measure Plane)) :=
    hD.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl) le_rfl)
  have hinit : Integrable (fun x : Plane => a₀ x * φ x) volume := by
    have hm := integrable_test_label_moment hφ hflow ha₀ hc hU hspeed (t := 0) (by simp)
    apply hm.congr
    filter_upwards [hflow.trajectories] with x hx
    rw [hx.2.1]
  have hm := integrable_test_label_moment hφ hflow ha₀ hc hU hspeed ht
  have hFubini : (∫ s in 0..t, integratedTestLabelRate φ u X a₀ s) =
      testLabelMoment φ X a₀ t - ∫ x : Plane, a₀ x * φ x := by
    calc
      _ = ∫ s in Icc 0 t, ∫ x : Plane, testLabelDensity φ u X a₀ (s, x) := by
        rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
          integral_Icc_eq_integral_Ioo]
        rfl
      _ = ∫ x : Plane, ∫ s in Icc 0 t, testLabelDensity φ u X a₀ (s, x) :=
        integral_integral_swap hDt
      _ = ∫ x : Plane, a₀ x * (φ (X t x) - φ x) := by
        apply integral_congr_ae
        filter_upwards [test_FTC_along_trajectories hφ hflow hc hU hspeed] with x hx
        calc
          _ = ∫ s in Icc 0 t, a₀ x * fderiv ℝ φ (X s x) (u s (X s x)) := by
            apply setIntegral_congr_fun measurableSet_Icc
            intro s hs
            change a₀ x * fderiv ℝ φ (extendedFlow X s x) (u s (extendedFlow X s x)) =
              a₀ x * fderiv ℝ φ (X s x) (u s (X s x))
            rw [extendedFlow_eq X ⟨hs.1, hs.2.trans ht.2⟩]
          _ = ∫ s in 0..t, a₀ x * fderiv ℝ φ (X s x) (u s (X s x)) := by
            rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
              integral_Icc_eq_integral_Ioo]
          _ = _ := (hx t ht).2
      _ = _ := by
        simp only [mul_sub]
        exact integral_sub hm hinit
  dsimp only [testLabelMoment] at hFubini ⊢
  linarith

/-- Product measurability and the per-time exact transport law identify the
true Eulerian density with the integrable label density through the actual
measure-preserving skew map. No uniform exceptional-set transport is assumed. -/
theorem integrable_testDensity {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (testDensity φ a u) (timeMeasure.prod (volume : Measure Plane)) := by
  have ha' := ha
  have hu' := hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at ha' hu'
  have hgrad : AEStronglyMeasurable (fun p : ℝ × Plane => fderiv ℝ φ p.2)
      (timeMeasure.prod (volume : Measure Plane)) :=
    ((hφ.continuous_fderiv (by norm_num)).comp continuous_snd).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (testDensity φ a u)
      (timeMeasure.prod (volume : Measure Plane)) :=
    ha'.mul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hgrad.prodMk hu'))
  have hD := integrable_testLabelDensity hφ hflow ha₀ hc hu hU hspeed
  have hcomp := hmeas.comp_quasiMeasurePreserving
    (extendedFlow_measurePreserving hflow).quasiMeasurePreserving
  have heq : (testDensity φ a u ∘ (fun p : ℝ × Plane => (p.1, extendedFlow X p.1 p.2)))
      =ᵐ[timeMeasure.prod (volume : Measure Plane)] testLabelDensity φ u X a₀ := by
    apply ae_eq_of_ae_ae hcomp hD.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [htransport t ht] with x hx
    change a t (extendedFlow X t x) * fderiv ℝ φ (extendedFlow X t x)
      (u t (extendedFlow X t x)) = a₀ x * fderiv ℝ φ (extendedFlow X t x)
        (u t (extendedFlow X t x))
    rw [extendedFlow_eq X ht, hx]
  exact ((extendedFlow_measurePreserving hflow).integrable_comp hmeas).mp (hD.congr heq.symm)

theorem testRate_eq_integratedTestLabelRate_ae {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    testRate φ a u =ᵐ[timeMeasure] integratedTestLabelRate φ u X a₀ := by
  have hD := integrable_testDensity hφ hflow htransport ha₀ hc ha hu hU hspeed
  filter_upwards [hD.prod_right_ae, ae_restrict_mem measurableSet_Icc] with t ht htphys
  have hchange := integral_comp_measurePreserving (hflow.inverse_at t htphys).measurePreserving
    ht.aestronglyMeasurable
  change (∫ x : Plane, a t (X t x) * fderiv ℝ φ (X t x) (u t (X t x))) = testRate φ a u t at hchange
  rw [← hchange]
  apply integral_congr_ae
  filter_upwards [htransport t htphys] with x hx
  change a t (X t x) * fderiv ℝ φ (X t x) (u t (X t x)) =
    a₀ x * fderiv ℝ φ (extendedFlow X t x) (u t (extendedFlow X t x))
  rw [hx, extendedFlow_eq X htphys]

/-- Actual C1-test material differentiation: temporal L1, AC, the genuine
Eulerian a.e. derivative, spatial integrability and every-time FTC. -/
theorem testMoment_transport {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (testRate φ a u) timeMeasure ∧
    AbsolutelyContinuousOnInterval (testMoment φ a) 0 1 ∧
    (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
      HasDerivAt (testMoment φ a) (testRate φ a u t) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun x : Plane => a t x * φ x) volume ∧
      testMoment φ a t = (∫ x : Plane, a₀ x * φ x) + ∫ s in 0..t, testRate φ a u s := by
  have hD := integrable_testDensity hφ hflow htransport ha₀ hc ha hu hU hspeed
  have hr : Integrable (testRate φ a u) timeMeasure := hD.integral_prod_left
  have hreq := testRate_eq_integratedTestLabelRate_ae hφ hflow htransport ha₀ hc ha hu hU hspeed
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    weighted_transport hflow htransport ha₀ ht φ hφ.continuous.aestronglyMeasurable
      (integrable_test_label_moment hφ hflow ha₀ hc hU hspeed ht)
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      testMoment φ a t = (∫ x : Plane, a₀ x * φ x) + ∫ s in 0..t, testRate φ a u s := by
    rw [show testMoment φ a t = testLabelMoment φ X a₀ t from (hm t ht).2,
      testLabelMoment_integral_equation hφ hflow ha₀ hc hu hU hspeed ht]
    congr 1
    simp only [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      ← integral_Icc_eq_integral_Ioo]
    apply integral_congr_ae
    exact (hreq.filter_mono
      (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))).symm
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hr heq
  exact ⟨hr, hac, hd, fun t ht => ⟨(hm t ht).1, heq t ht⟩⟩

/-- Even radial powers are genuine smooth polynomials, including at the center. -/
def radialTest (b : Plane) (k : ℕ) (x : Plane) : ℝ := (‖x - b‖ ^ 2) ^ k

theorem contDiff_radialTest (b : Plane) (k : ℕ) : ContDiff ℝ 1 (radialTest b k) := by
  have hid : ContDiff ℝ 1 (fun x : Plane => x - b) := contDiff_id.sub contDiff_const
  exact (hid.norm_sq (𝕜 := ℝ)).pow k

theorem fderiv_radialTest_apply (b x v : Plane) (k : ℕ) :
    fderiv ℝ (radialTest b k) x v =
      (k : ℝ) * (‖x - b‖ ^ 2) ^ (k - 1) * (2 * inner ℝ (x - b) v) := by
  have hd := (((hasFDerivAt_id x).sub_const b).norm_sq).pow k
  rw [show fderiv ℝ (radialTest b k) x = _ from hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, id_eq, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]

def radialMoment (b : Plane) (k : ℕ) (a : ℝ → Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Plane, a t x * ‖x - b‖ ^ (2 * k)

def radialRate (b : Plane) (k : ℕ) (a : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  ∫ x : Plane, a t x * ((2 * k : ℕ) : ℝ) * ‖x - b‖ ^ (2 * (k - 1)) * inner ℝ (x - b) (u t x)

theorem radialMoment_eq_testMoment (b : Plane) (k : ℕ) (a : ℝ → Plane → ℝ) :
    radialMoment b k a = testMoment (radialTest b k) a := by
  funext t
  simp only [radialMoment, testMoment, radialTest, pow_mul]

theorem radialRate_eq_testRate (b : Plane) (k : ℕ) (a : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) :
    radialRate b k a u = testRate (radialTest b k) a u := by
  funext t
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [testDensity, fderiv_radialTest_apply, Nat.cast_mul, Nat.cast_ofNat, pow_mul]
    ring

/-- Fixed-center quadratic and higher even material moment laws follow from
the actual C1-test theorem. This asserts no concentration estimate. -/
theorem radialMoment_transport {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (b : Plane) (k : ℕ) :
    Integrable (radialRate b k a u) timeMeasure ∧
    AbsolutelyContinuousOnInterval (radialMoment b k a) 0 1 ∧
    (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
      HasDerivAt (radialMoment b k a) (radialRate b k a u t) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun x : Plane => a t x * ‖x - b‖ ^ (2 * k)) volume ∧
      radialMoment b k a t = (∫ x : Plane, a₀ x * ‖x - b‖ ^ (2 * k)) +
        ∫ s in 0..t, radialRate b k a u s := by
  simpa only [← radialRate_eq_testRate, ← radialMoment_eq_testMoment, radialTest, ← pow_mul] using
    testMoment_transport (contDiff_radialTest b k) hflow htransport ha₀ hc ha hu hU hspeed

/-- The actual source exponent ν=24: the derivative factor is exactly24
and the radial weight is exactly |x-b|²². -/
theorem radialTwentyFour_transport {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (b : Plane) :
    let M := fun t => ∫ x : Plane, a t x * ‖x - b‖ ^ 24
    let D := fun t => ∫ x : Plane, a t x * 24 * ‖x - b‖ ^ 22 * inner ℝ (x - b) (u t x)
    Integrable D timeMeasure ∧ AbsolutelyContinuousOnInterval M 0 1 ∧
    (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), HasDerivAt M (D t) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun x : Plane => a t x * ‖x - b‖ ^ 24) volume ∧
      M t = (∫ x : Plane, a₀ x * ‖x - b‖ ^ 24) + ∫ s in 0..t, D s := by
  have h := radialMoment_transport hflow htransport ha₀ hc ha hu hU hspeed b 12
  unfold radialMoment radialRate at h
  norm_num only [Nat.reduceMul, Nat.reduceSub, Nat.cast_ofNat] at h
  exact h

/-- Actual self-transport conserves the quadratic moment about every fixed
center. This combines genuine material differentiation with the proved
singular-kernel cancellation and the proved coarse essential support. -/
theorem self_transport_quadraticMoment_conserved {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hTop₀ : MemLp a₀ ⊤ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hcanonical : ∀ t ∈ Icc (0 : ℝ) 1, u t =ᵐ[volume] canonicalVelocity (a t)) (b : Plane) :
    AbsolutelyContinuousOnInterval (radialMoment b 1 a) 0 1 ∧
    (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), HasDerivAt (radialMoment b 1 a) 0 t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, radialMoment b 1 a t = ∫ x : Plane, a₀ x * ‖x - b‖ ^ 2 := by
  obtain ⟨_, hac, hd, hm⟩ := radialMoment_transport hflow htransport ha₀ hc ha hu hU hspeed b 1
  have hrate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : radialRate b 1 a u t = 0 := by
    have hcancellation := transported_self_quadratic_cancellation hflow htransport ha₀ hTop₀ hc hU hspeed b t ht
    calc
      _ = 2 * ∫ x : Plane, a t x * inner ℝ (x - b) (canonicalVelocity (a t) x) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hcanonical t ht] with x hx
        simp only [Nat.reduceMul, Nat.reduceSub, pow_zero, mul_one, Nat.cast_ofNat, hx]
        ring
      _ = 0 := by rw [hcancellation.2, mul_zero]
  refine ⟨hac, ?_, ?_⟩
  · filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t ht htphys
    simpa only [hrate t (Ioo_subset_Icc_self htphys)] using ht
  · intro t ht
    rw [(hm t ht).2]
    have hz : (∫ s in 0..t, radialRate b 1 a u s) = 0 := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hrate s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    simp only [hz, add_zero, Nat.reduceMul]

end EulerLean.Patch.RadialMomentRate

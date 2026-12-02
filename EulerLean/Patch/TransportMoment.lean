import EulerLean.Euler.FlowWeakTransport
import EulerLean.Patch.KernelMoment

/-!
# Material linear moments from the actual regular Lagrangian flow

Source: Section 7.1, PDF pp.75,77,80. The flow and exact transport are actual
dependencies; no moment equation is supplied as a hypothesis. Bounded physical
speed gives only a coarse finite support ball. Temporal integrability and FTC
are proved for the actual common conull family of trajectories before Fubini.
This file does not assert the concentration, 24th-moment or small-support bounds.
-/

noncomputable section

namespace EulerLean.Patch.TransportMoment

open Set Filter MeasureTheory EulerLean.Euler
open scoped Topology

abbrev timeMeasure : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)

/-- A measurable extension used only to handle real time-label product
integrals. It equals the given flow throughout physical time. -/
def extendedFlow (X : ℝ → Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  X (projIcc 0 1 zero_le_one t) x

theorem extendedFlow_eq (X : ℝ → Plane → Plane) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) : extendedFlow X t x = X t x := by
  simp only [extendedFlow, projIcc_of_mem zero_le_one ht]

theorem measurable_extendedFlow {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y) :
    Measurable (fun p : ℝ × Plane => extendedFlow X p.1 p.2) := by
  exact hflow.measurable.comp
    (((continuous_projIcc (h := zero_le_one)).comp continuous_fst).prodMk continuous_snd).measurable

theorem extendedFlow_measurePreserving {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y) :
    MeasurePreserving (fun p : ℝ × Plane => (p.1, extendedFlow X p.1 p.2))
      (timeMeasure.prod (volume : Measure Plane)) (timeMeasure.prod (volume : Measure Plane)) := by
  exact (MeasurePreserving.id timeMeasure).skew_product (measurable_extendedFlow hflow)
    (Eventually.of_forall fun t =>
      (hflow.inverse_at _ (projIcc 0 1 zero_le_one t).2).measurePreserving.map_eq)

theorem spacetimeVolume_eq_timeMeasure_prod :
    WeakEquation.spacetimeVolume = timeMeasure.prod (volume : Measure Plane) := by
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod,
    Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- The actual initial-density-weighted linear moment rate along labels. -/
def labelRate (u X : ℝ → Plane → Plane) (a₀ : Plane → ℝ)
    (L : Plane →L[ℝ] ℝ) (p : ℝ × Plane) : ℝ :=
  a₀ p.2 * L (u p.1 (extendedFlow X p.1 p.2))

theorem integrable_labelRate {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (ha₀ : Integrable a₀ volume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (L : Plane →L[ℝ] ℝ) :
    Integrable (labelRate u X a₀ L) (timeMeasure.prod (volume : Measure Plane)) := by
  have hu' := hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at hu'
  have hvelocity := hu'.comp_quasiMeasurePreserving
    (extendedFlow_measurePreserving hflow).quasiMeasurePreserving
  have hmeas : AEStronglyMeasurable (labelRate u X a₀ L)
      (timeMeasure.prod (volume : Measure Plane)) :=
    ha₀.aestronglyMeasurable.comp_snd.mul (L.continuous.comp_aestronglyMeasurable hvelocity)
  have ha₀prod : Integrable (fun p : ℝ × Plane => ‖a₀ p.2‖)
      (timeMeasure.prod (volume : Measure Plane)) := by
    simpa only [one_mul] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) timeMeasure).mul_prod ha₀.norm
  apply (ha₀prod.const_mul (‖L‖ * U)).mono' hmeas
  filter_upwards [(Measure.quasiMeasurePreserving_fst
    (μ := timeMeasure) (ν := (volume : Measure Plane))).ae (ae_restrict_mem measurableSet_Icc)]
      with p hp
  have hbound : ‖L (u p.1 (extendedFlow X p.1 p.2))‖ ≤ ‖L‖ * U :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hspeed p.1 hp _) (norm_nonneg L))
  change ‖a₀ p.2 * L (u p.1 (extendedFlow X p.1 p.2))‖ ≤ (‖L‖ * U) * ‖a₀ p.2‖
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- Scalar FTC on the actual trajectories supplies the temporal linear
moment identity; no derivative formula for a transported moment is assumed. -/
theorem linear_FTC_along_trajectories {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (a₀ : Plane → ℝ) (L : Plane →L[ℝ] ℝ) :
    ∀ᵐ x ∂(volume : Measure Plane), ∀ t ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun s => a₀ x * L (u s (X s x))) volume 0 t ∧
      (∫ s in 0..t, a₀ x * L (u s (X s x))) = a₀ x * (L (X t x) - L x) := by
  filter_upwards [hflow.trajectories] with x hx
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le ht.1, uIcc_of_le zero_le_one] using Icc_subset_Icc le_rfl ht.2
  have hg : AbsolutelyContinuousOnInterval (fun s => a₀ x * L (X s x)) 0 t :=
    (Flow.absolutelyContinuousOnInterval_continuousLinearMap (hx.1.mono hsub) L).const_mul (a₀ x)
  have hderiv : deriv (fun s => a₀ x * L (X s x)) =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 t)]
      (fun s => a₀ x * L (u s (X s x))) := by
    filter_upwards [hx.2.2.filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl))] with s hs
    exact ((L.hasFDerivAt.comp_hasDerivAt s hs).const_mul (a₀ x)).deriv
  have hint : Integrable (deriv (fun s => a₀ x * L (X s x)))
      ((volume : Measure ℝ).restrict (Ioo 0 t)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hg.intervalIntegrable_deriv
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr (hint.congr hderiv), ?_⟩
  calc
    _ = ∫ s in Ioo 0 t, deriv (fun s => a₀ x * L (X s x)) s := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hderiv.symm
    _ = ∫ s in 0..t, deriv (fun s => a₀ x * L (X s x)) s := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    _ = _ := by
      rw [hg.integral_deriv_eq_sub, hx.2.1]
      ring

/-- Compact initial support supplies a finite radius, with no smallness or
concentration conclusion. -/
theorem exists_initial_radius {a₀ : Plane → ℝ} (hc : HasCompactSupport a₀) :
    ∃ R > 0, ∀ x : Plane, a₀ x ≠ 0 → ‖x‖ < R := by
  obtain ⟨R, hR, hsup⟩ := hc.isCompact.isBounded.subset_ball_lt (0 : ℝ) (0 : Plane)
  refine ⟨R, hR, fun x hx => ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right] using hsup (subset_tsupport a₀ hx)

theorem coarse_support {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (hc : HasCompactSupport a₀) {U : ℝ} (hU : 0 ≤ U)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∃ R > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball 0 R → a t x = 0 := by
  obtain ⟨R, hR, hsup⟩ := exists_initial_radius hc
  refine ⟨R + U, by linarith, ?_⟩
  apply hflow.common_support_of_pointwise_bound htransport hU hspeed
  exact Eventually.of_forall fun x hx => by
    by_contra hn
    exact hx (by simpa only [Metric.mem_ball, dist_zero_right] using hsup x hn)

/-- Exact transport gives the actual weighted change of variables, and
transfers a proved label-integrability bound to Eulerian coordinates. -/
theorem weighted_transport {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (φ : Plane → ℝ) (hφ : AEStronglyMeasurable φ volume)
    (hlabel : Integrable (fun x : Plane => a₀ x * φ (X t x)) volume) :
    Integrable (fun x : Plane => a t x * φ x) volume ∧
      (∫ x : Plane, a t x * φ x) = ∫ x : Plane, a₀ x * φ (X t x) := by
  have hinv := hflow.inverse_at t ht
  have hback := (hinv.transport_iff (a t) a₀).mp (htransport t ht)
  have hbackEq : a t =ᵐ[volume] (fun x => a₀ (Y t x)) := hback
  have hat : AEStronglyMeasurable (a t) volume :=
    (ha₀.aestronglyMeasurable.comp_quasiMeasurePreserving
      hinv.inverse_measurePreserving.quasiMeasurePreserving).congr hbackEq.symm
  have hmeas := hat.mul hφ
  have heq : (fun x : Plane => a t (X t x) * φ (X t x)) =ᵐ[volume]
      (fun x => a₀ x * φ (X t x)) :=
    (htransport t ht).mono fun x hx => by
      change a t (X t x) * φ (X t x) = a₀ x * φ (X t x)
      rw [hx]
  refine ⟨(hinv.measurePreserving.integrable_comp hmeas).mp (hlabel.congr heq.symm), ?_⟩
  exact (integral_comp_measurePreserving hinv.measurePreserving hmeas).symm.trans
    (integral_congr_ae heq)

theorem integrable_linear_label_moment {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (L : Plane →L[ℝ] ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x : Plane => a₀ x * L (X t x)) volume := by
  obtain ⟨R, _, hsup⟩ := exists_initial_radius hc
  have hmeas : AEStronglyMeasurable (fun x : Plane => a₀ x * L (X t x)) volume :=
    ha₀.aestronglyMeasurable.mul
      (L.continuous.measurable.comp (hflow.inverse_at t ht).measurePreserving.measurable).aestronglyMeasurable
  apply (ha₀.norm.const_mul (‖L‖ * (R + U))).mono' hmeas
  filter_upwards [hflow.displacement_of_pointwise_bound hU hspeed] with x hx
  by_cases ha : a₀ x = 0
  · simp only [ha, zero_mul, norm_zero, mul_zero, le_refl]
  · have hXbound : ‖X t x‖ ≤ R + U := by
      have htri := norm_add_le (X t x - x) x
      rw [sub_add_cancel] at htri
      have hUt : U * t ≤ U := by nlinarith [ht.2]
      linarith [hx t ht, hsup x ha]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hXbound (norm_nonneg L)))
      (norm_nonneg _)).trans_eq (mul_comm _ _)

def labelMoment (X : ℝ → Plane → Plane) (a₀ : Plane → ℝ) (L : Plane →L[ℝ] ℝ) (t : ℝ) : ℝ :=
  ∫ x : Plane, a₀ x * L (X t x)

def integratedLabelRate (u X : ℝ → Plane → Plane) (a₀ : Plane → ℝ)
    (L : Plane →L[ℝ] ℝ) (t : ℝ) : ℝ := ∫ x : Plane, labelRate u X a₀ L (t, x)

/-- Actual temporal absolute integrability is a consequence of the product
bound, independently of any desired material moment formula. -/
theorem integrable_integratedLabelRate {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (ha₀ : Integrable a₀ volume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (L : Plane →L[ℝ] ℝ) : Integrable (integratedLabelRate u X a₀ L) timeMeasure :=
  (integrable_labelRate hflow ha₀ hu hspeed L).integral_prod_left

/-- Fubini and the proved pathwise FTC give the actual first-moment integral
equation at every physical time. -/
theorem labelMoment_integral_equation {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : Plane → ℝ} (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (L : Plane →L[ℝ] ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    labelMoment X a₀ L t = (∫ x : Plane, a₀ x * L x) +
      ∫ s in 0..t, integratedLabelRate u X a₀ L s := by
  have hD := integrable_labelRate hflow ha₀ hu hspeed L
  have hDt : Integrable (labelRate u X a₀ L)
      (((volume : Measure ℝ).restrict (Icc 0 t)).prod (volume : Measure Plane)) :=
    hD.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl) le_rfl)
  have hinit : Integrable (fun x : Plane => a₀ x * L x) volume := by
    have hm := integrable_linear_label_moment hflow ha₀ hc hU hspeed L (t := 0) (by simp)
    apply hm.congr
    filter_upwards [hflow.trajectories] with x hx
    rw [hx.2.1]
  have hm := integrable_linear_label_moment hflow ha₀ hc hU hspeed L ht
  have hFubini : (∫ s in 0..t, integratedLabelRate u X a₀ L s) =
      labelMoment X a₀ L t - ∫ x : Plane, a₀ x * L x := by
    calc
      _ = ∫ s in Icc 0 t, ∫ x : Plane, labelRate u X a₀ L (s, x) := by
        rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
          integral_Icc_eq_integral_Ioo]
        rfl
      _ = ∫ x : Plane, ∫ s in Icc 0 t, labelRate u X a₀ L (s, x) :=
        integral_integral_swap hDt
      _ = ∫ x : Plane, a₀ x * (L (X t x) - L x) := by
        apply integral_congr_ae
        filter_upwards [linear_FTC_along_trajectories hflow a₀ L] with x hx
        calc
          _ = ∫ s in Icc 0 t, a₀ x * L (u s (X s x)) := by
            apply setIntegral_congr_fun measurableSet_Icc
            intro s hs
            change a₀ x * L (u s (extendedFlow X s x)) = a₀ x * L (u s (X s x))
            rw [extendedFlow_eq X ⟨hs.1, hs.2.trans ht.2⟩]
          _ = ∫ s in 0..t, a₀ x * L (u s (X s x)) := by
            rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
              integral_Icc_eq_integral_Ioo]
          _ = _ := (hx t ht).2
      _ = _ := by
        simp only [mul_sub]
        exact integral_sub hm hinit
  dsimp only [labelMoment] at hFubini ⊢
  linarith

theorem absolutelyContinuousOnInterval_congr {F : Type*} [PseudoMetricSpace F]
    {f g : ℝ → F} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (heq : EqOn f g (uIcc a b)) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hf ε hε
  refine ⟨δ, hδ, fun S hS hlen => ?_⟩
  have he : (∑ i ∈ Finset.range S.1, dist (g (S.2 i).1) (g (S.2 i).2)) =
      ∑ i ∈ Finset.range S.1, dist (f (S.2 i).1) (f (S.2 i).2) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [heq (hS.1 i hi).1, heq (hS.1 i hi).2]
  rw [he]
  exact hbound S hS hlen

/-- An actual proved integral equation supplies absolute continuity and
the a.e. temporal derivative, including for a merely integrable rate. -/
theorem regularity_of_integral_equation {m g : ℝ → ℝ} {m₀ : ℝ}
    (hg : Integrable g timeMeasure)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, m t = m₀ + ∫ s in 0..t, g s) :
    AbsolutelyContinuousOnInterval m 0 1 ∧
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), HasDerivAt m (g t) t := by
  have hint : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hg
  have hc : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by simp
  have hprim := hint.absolutelyContinuousOnInterval_intervalIntegral hc
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => m₀) 0 1 :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => m₀)).contDiffOn.absolutelyContinuousOnInterval
  refine ⟨absolutelyContinuousOnInterval_congr (hconst.add hprim) ?_, ?_⟩
  · intro t ht
    exact (heq t (by simpa only [uIcc_of_le zero_le_one] using ht)).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      hint.ae_hasDerivAt_integral.filter_mono (ae_mono Measure.restrict_le_self)] with t ht hd
    have ht' : t ∈ uIcc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le zero_le_one] using Ioo_subset_Icc_self ht
    apply ((hd ht' 0 hc).const_add m₀).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact heq s hs

def linearMoment (a : ℝ → Plane → ℝ) (L : Plane →L[ℝ] ℝ) (t : ℝ) : ℝ :=
  ∫ x : Plane, a t x * L x

def linearRate (a : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (L : Plane →L[ℝ] ℝ) (t : ℝ) : ℝ := ∫ x : Plane, a t x * L (u t x)

theorem integrable_eulerian_linear_density {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (L : Plane →L[ℝ] ℝ) :
    Integrable (fun p : ℝ × Plane => a p.1 p.2 * L (u p.1 p.2))
      (timeMeasure.prod (volume : Measure Plane)) := by
  have haint := integrable_spacetime_of_exactTransport hflow htransport ha ha₀
  have hLu := L.continuous.comp_aestronglyMeasurable hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at haint hLu
  apply haint.smul_bdd (‖L‖ * U) hLu
  filter_upwards [(Measure.quasiMeasurePreserving_fst
    (μ := timeMeasure) (ν := (volume : Measure Plane))).ae (ae_restrict_mem measurableSet_Icc)]
      with p hp
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hspeed p.1 hp _) (norm_nonneg L))

/-- The actual Eulerian rate equals the label rate for almost every time.
Per-time exact transport is used only after justified product Fubini. -/
theorem linearRate_eq_integratedLabelRate_ae {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (L : Plane →L[ℝ] ℝ) :
    linearRate a u L =ᵐ[timeMeasure] integratedLabelRate u X a₀ L := by
  have hD := integrable_eulerian_linear_density hflow htransport ha₀ ha hu hspeed L
  filter_upwards [hD.prod_right_ae, ae_restrict_mem measurableSet_Icc] with t ht htphys
  have hchange := integral_comp_measurePreserving (hflow.inverse_at t htphys).measurePreserving
    ht.aestronglyMeasurable
  change (∫ x : Plane, a t (X t x) * L (u t (X t x))) = linearRate a u L t at hchange
  rw [← hchange]
  apply integral_congr_ae
  filter_upwards [htransport t htphys] with x hx
  change a t (X t x) * L (u t (X t x)) = a₀ x * L (u t (extendedFlow X t x))
  rw [hx, extendedFlow_eq X htphys]

/-- The actual first moment is absolutely continuous, has the actual
Eulerian velocity average as its a.e. derivative, and satisfies FTC at every
physical time. Bounded initial compact support is used only for coarse
integrability, not for a concentration or small-support assumption. -/
theorem linearMoment_transport {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (L : Plane →L[ℝ] ℝ) :
    Integrable (linearRate a u L) timeMeasure ∧
    AbsolutelyContinuousOnInterval (linearMoment a L) 0 1 ∧
    (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
      HasDerivAt (linearMoment a L) (linearRate a u L t) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun x : Plane => a t x * L x) volume ∧
      linearMoment a L t = (∫ x : Plane, a₀ x * L x) + ∫ s in 0..t, linearRate a u L s := by
  have hD := integrable_eulerian_linear_density hflow htransport ha₀ ha hu hspeed L
  have hr : Integrable (linearRate a u L) timeMeasure := hD.integral_prod_left
  have hreq := linearRate_eq_integratedLabelRate_ae hflow htransport ha₀ ha hu hspeed L
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    weighted_transport hflow htransport ha₀ ht (fun x => L x) L.continuous.aestronglyMeasurable
      (integrable_linear_label_moment hflow ha₀ hc hU hspeed L ht)
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      linearMoment a L t = (∫ x : Plane, a₀ x * L x) + ∫ s in 0..t, linearRate a u L s := by
    rw [show linearMoment a L t = labelMoment X a₀ L t from (hm t ht).2,
      labelMoment_integral_equation hflow ha₀ hc hu hU hspeed L ht]
    congr 1
    simp only [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      ← integral_Icc_eq_integral_Ioo]
    apply integral_congr_ae
    exact (hreq.filter_mono
      (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))).symm
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hr heq
  exact ⟨hr, hac, hd, fun t ht => ⟨(hm t ht).1, heq t ht⟩⟩

/-- Projecting the proved vector self-cancellation gives the genuine
scalar linear-moment rate of the canonical convolution. -/
theorem canonical_linear_rate_eq_zero {μ : Plane → ℝ}
    (hμ : MemLp μ 1 volume) (hμtop : MemLp μ ⊤ volume) (L : Plane →L[ℝ] ℝ) :
    (∫ x : Plane, μ x * L (canonicalVelocity μ x)) = 0 := by
  obtain ⟨hint, hzero⟩ := KernelMoment.canonical_self_centroid_cancellation hμ hμtop
  have h := L.integral_comp_comm hint
  rw [hzero, map_zero] at h
  simpa only [map_smul, smul_eq_mul] using h

/-- An actual patch transported by its self-induced canonical field has
constant linear moments. The moment derivative and its cancellation are
proved from the RLF, exact transport and the true kernel integral; no
centroid evolution or conservation law is an input. This concerns the self
field alone, not the full velocity of a multi-component configuration. -/
theorem self_transport_linearMoment_conserved {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hTop₀ : MemLp a₀ ⊤ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hcanonical : ∀ t ∈ Icc (0 : ℝ) 1, u t =ᵐ[volume] canonicalVelocity (a t))
    (L : Plane →L[ℝ] ℝ) :
    AbsolutelyContinuousOnInterval (linearMoment a L) 0 1 ∧
    (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), HasDerivAt (linearMoment a L) 0 t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, linearMoment a L t = ∫ x : Plane, a₀ x * L x := by
  obtain ⟨_, hac, hd, hm⟩ := linearMoment_transport hflow htransport ha₀ hc ha hu hU hspeed L
  have hrate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : linearRate a u L t = 0 := by
    have hμ := (Invariants.memLp_iff_at_every_time hflow htransport 1 t ht).mpr
      (memLp_one_iff_integrable.mpr ha₀)
    have htop := (Invariants.memLp_iff_at_every_time hflow htransport ⊤ t ht).mpr hTop₀
    change (∫ x : Plane, a t x * L (u t x)) = 0
    calc
      _ = ∫ x : Plane, a t x * L (canonicalVelocity (a t) x) := by
        apply integral_congr_ae
        filter_upwards [hcanonical t ht] with x hx
        rw [hx]
      _ = 0 := canonical_linear_rate_eq_zero hμ htop L
  refine ⟨hac, ?_, ?_⟩
  · filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t ht htphys
    simpa only [hrate t (Ioo_subset_Icc_self htphys)] using ht
  · intro t ht
    rw [(hm t ht).2]
    have hz : (∫ s in 0..t, linearRate a u L s) = 0 := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hrate s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    rw [hz, add_zero]

/-- The fixed-time quadratic cancellation also holds for merely essential
support. A compactly supported representative is constructed and proved
a.e. equal to the given density; its actual canonical convolution agrees
at every point. No representative-support hypothesis is added. -/
theorem canonical_quadratic_cancellation_of_ae_support {μ : Plane → ℝ}
    (hμ : MemLp μ 1 volume) (hμtop : MemLp μ ⊤ volume) {R : ℝ}
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball 0 R → μ x = 0)
    (b : Plane) :
    Integrable (fun x : Plane => μ x * inner ℝ (x - b) (canonicalVelocity μ x)) volume ∧
      (∫ x : Plane, μ x * inner ℝ (x - b) (canonicalVelocity μ x)) = 0 := by
  let ν : Plane → ℝ := (Metric.closedBall 0 R).indicator μ
  have heq : ν =ᵐ[volume] μ := by
    filter_upwards [hsupport] with x hx
    by_cases hxR : x ∈ Metric.closedBall 0 R
    · exact indicator_of_mem hxR μ
    · have hzero : μ x = 0 := hx (fun hball => hxR (Metric.ball_subset_closedBall hball))
      simp only [ν, indicator_of_notMem hxR, hzero]
  have hc : HasCompactSupport ν := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    intro x hx
    by_contra hn
    exact hx (indicator_of_notMem hn μ)
  have hν : MemLp ν 1 volume := (memLp_congr_ae heq).mpr hμ
  have hνtop : MemLp ν ⊤ volume := (memLp_congr_ae heq).mpr hμtop
  have hvel (x : Plane) : canonicalVelocity ν x = canonicalVelocity μ x := by
    apply integral_congr_ae
    filter_upwards [heq] with y hy
    rw [hy]
  have hqeq : (fun x : Plane => ν x * inner ℝ (x - b) (canonicalVelocity ν x)) =ᵐ[volume]
      (fun x : Plane => μ x * inner ℝ (x - b) (canonicalVelocity μ x)) := by
    filter_upwards [heq] with x hx
    rw [hx, hvel x]
  obtain ⟨hint, hzero⟩ := KernelMoment.canonical_self_quadratic_cancellation hν hνtop hc b
  exact ⟨hint.congr hqeq, (integral_congr_ae hqeq.symm).trans hzero⟩

/-- Actual transport and bounded speed give a coarse essential support ball,
so the true internal quadratic-moment integrand cancels at every physical
time. This is a spatial cancellation, not a supplied temporal variance law. -/
theorem transported_self_quadratic_cancellation {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hTop₀ : MemLp a₀ ⊤ volume) (hc : HasCompactSupport a₀)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (b : Plane) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun x : Plane => a t x * inner ℝ (x - b) (canonicalVelocity (a t) x)) volume ∧
      (∫ x : Plane, a t x * inner ℝ (x - b) (canonicalVelocity (a t) x)) = 0 := by
  obtain ⟨R, _, hsupport⟩ := coarse_support hflow htransport hc hU hspeed
  intro t ht
  have hμ := (Invariants.memLp_iff_at_every_time hflow htransport 1 t ht).mpr
    (memLp_one_iff_integrable.mpr ha₀)
  have htop := (Invariants.memLp_iff_at_every_time hflow htransport ⊤ t ht).mpr hTop₀
  exact canonical_quadratic_cancellation_of_ae_support hμ htop (hsupport t ht) b

/-- The actual first vector moment, equal to the source centroid for its
unit-mass patch densities. -/
def centroid (a : ℝ → Plane → ℝ) (t : ℝ) : Plane := ∫ x : Plane, a t x • x

def centroidRate (a : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) : Plane :=
  ∫ x : Plane, a t x • u t x

theorem integrable_position_density {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Integrable (fun x : Plane => a t x • x) volume := by
  obtain ⟨R, _, hsupport⟩ := coarse_support hflow htransport hc hU hspeed
  have hint : Integrable (a t) volume := memLp_one_iff_integrable.mp
    ((Invariants.memLp_iff_at_every_time hflow htransport 1 t ht).mpr
      (memLp_one_iff_integrable.mpr ha₀))
  apply (hint.norm.const_mul R).mono' (hint.aestronglyMeasurable.smul aestronglyMeasurable_id)
  filter_upwards [hsupport t ht] with x hx
  change ‖a t x • x‖ ≤ R * ‖a t x‖
  by_cases hzero : a t x = 0
  · simp only [hzero, zero_smul, norm_zero, mul_zero, le_refl]
  · have hnorm : ‖x‖ ≤ R := by
      have hmem : x ∈ Metric.ball 0 R := by_contra fun hn => hzero (hx hn)
      exact (by simpa only [Metric.mem_ball, dist_zero_right] using hmem : ‖x‖ < R).le
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem projection_centroid {a : ℝ → Plane → ℝ} {t : ℝ}
    (hint : Integrable (fun x : Plane => a t x • x) volume) (L : Plane →L[ℝ] ℝ) :
    L (centroid a t) = linearMoment a L t := by
  simpa only [centroid, linearMoment, map_smul, smul_eq_mul] using
    (L.integral_comp_comm hint).symm

theorem projection_centroidRate {a : ℝ → Plane → ℝ} {u : ℝ → Plane → Plane} {t : ℝ}
    (hint : Integrable (fun x : Plane => a t x • u t x) volume) (L : Plane →L[ℝ] ℝ) :
    L (centroidRate a u t) = linearRate a u L t := by
  simpa only [centroidRate, linearRate, map_smul, smul_eq_mul] using
    (L.integral_comp_comm hint).symm

set_option maxHeartbeats 800000 in
/-- The genuine complex centroid has actual absolute continuity and the
actual velocity average as its a.e. derivative. Only two real projections
are intersected to obtain the common conull time set. -/
theorem centroid_transport {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha₀ : Integrable a₀ volume) (hc : HasCompactSupport a₀)
    (ha : AEStronglyMeasurable (fun p : ℝ × Plane => a p.1 p.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun p : ℝ × Plane => u p.1 p.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (centroidRate a u) timeMeasure ∧
    AbsolutelyContinuousOnInterval (centroid a) 0 1 ∧
    (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
      HasDerivAt (centroid a) (centroidRate a u t) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x : Plane => a t x • x) volume := by
  have haint := integrable_spacetime_of_exactTransport hflow htransport ha ha₀
  have hu' := hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at haint hu'
  have hD : Integrable (fun p : ℝ × Plane => a p.1 p.2 • u p.1 p.2)
      (timeMeasure.prod (volume : Measure Plane)) := by
    apply haint.smul_bdd U hu'
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := timeMeasure) (ν := (volume : Measure Plane))).ae (ae_restrict_mem measurableSet_Icc)]
        with p hp
    exact hspeed p.1 hp p.2
  obtain ⟨_, hacR, hdR, _⟩ :=
    linearMoment_transport hflow htransport ha₀ hc ha hu hU hspeed Complex.reCLM
  obtain ⟨_, hacI, hdI, _⟩ :=
    linearMoment_transport hflow htransport ha₀ hc ha hu hU hspeed Complex.imCLM
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    integrable_position_density hflow htransport ha₀ hc hU hspeed ht
  let q : ℝ → Plane := fun t => Complex.equivRealProdCLM.symm
    (linearMoment a Complex.reCLM t, linearMoment a Complex.imCLM t)
  have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : q t = centroid a t := by
    dsimp only [q]
    rw [← projection_centroid (hpos t ht) Complex.reCLM,
      ← projection_centroid (hpos t ht) Complex.imCLM]
    exact Complex.equivRealProdCLM.symm_apply_apply _
  have hacq : AbsolutelyContinuousOnInterval q 0 1 :=
    Flow.absolutelyContinuousOnInterval_continuousLinearMap
      (absolutelyContinuousOnInterval_prodMk hacR hacI) Complex.equivRealProdCLM.symm.toContinuousLinearMap
  refine ⟨hD.integral_prod_left, absolutelyContinuousOnInterval_congr hacq ?_, ?_, hpos⟩
  · intro t ht
    exact hq t (by simpa only [uIcc_of_le zero_le_one] using ht)
  · filter_upwards [hdR, hdI, ae_restrict_mem measurableSet_Ioo,
      hD.prod_right_ae.filter_mono
        (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))] with t htR htI htphys htD
    have hcoords : (linearRate a u Complex.reCLM t, linearRate a u Complex.imCLM t) =
        Complex.equivRealProdCLM (centroidRate a u t) := by
      rw [← projection_centroidRate htD Complex.reCLM, ← projection_centroidRate htD Complex.imCLM]
      rfl
    have hderiv := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (htR.prodMk htI)
    change HasDerivAt q (Complex.equivRealProdCLM.symm
      (linearRate a u Complex.reCLM t, linearRate a u Complex.imCLM t)) t at hderiv
    rw [hcoords, Complex.equivRealProdCLM.symm_apply_apply] at hderiv
    apply hderiv.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds htphys.1 htphys.2] with s hs
    exact (hq s hs).symm

end EulerLean.Patch.TransportMoment

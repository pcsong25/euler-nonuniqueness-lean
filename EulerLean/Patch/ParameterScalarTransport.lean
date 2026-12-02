import EulerLean.Patch.SpaceTimeScalarTransport
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Genuine parameter-dependent scalar transport

The finite-dimensional parameter path is only absolutely continuous.
Its literal derivative is genuinely L1, proved through continuous basis
coordinates and primary real AC calculus. A globally C1 scalar on the
parameter-plane product then has a true material FTC along the SAME
physical trajectories. All joint integrability and common-conull chain
rules are derived. A scalar defined only on a local parameter tube still
requires an actual extension and jet-agreement argument.
-/

noncomputable section
namespace EulerLean.Patch.ParameterScalarTransport

open Set Filter MeasureTheory Measure Euler TransportMoment
open scoped ENNReal Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Genuine finite-dimensional BV differentiability gives the literal
parameter derivative on one conull set of physical times. -/
theorem ae_hasDerivAt_parameter {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1) :
    ∀ᵐ t ∂timeMeasure, HasDerivAt a (deriv a t) t := by
  have hd := ha.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [hd.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_Icc] with t ht htm
  exact (ht (by simpa only [uIcc_of_le zero_le_one] using htm)).hasDerivAt

/-- Each actual coordinate derivative is L1 by real AC calculus.
The continuous finite-dimensional coordinate inverse reconstructs the
original derivative, so this is genuine vector integrability. -/
theorem integrable_deriv_parameter {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1) :
    Integrable (deriv a) timeMeasure := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFunL
  have hi (i : Fin (Module.finrank ℝ E)) : Integrable (fun t => e (deriv a t) i) timeMeasure := by
    let L : E →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) i).comp e.toContinuousLinearMap
    have hac : AbsolutelyContinuousOnInterval (fun t => L (a t)) 0 1 :=
      RadialMomentRate.ac_comp_lipschitzOn ha L.lipschitz.lipschitzOnWith (fun _ _ => mem_univ _)
    have he : deriv (fun t => L (a t)) =ᵐ[timeMeasure] fun t => L (deriv a t) :=
      (ae_hasDerivAt_parameter ha).mono fun t ht => (L.hasFDerivAt.comp_hasDerivAt t ht).deriv
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hac.intervalIntegrable_deriv).congr he
  have hcoord : Integrable (fun t => e (deriv a t)) timeMeasure := integrable_pi_iff.mpr hi
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
    e.symm.toContinuousLinearMap.integrable_comp hcoord

def differentialDensity (P : E × Plane → ℝ) (a : ℝ → E)
    (d : ℝ × Plane → E × Plane) (μ : ℝ → Plane → ℝ) (p : ℝ × Plane) : ℝ :=
  μ p.1 p.2 * fderiv ℝ P (a p.1, p.2) (d p)

def labelDifferentialDensity (P : E × Plane → ℝ) (a : ℝ → E)
    (d : ℝ × Plane → E × Plane) (X : ℝ → Plane → Plane) (μ₀ : Plane → ℝ) (p : ℝ × Plane) : ℝ :=
  μ₀ p.2 * fderiv ℝ P (a p.1, extendedFlow X p.1 p.2)
    (d (p.1, extendedFlow X p.1 p.2))

def materialDirection (a : ℝ → E) (u : ℝ → Plane → Plane) (p : ℝ × Plane) : E × Plane :=
  (deriv a p.1, u p.1 p.2)

def moment (P : E × Plane → ℝ) (a : ℝ → E) (μ : ℝ → Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Plane, μ t x * P (a t, x)

def rate (P : E × Plane → ℝ) (a : ℝ → E) (μ : ℝ → Plane → ℝ)
    (u : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  ∫ x : Plane, differentialDensity P a (materialDirection a u) μ (t, x)

def labelMoment (P : E × Plane → ℝ) (a : ℝ → E) (X : ℝ → Plane → Plane)
    (μ₀ : Plane → ℝ) (t : ℝ) : ℝ := ∫ x : Plane, μ₀ x * P (a t, X t x)

def labelRate (P : E × Plane → ℝ) (a : ℝ → E) (u X : ℝ → Plane → Plane)
    (μ₀ : Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Plane, labelDifferentialDensity P a (materialDirection a u) X μ₀ (t, x)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem exists_parameter_bound {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1) :
    ∃ A ≥ 0, ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ A := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (by simpa only [uIcc_of_le zero_le_one] using ha.continuousOn)
  exact ⟨max 0 A, le_max_left _ _, fun t ht => (hA t ht).trans (le_max_right _ _)⟩

theorem aestronglyMeasurable_parameter {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1) :
    AEStronglyMeasurable a timeMeasure :=
  (show ContinuousOn a (Icc (0 : ℝ) 1) by
    simpa only [uIcc_of_le zero_le_one] using ha.continuousOn).aestronglyMeasurable measurableSet_Icc

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem mem_parameter_tube {a : ℝ → E} {A R t : ℝ} {x : Plane}
    (ha : ‖a t‖ ≤ A) (hx : x ∈ Metric.closedBall (0 : Plane) R) :
    (a t, x) ∈ Metric.closedBall (0 : E × Plane) (max A R) := by
  simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  rw [Prod.norm_def]
  exact max_le_max ha hx

theorem exists_scalar_bounds {P : E × Plane → ℝ} (hP : ContDiff ℝ 1 P) (S : ℝ) :
    ∃ C ≥ 0, (∀ p ∈ Metric.closedBall (0 : E × Plane) S,
      ‖P p‖ ≤ C ∧ ‖fderiv ℝ P p‖ ≤ C) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K P (Metric.closedBall 0 S) := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : E × Plane) S).exists_bound_of_continuousOn
    hP.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : E × Plane) S).exists_bound_of_continuousOn
    (hP.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨K, hK⟩ := hP.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : E × Plane) S) (isCompact_closedBall 0 S)
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, ?_, K, hK⟩
  intro p hp
  exact ⟨(hC₁ p hp).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hC₂ p hp).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- An integrable time-dependent direction bound replaces the fixed
speed bound for the parameter derivative. The majorant is a genuine
product of the time L1 bound and the initial spatial L1 density. -/
theorem integrable_labelDifferentialDensity {P : E × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ₀ : Plane → ℝ} (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {d : ℝ × Plane → E × Plane} (hd : AEStronglyMeasurable d (timeMeasure.prod (volume : Measure Plane)))
    {D : ℝ → ℝ} (hDi : Integrable D timeMeasure)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖d (t, x)‖ ≤ D t) :
    Integrable (labelDifferentialDensity P a d X μ₀) (timeMeasure.prod (volume : Measure Plane)) := by
  obtain ⟨R, _, hball⟩ := RadialMomentRate.exists_coarse_label_ball hflow hc hU hspeed
  obtain ⟨A, _, hA⟩ := exists_parameter_bound ha
  obtain ⟨C, hC, hb, _⟩ := exists_scalar_bounds hP (max A R)
  have hdir := hd.comp_quasiMeasurePreserving (extendedFlow_measurePreserving hflow).quasiMeasurePreserving
  have hpoint : AEStronglyMeasurable (fun p : ℝ × Plane => (a p.1, extendedFlow X p.1 p.2))
      (timeMeasure.prod (volume : Measure Plane)) := (aestronglyMeasurable_parameter ha).comp_fst.prodMk
    (measurable_extendedFlow hflow).aestronglyMeasurable
  have hgrad := (hP.continuous_fderiv (by norm_num)).comp_aestronglyMeasurable hpoint
  have hm : AEStronglyMeasurable (labelDifferentialDensity P a d X μ₀)
      (timeMeasure.prod (volume : Measure Plane)) :=
    hμ₀.aestronglyMeasurable.comp_snd.mul
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hgrad.prodMk hdir))
  have hi : Integrable (fun p : ℝ × Plane => C * (D p.1 * ‖μ₀ p.2‖))
      (timeMeasure.prod (volume : Measure Plane)) := (hDi.mul_prod hμ₀.norm).const_mul C
  apply hi.mono' hm
  filter_upwards [quasiMeasurePreserving_snd.ae hball,
    quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with p hp ht
  change ‖μ₀ p.2 * _‖ ≤ C * (D p.1 * ‖μ₀ p.2‖)
  by_cases hz : μ₀ p.2 = 0
  · simp only [hz, zero_mul, norm_zero, mul_zero, le_refl]
  have hx : (a p.1, extendedFlow X p.1 p.2) ∈ Metric.closedBall (0 : E × Plane) (max A R) := by
    rw [extendedFlow_eq X ht]
    exact mem_parameter_tube (hA p.1 ht) (hp p.1 ht hz)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left
    (((fderiv ℝ P _).le_opNorm _).trans
      (mul_le_mul (hb _ hx).2 (hD p.1 ht _) (norm_nonneg _) hC)) (norm_nonneg _)).trans_eq (by ring)

/-- Joint measurability and actual weighted MP pullback transfer the
genuine label-product integrability to the original Eulerian density. -/
theorem integrable_differentialDensity {P : E × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransport μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {d : ℝ × Plane → E × Plane} (hd : AEStronglyMeasurable d (timeMeasure.prod (volume : Measure Plane)))
    {D : ℝ → ℝ} (hDi : Integrable D timeMeasure)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖d (t, x)‖ ≤ D t) :
    Integrable (differentialDensity P a d μ) (timeMeasure.prod (volume : Measure Plane)) := by
  have hμ' := hμ
  rw [spacetimeVolume_eq_timeMeasure_prod] at hμ'
  have hpoint : AEStronglyMeasurable (fun p : ℝ × Plane => (a p.1, p.2))
      (timeMeasure.prod (volume : Measure Plane)) := (aestronglyMeasurable_parameter ha).comp_fst.prodMk
    (measurable_snd.aestronglyMeasurable : AEStronglyMeasurable (Prod.snd : ℝ × Plane → Plane) _)
  have hm : AEStronglyMeasurable (differentialDensity P a d μ) (timeMeasure.prod (volume : Measure Plane)) :=
    hμ'.mul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (((hP.continuous_fderiv (by norm_num)).comp_aestronglyMeasurable hpoint).prodMk hd))
  have hl := integrable_labelDifferentialDensity hP ha hflow hμ₀ hc hU hspeed hd hDi hD
  have hp := hm.comp_quasiMeasurePreserving (extendedFlow_measurePreserving hflow).quasiMeasurePreserving
  have heq : (differentialDensity P a d μ ∘ (fun p : ℝ × Plane => (p.1, extendedFlow X p.1 p.2)))
      =ᵐ[timeMeasure.prod (volume : Measure Plane)] labelDifferentialDensity P a d X μ₀ := by
    apply RadialMomentRate.ae_eq_of_ae_ae hp hl.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [htransport t ht] with x hx
    simp only [Function.comp_def, differentialDensity, labelDifferentialDensity, extendedFlow_eq X ht, hx]
  exact ((extendedFlow_measurePreserving hflow).integrable_comp hm).mp (hl.congr heq.symm)

omit [FiniteDimensional ℝ E] in
theorem materialDirection_bound {a : ℝ → E} {u : ℝ → Plane → Plane} {U : ℝ} (hU : 0 ≤ U)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    ‖materialDirection a u (t, x)‖ ≤ ‖deriv a t‖ + U := by
  simp only [materialDirection, Prod.norm_def]
  exact max_le (by linarith) ((hspeed t ht x).trans (by linarith [norm_nonneg (deriv a t)]))

theorem integrable_label_material {P : E × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ₀ : Plane → ℝ} (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (labelDifferentialDensity P a (materialDirection a u) X μ₀)
      (timeMeasure.prod (volume : Measure Plane)) := by
  have hi := integrable_deriv_parameter ha
  have hu' := hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at hu'
  exact integrable_labelDifferentialDensity hP ha hflow hμ₀ hc hU hspeed
    (hi.aestronglyMeasurable.comp_fst.prodMk hu')
    (hi.norm.add (integrable_const U)) (fun _ ht x => materialDirection_bound hU hspeed ht x)

/-- Both parameter and physical-transport pieces are absolutely jointly
integrable BEFORE the actual material rate is split. -/
theorem integrable_components {P : E × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransport μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (fun p : ℝ × Plane => μ p.1 p.2 * fderiv ℝ P (a p.1, p.2) (deriv a p.1, 0))
        (timeMeasure.prod (volume : Measure Plane)) ∧
      Integrable (fun p : ℝ × Plane => μ p.1 p.2 * fderiv ℝ P (a p.1, p.2) (0, u p.1 p.2))
        (timeMeasure.prod (volume : Measure Plane)) ∧
      Integrable (differentialDensity P a (materialDirection a u) μ)
        (timeMeasure.prod (volume : Measure Plane)) := by
  have hi := integrable_deriv_parameter ha
  have hu' := hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at hu'
  have ht := integrable_differentialDensity hP ha hflow htransport hμ₀ hc hμ hU hspeed
    (d := fun p => (deriv a p.1, (0 : Plane)))
    (hi.aestronglyMeasurable.comp_fst.prodMk aestronglyMeasurable_const) hi.norm
    (fun _ _ _ => by simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), le_refl])
  have hx := integrable_differentialDensity hP ha hflow htransport hμ₀ hc hμ hU hspeed
    (d := fun p => ((0 : E), u p.1 p.2)) (aestronglyMeasurable_const.prodMk hu') (integrable_const U)
    (fun _ ht x => by simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] using hspeed _ ht x)
  refine ⟨ht, hx, (ht.add hx).congr (Eventually.of_forall fun p => ?_)⟩
  simp only [Pi.add_apply, differentialDensity, materialDirection]
  rw [← mul_add, ← map_add]
  simp only [add_zero, zero_add, Prod.mk_add_mk]

/-- One common conull family of actual physical trajectories satisfies
the genuine parameter/spatial chain rule and every-time weighted FTC. -/
theorem FTC_along_trajectories {P : E × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ₀ : Plane → ℝ} (hc : HasCompactSupport μ₀) {U : ℝ} (hU : 0 ≤ U)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∀ᵐ x ∂(volume : Measure Plane), ∀ t ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun s => μ₀ x * fderiv ℝ P (a s, X s x) (deriv a s, u s (X s x))) volume 0 t ∧
      (∫ s in 0..t, μ₀ x * fderiv ℝ P (a s, X s x) (deriv a s, u s (X s x))) =
        μ₀ x * (P (a t, X t x) - P (a 0, x)) := by
  obtain ⟨R, _, hball⟩ := RadialMomentRate.exists_coarse_label_ball hflow hc hU hspeed
  obtain ⟨A, _, hA⟩ := exists_parameter_bound ha
  obtain ⟨_, _, _, K, hLip⟩ := exists_scalar_bounds hP (max A R)
  filter_upwards [hflow.trajectories, hball] with x hx hb
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le ht.1, uIcc_of_le zero_le_one] using Icc_subset_Icc le_rfl ht.2
  have hac : AbsolutelyContinuousOnInterval (fun s => μ₀ x * P (a s, X s x)) 0 t := by
    by_cases hz : μ₀ x = 0
    · simp only [hz, zero_mul]
      exact (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
    apply ((RadialMomentRate.ac_comp_lipschitzOn
      (absolutelyContinuousOnInterval_prodMk ha hx.1) hLip ?_).const_mul (μ₀ x)).mono hsub
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hs
    exact mem_parameter_tube (hA s hs') (hb s hs' hz)
  have hd : deriv (fun s => μ₀ x * P (a s, X s x)) =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 t)]
      (fun s => μ₀ x * fderiv ℝ P (a s, X s x) (deriv a s, u s (X s x))) := by
    filter_upwards [hx.2.2.filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl)),
      (ae_hasDerivAt_parameter ha).filter_mono (ae_mono (Measure.restrict_mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl))] with s hs hsa
    exact (((hP.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s
      (hsa.prodMk hs)).const_mul (μ₀ x)).deriv
  have hi : Integrable (deriv (fun s => μ₀ x * P (a s, X s x)))
      ((volume : Measure ℝ).restrict (Ioo 0 t)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hac.intervalIntegrable_deriv
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr (hi.congr hd), ?_⟩
  calc
    _ = ∫ s in Ioo 0 t, deriv (fun s => μ₀ x * P (a s, X s x)) s := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hd.symm
    _ = ∫ s in 0..t, deriv (fun s => μ₀ x * P (a s, X s x)) s := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    _ = _ := by rw [hac.integral_deriv_eq_sub, hx.2.1]; ring

theorem integrable_label_moment {P : E × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ₀ : Plane → ℝ} (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x : Plane => μ₀ x * P (a t, X t x)) volume := by
  obtain ⟨R, _, hball⟩ := RadialMomentRate.exists_coarse_label_ball hflow hc hU hspeed
  obtain ⟨A, _, hA⟩ := exists_parameter_bound ha
  obtain ⟨C, _, hb, _⟩ := exists_scalar_bounds hP (max A R)
  have hp : AEStronglyMeasurable (fun x : Plane => (a t, X t x)) volume :=
    aestronglyMeasurable_const.prodMk (hflow.inverse_at t ht).measurePreserving.measurable.aestronglyMeasurable
  apply (hμ₀.norm.const_mul C).mono'
    (hμ₀.aestronglyMeasurable.mul (hP.continuous.comp_aestronglyMeasurable hp))
  filter_upwards [hball] with x hx
  change ‖μ₀ x * P (a t, X t x)‖ ≤ C * ‖μ₀ x‖
  by_cases hz : μ₀ x = 0
  · simp only [hz, zero_mul, norm_zero, mul_zero, le_refl]
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hb _ (mem_parameter_tube (hA t ht) (hx t ht hz))).1
    (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- Absolute time-label product integrability justifies the actual
Fubini step in the every-time label moment equation. -/
theorem labelMoment_integral_equation {P : E × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ₀ : Plane → ℝ} (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    labelMoment P a X μ₀ t = (∫ x : Plane, μ₀ x * P (a 0, x)) + ∫ s in 0..t, labelRate P a u X μ₀ s := by
  have hD := integrable_label_material hP ha hflow hμ₀ hc hu hU hspeed
  have hDt := hD.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl) le_rfl)
  have hm := integrable_label_moment hP ha hflow hμ₀ hc hU hspeed ht
  have hi : Integrable (fun x : Plane => μ₀ x * P (a 0, x)) volume := by
    apply (integrable_label_moment hP ha hflow hμ₀ hc hU hspeed (t := 0) (by simp)).congr
    filter_upwards [hflow.trajectories] with x hx
    rw [hx.2.1]
  have heq : (∫ s in 0..t, labelRate P a u X μ₀ s) =
      labelMoment P a X μ₀ t - ∫ x : Plane, μ₀ x * P (a 0, x) := by
    calc
      _ = ∫ s in Icc 0 t, ∫ x : Plane, labelDifferentialDensity P a (materialDirection a u) X μ₀ (s, x) := by
        rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
        rfl
      _ = ∫ x : Plane, (∫ s in Icc 0 t, labelDifferentialDensity P a (materialDirection a u) X μ₀ (s, x)) :=
        integral_integral_swap hDt
      _ = ∫ x : Plane, μ₀ x * (P (a t, X t x) - P (a 0, x)) := by
        apply integral_congr_ae
        filter_upwards [FTC_along_trajectories hP ha hflow hc hU hspeed] with x hx
        calc
          _ = ∫ s in Icc 0 t, μ₀ x * fderiv ℝ P (a s, X s x) (deriv a s, u s (X s x)) := by
            apply setIntegral_congr_fun measurableSet_Icc
            intro s hs
            simp only [labelDifferentialDensity, materialDirection,
              extendedFlow_eq X (show s ∈ Icc (0 : ℝ) 1 from ⟨hs.1, hs.2.trans ht.2⟩)]
          _ = ∫ s in 0..t, μ₀ x * fderiv ℝ P (a s, X s x) (deriv a s, u s (X s x)) := by
            rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
          _ = _ := (hx t ht).2
      _ = _ := by simp only [mul_sub]; exact integral_sub hm hi
  linarith

theorem rate_eq_labelRate_ae {P : E × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransport μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    rate P a μ u =ᵐ[timeMeasure] labelRate P a u X μ₀ := by
  have hi := (integrable_components hP ha hflow htransport hμ₀ hc hμ hu hU hspeed).2.2
  filter_upwards [hi.prod_right_ae, ae_restrict_mem measurableSet_Icc] with t hit ht
  have hc := integral_comp_measurePreserving (hflow.inverse_at t ht).measurePreserving hit.aestronglyMeasurable
  change (∫ x : Plane, differentialDensity P a (materialDirection a u) μ (t, X t x)) = rate P a μ u t at hc
  rw [← hc]
  apply integral_congr_ae
  filter_upwards [htransport t ht] with x hx
  simp only [differentialDensity, labelDifferentialDensity, materialDirection, extendedFlow_eq X ht, hx]

/-- The AC and chain-rule conclusions hold on ONE common conull label
set before all physical times and their time-a.e. derivative assertions. -/
theorem AC_along_trajectories {P : E × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ₀ : Plane → ℝ} (hc : HasCompactSupport μ₀) {U : ℝ} (hU : 0 ≤ U)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∀ᵐ x ∂(volume : Measure Plane),
      AbsolutelyContinuousOnInterval (fun t => μ₀ x * P (a t, X t x)) 0 1 ∧
        ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
          HasDerivAt (fun s => μ₀ x * P (a s, X s x))
            (μ₀ x * fderiv ℝ P (a t, X t x) (deriv a t, u t (X t x))) t := by
  filter_upwards [FTC_along_trajectories hP ha hflow hc hU hspeed] with x hx
  have hi : Integrable (fun t => μ₀ x * fderiv ℝ P (a t, X t x) (deriv a t, u t (X t x))) timeMeasure :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (hx 1 (by simp)).1
  apply regularity_of_integral_equation (m₀ := μ₀ x * P (a 0, x)) hi
  intro t ht
  have hh := (hx t ht).2
  linarith

/-- The actual finite-dimensional AC parameter, the same physical RLF,
and actual exact transport imply the Eulerian material law. No parameter
C1 hypothesis, prescribed scalar transport law, or derivative L1 oracle
is required. Both parameter and spatial tested densities are genuinely
jointly integrable, and the SAME moment satisfies every-time FTC. -/
theorem moment_transport {P : E × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    {a : ℝ → E} (ha : AbsolutelyContinuousOnInterval a 0 1)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransport μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (fun p : ℝ × Plane => μ p.1 p.2 * fderiv ℝ P (a p.1, p.2) (deriv a p.1, 0))
        (timeMeasure.prod (volume : Measure Plane)) ∧
      Integrable (fun p : ℝ × Plane => μ p.1 p.2 * fderiv ℝ P (a p.1, p.2) (0, u p.1 p.2))
        (timeMeasure.prod (volume : Measure Plane)) ∧
      Integrable (rate P a μ u) timeMeasure ∧
      AbsolutelyContinuousOnInterval (moment P a μ) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (moment P a μ) (rate P a μ u t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x : Plane => μ t x * P (a t, x)) volume ∧
        moment P a μ t = (∫ x : Plane, μ₀ x * P (a 0, x)) + ∫ s in 0..t, rate P a μ u s := by
  have hi := integrable_components hP ha hflow htransport hμ₀ hc hμ hu hU hspeed
  have hr : Integrable (rate P a μ u) timeMeasure := hi.2.2.integral_prod_left
  have hreq := rate_eq_labelRate_ae hP ha hflow htransport hμ₀ hc hμ hu hU hspeed
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := weighted_transport hflow htransport hμ₀ ht
    (fun x => P (a t, x)) (hP.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (integrable_label_moment hP ha hflow hμ₀ hc hU hspeed ht)
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : moment P a μ t =
      (∫ x : Plane, μ₀ x * P (a 0, x)) + ∫ s in 0..t, rate P a μ u s := by
    rw [show moment P a μ t = labelMoment P a X μ₀ t from (hm t ht).2,
      labelMoment_integral_equation hP ha hflow hμ₀ hc hu hU hspeed ht]
    congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hreq.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl))).symm
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hr heq
  exact ⟨hi.1, hi.2.1, hr, hac, hd, fun t ht => ⟨(hm t ht).1, heq t ht⟩⟩

end EulerLean.Patch.ParameterScalarTransport

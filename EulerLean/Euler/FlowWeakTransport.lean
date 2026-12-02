import EulerLean.Euler.FlowSupport
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Weak transport with the initial boundary term from actual trajectories

Source: Definition 1.1, PDF p. 3, and the pathwise chain-rule argument in
Lemma 6.5, PDF p. 67, arXiv:2610.40553v1.

Actual AC trajectories and scalar FTC prove the initial-boundary test identity.
Initial `L¹`, joint a.e. measurable representatives, and a genuine spacetime a.e.
speed bound justify all integrals and Fubini. Exact transport retains its per-time
a.e. label quantifiers; no simultaneous all-time transport exceptional set is added.

For the canonical convolution, initial `L¹ ∩ L^q`, `q > 2`, proves the needed speed
bound. This is the construction exponent used in Section 6.1, not a strengthened
statement of Definition 1.1 for arbitrary `p > 1`. The actual original and source-class
renormalized weak-transport interfaces are then proved. The more general composition
result applies to every continuous initially integrable renormalization. No claim
about other nonintegrable renormalization classes or flow/Euler existence is made.
-/

namespace EulerLean.Euler

open MeasureTheory Measure Set
open scoped ENNReal NNReal Topology

/-- The actual derivative of a test along the Eulerian spacetime direction `(1,u)`. -/
noncomputable def advectiveTestDerivative (u : ℝ → ℂ → ℂ) (ψ : ℝ × ℂ → ℝ)
    (z : ℝ × ℂ) : ℝ :=
  fderiv ℝ ψ z (1, 0) + fderiv ℝ ψ z (0, u z.1 z.2)

/-- Lipschitz composition preserves actual absolute continuity. -/
theorem absolutelyContinuousOnInterval_comp_lipschitz
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : ℝ → E} {g : E → F} {a b : ℝ} {K : ℝ≥0}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : LipschitzWith K g) :
    AbsolutelyContinuousOnInterval (fun t ↦ g (f t)) a b := by
  unfold AbsolutelyContinuousOnInterval at hf ⊢
  apply squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    (fun S ↦ ?_) (by simpa only [mul_zero] using hf.const_mul (K : ℝ))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hg.dist_le_mul (f (S.2 i).1) (f (S.2 i).2)

/-- Pairing two absolutely continuous curves preserves absolute continuity in
the actual product metric. -/
theorem absolutelyContinuousOnInterval_prodMk
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : ℝ → E} {g : ℝ → F} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (f t, g t)) a b := by
  unfold AbsolutelyContinuousOnInterval at hf hg ⊢
  apply squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    (fun S ↦ ?_) (by simpa only [add_zero] using hf.add hg)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [Prod.dist_eq]
  have hf0 : 0 ≤ dist (f (S.2 i).1) (f (S.2 i).2) := dist_nonneg
  have hg0 : 0 ≤ dist (g (S.2 i).1) (g (S.2 i).2) := dist_nonneg
  exact max_le (by linarith) (by linarith)

/-- A compact smooth spacetime test is absolutely continuous along every actual
absolutely continuous spacetime trajectory. -/
theorem IsInitialTransportTest.absolutelyContinuousOnInterval_along_curve
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInitialTransportTest ψ) {X : ℝ → ℂ}
    (hX : AbsolutelyContinuousOnInterval X 0 1) :
    AbsolutelyContinuousOnInterval (fun t ↦ ψ (t, X t)) 0 1 := by
  have hid : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) 0 1 :=
    (LipschitzWith.id.lipschitzOnWith).absolutelyContinuousOnInterval
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψ.compactSupport hψ.smooth
    (by simp)
  exact absolutelyContinuousOnInterval_comp_lipschitz
    (absolutelyContinuousOnInterval_prodMk hid hX) hK

/-- The chain rule uses the real full-spacetime derivative with its actual
time and spatial directions. -/
theorem IsInitialTransportTest.hasDerivAt_along_curve
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInitialTransportTest ψ) {X : ℝ → ℂ}
    {u : ℝ → ℂ → ℂ} {t : ℝ} (hX : HasDerivAt X (u t (X t)) t) :
    HasDerivAt (fun s ↦ ψ (s, X s)) (advectiveTestDerivative u ψ (t, X t)) t := by
  have hpath := (hasDerivAt_id t).prodMk hX
  have h := ((hψ.smooth.differentiable (by simp)) (t, X t)).hasFDerivAt.comp_hasDerivAt t hpath
  have hdir : fderiv ℝ ψ (t, X t) (1, u t (X t)) =
      advectiveTestDerivative u ψ (t, X t) := by
    rw [show ((1 : ℝ), u t (X t)) = (1, 0) + (0, u t (X t)) by simp, map_add]
    rfl
  simpa only [Function.comp_def, id_eq, hdir] using h

/-- Scalar FTC proves the test identity along the flow on its actual common
conull trajectory set. Integrability of the path derivative is included. -/
theorem test_identity_along_trajectories
    {u X Y : ℝ → ℂ → ℂ} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInitialTransportTest ψ) :
    ∀ᵐ x ∂(volume : Measure ℂ),
      Integrable (fun t ↦ advectiveTestDerivative u ψ (t, X t x))
        ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) ∧
      (∫ t in Ioo (0 : ℝ) 1, advectiveTestDerivative u ψ (t, X t x)) = -ψ (0, x) := by
  filter_upwards [hflow.trajectories] with x hx
  let g : ℝ → ℝ := fun t ↦ ψ (t, X t x)
  have hg : AbsolutelyContinuousOnInterval g 0 1 :=
    hψ.absolutelyContinuousOnInterval_along_curve hx.1
  have hderiv : deriv g =ᵐ[(volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)]
      (fun t ↦ advectiveTestDerivative u ψ (t, X t x)) := by
    filter_upwards [hx.2.2] with t ht
    exact (hψ.hasDerivAt_along_curve ht).deriv
  have hint : Integrable (deriv g) ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hg.intervalIntegrable_deriv
  refine ⟨hint.congr hderiv, ?_⟩
  calc
    _ = ∫ t in Ioo (0 : ℝ) 1, deriv g t := integral_congr_ae hderiv.symm
    _ = ∫ t in (0 : ℝ)..1, deriv g t := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    _ = g 1 - g 0 := hg.integral_deriv_eq_sub
    _ = _ := by
      change ψ (1, X 1 x) - ψ (0, X 0 x) = -ψ (0, x)
      rw [hψ.terminal_zero, hx.2.1, zero_sub]

/-- The actual derivative of a compact smooth initial-boundary test has a global
finite operator bound. -/
theorem IsInitialTransportTest.exists_fderiv_bound
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInitialTransportTest ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ ψ z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hψ.compactSupport.fderiv ℝ).exists_bound_of_continuous
    (hψ.smooth.continuous_fderiv (by simp))
  exact ⟨C, (norm_nonneg _).trans (hC (0, 0)), hC⟩

theorem IsInitialTransportTest.advectiveTestDerivative_aestronglyMeasurable
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInitialTransportTest ψ) {u : ℝ → ℂ → ℂ}
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume) :
    AEStronglyMeasurable (advectiveTestDerivative u ψ) WeakEquation.spacetimeVolume := by
  have heval := hψ.smooth.continuous_fderiv_apply (by simp)
  have htime : Continuous (fun z : ℝ × ℂ ↦ fderiv ℝ ψ z (1, 0)) :=
    heval.comp (continuous_id.prodMk continuous_const)
  exact htime.aestronglyMeasurable.add (heval.comp_aestronglyMeasurable
    (aestronglyMeasurable_id.prodMk (aestronglyMeasurable_const.prodMk hu)))

/-- A genuine a.e. Eulerian speed bound bounds the actual test derivative. -/
theorem IsInitialTransportTest.advectiveTestDerivative_ae_bound
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInitialTransportTest ψ) {u : ℝ → ℂ → ℂ}
    {U : ℝ} (hU : 0 ≤ U)
    (hu : ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖u z.1 z.2‖ ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂WeakEquation.spacetimeVolume,
      ‖advectiveTestDerivative u ψ z‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hψ.exists_fderiv_bound
  refine ⟨C * (1 + U), mul_nonneg hC0 (by linarith), ?_⟩
  filter_upwards [hu] with z hz
  have htime : ‖fderiv ℝ ψ z (1, 0)‖ ≤ C := by
    simpa only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, mul_one] using
      ((fderiv ℝ ψ z).le_opNorm ((1 : ℝ), (0 : ℂ))).trans
        (mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))
  have hspace : ‖fderiv ℝ ψ z (0, u z.1 z.2)‖ ≤ C * U := by
    calc
      _ ≤ ‖fderiv ℝ ψ z‖ * ‖((0 : ℝ), u z.1 z.2)‖ := (fderiv ℝ ψ z).le_opNorm _
      _ = ‖fderiv ℝ ψ z‖ * ‖u z.1 z.2‖ := by simp only [Prod.norm_def, norm_zero,
          max_eq_right (norm_nonneg _)]
      _ ≤ C * U := mul_le_mul (hC z) hz (norm_nonneg _) hC0
  exact (norm_add_le _ _).trans (by linarith)

/-- Exact measure-preserving transport and actual joint a.e. measurability
give genuine global spacetime `L¹` integrability from the initial `L¹` datum. -/
theorem integrable_spacetime_of_exactTransport
    {u X Y : ℝ → ℂ → ℂ} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → ℂ → ℝ} {a₀ : ℂ → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ a z.1 z.2) WeakEquation.spacetimeVolume)
    (ha₀ : Integrable a₀ volume) :
    Integrable (fun z : ℝ × ℂ ↦ a z.1 z.2) WeakEquation.spacetimeVolume := by
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at ha ⊢
  apply (integrable_prod_iff ha).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply memLp_one_iff_integrable.mp
    exact (Invariants.memLp_iff_at_every_time hflow htransport 1 t (Ioo_subset_Icc_self ht)).mpr
      (memLp_one_iff_integrable.mpr ha₀)
  · have hcas := Invariants.casimirs_at_every_time hflow htransport (fun r : ℝ ↦ ‖r‖) ha₀.norm
    apply (integrable_const (∫ x : ℂ, ‖a₀ x‖)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hcas t (Ioo_subset_Icc_self ht)).2.symm

/-- The actual weak-transport density is absolutely integrable; this uses a
global `L¹` quantity and the proved a.e. bound on its test derivative. -/
theorem transportDensity_integrable_of_flow
    {u X Y : ℝ → ℂ → ℂ} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → ℂ → ℝ} {a₀ : ℂ → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ a z.1 z.2) WeakEquation.spacetimeVolume)
    (ha₀ : Integrable a₀ volume)
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖u z.1 z.2‖ ≤ U)
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInitialTransportTest ψ) :
    Integrable (transportDensity a u ψ) WeakEquation.spacetimeVolume := by
  obtain ⟨C, _, hC⟩ := hψ.advectiveTestDerivative_ae_bound hU hspeed
  exact (integrable_spacetime_of_exactTransport hflow htransport ha ha₀).smul_bdd C
    (hψ.advectiveTestDerivative_aestronglyMeasurable hu) hC

/-- Absolute integrability of the genuine initial boundary term. -/
theorem IsInitialTransportTest.initial_term_integrable
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInitialTransportTest ψ) {a₀ : ℂ → ℝ}
    (ha₀ : Integrable a₀ volume) : Integrable (fun x : ℂ ↦ a₀ x * ψ (0, x)) volume := by
  obtain ⟨C, hC⟩ := hψ.compactSupport.exists_bound_of_continuous hψ.smooth.continuous
  exact ha₀.smul_bdd C
    (hψ.smooth.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ hC (0, x))

/-- Real spacetime coordinates of the actual flow preserve the physical slab
measure, including the null endpoints of the closed time subtype. -/
theorem flowCoordinates_measurePreserving
    {u X Y : ℝ → ℂ → ℂ} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y) :
    MeasurePreserving (fun p : Icc (0 : ℝ) 1 × ℂ ↦ ((p.1 : ℝ), X p.1.1 p.2))
      ((volume : Measure (Icc (0 : ℝ) 1)).prod (volume : Measure ℂ))
      WeakEquation.spacetimeVolume := by
  have htime : MeasurePreserving ((↑) : Icc (0 : ℝ) 1 → ℝ)
      (volume : Measure (Icc (0 : ℝ) 1))
      ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    measurePreserving_subtype_coe measurableSet_Icc
  have hcoords : MeasurePreserving
      (fun p : Icc (0 : ℝ) 1 × ℂ ↦ ((p.1 : ℝ), p.2))
      ((volume : Measure (Icc (0 : ℝ) 1)).prod (volume : Measure ℂ))
      WeakEquation.spacetimeVolume := by
    rw [Flow.spacetimeVolume_eq_restrictedTime_prod,
      Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact htime.prod (MeasurePreserving.id (volume : Measure ℂ))
  exact hcoords.comp hflow.spacetime_measurePreserving

/-- Change of variables for a genuine a.e. measurable function under a measure
preserving map; no injectivity representative is required. -/
theorem integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {F : α → β} (hF : MeasurePreserving F μ ν)
    {f : β → ℝ} (hf : AEStronglyMeasurable f ν) :
    (∫ x, f (F x) ∂μ) = ∫ y, f y ∂ν := by
  have hmap : AEStronglyMeasurable f (Measure.map F μ) := by simpa only [hF.map_eq] using hf
  simpa only [hF.map_eq] using (integral_map hF.measurable.aemeasurable hmap).symm

/-- Bounded speed and the initial `L¹` datum justify the actual time-label
product integrability needed for the pathwise Fubini argument. -/
theorem weighted_test_derivative_along_flow_integrable
    {u X Y : ℝ → ℂ → ℂ} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a₀ : ℂ → ℝ} (ha₀ : Integrable a₀ volume)
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖u z.1 z.2‖ ≤ U)
    {ψ : ℝ × ℂ → ℝ} (hψ : IsInitialTransportTest ψ) :
    Integrable (fun p : Icc (0 : ℝ) 1 × ℂ ↦
      a₀ p.2 * advectiveTestDerivative u ψ (p.1.1, X p.1.1 p.2))
      ((volume : Measure (Icc (0 : ℝ) 1)).prod (volume : Measure ℂ)) := by
  have hmap := flowCoordinates_measurePreserving hflow
  have ha₀prod : Integrable (fun p : Icc (0 : ℝ) 1 × ℂ ↦ a₀ p.2)
      ((volume : Measure (Icc (0 : ℝ) 1)).prod (volume : Measure ℂ)) := by
    simpa only [one_mul] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : Icc (0 : ℝ) 1 ↦ (1 : ℝ)) volume).mul_prod ha₀
  obtain ⟨C, _, hC⟩ := hψ.advectiveTestDerivative_ae_bound hU hspeed
  exact ha₀prod.smul_bdd C
    ((hψ.advectiveTestDerivative_aestronglyMeasurable hu).comp_quasiMeasurePreserving
      hmap.quasiMeasurePreserving)
    (hmap.quasiMeasurePreserving.ae hC)

/-- The actual RLF and exact transport imply the distributional transport
equation with its initial boundary term. All three Fubini/change-of-variables
uses occur for functions whose absolute integrability is proved above. -/
theorem hasWeakTransportWithInitial_of_flow
    {u X Y : ℝ → ℂ → ℂ} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → ℂ → ℝ} {a₀ : ℂ → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ a z.1 z.2) WeakEquation.spacetimeVolume)
    (ha₀ : Integrable a₀ volume)
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖u z.1 z.2‖ ≤ U) :
    HasWeakTransportWithInitial a a₀ u := by
  intro ψ hψ
  have htest := transportDensity_integrable_of_flow hflow htransport ha ha₀ hu hU hspeed hψ
  have hboundary := hψ.initial_term_integrable ha₀
  refine ⟨htest, hboundary, ?_⟩
  have hmap := flowCoordinates_measurePreserving hflow
  let F : Icc (0 : ℝ) 1 × ℂ → ℝ := fun p ↦
    transportDensity a u ψ (p.1.1, X p.1.1 p.2)
  let G : Icc (0 : ℝ) 1 × ℂ → ℝ := fun p ↦
    a₀ p.2 * advectiveTestDerivative u ψ (p.1.1, X p.1.1 p.2)
  have hF : Integrable F ((volume : Measure (Icc (0 : ℝ) 1)).prod (volume : Measure ℂ)) :=
    hmap.integrable_comp_of_integrable htest
  have hG : Integrable G ((volume : Measure (Icc (0 : ℝ) 1)).prod (volume : Measure ℂ)) :=
    weighted_test_derivative_along_flow_integrable hflow ha₀ hu hU hspeed hψ
  have hchange : (∫ z, transportDensity a u ψ z ∂WeakEquation.spacetimeVolume) =
      ∫ p, G p ∂((volume : Measure (Icc (0 : ℝ) 1)).prod (volume : Measure ℂ)) := by
    calc
      _ = ∫ p, F p ∂((volume : Measure (Icc (0 : ℝ) 1)).prod (volume : Measure ℂ)) :=
        (integral_comp_measurePreserving hmap htest.aestronglyMeasurable).symm
      _ = ∫ t : Icc (0 : ℝ) 1, ∫ x : ℂ, F (t, x) := integral_prod F hF
      _ = ∫ t : Icc (0 : ℝ) 1, ∫ x : ℂ, G (t, x) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t ↦ integral_congr_ae
          ((htransport t.1 t.2).mono fun x hx ↦ by
            change a t.1 (X t.1 x) * _ = a₀ x * _
            rw [hx]
            rfl)
      _ = _ := (integral_prod G hG).symm
  have hpath : ∀ᵐ x ∂(volume : Measure ℂ),
      (∫ t : Icc (0 : ℝ) 1, advectiveTestDerivative u ψ (t.1, X t.1 x)) = -ψ (0, x) := by
    filter_upwards [test_identity_along_trajectories hflow hψ] with x hx
    rw [integral_subtype measurableSet_Icc
      (fun t : ℝ ↦ advectiveTestDerivative u ψ (t, X t x)), integral_Icc_eq_integral_Ioo]
    exact hx.2
  have hintegral : (∫ p, G p ∂((volume : Measure (Icc (0 : ℝ) 1)).prod (volume : Measure ℂ))) =
      -(∫ x : ℂ, a₀ x * ψ (0, x)) := by
    calc
      _ = ∫ x : ℂ, ∫ t : Icc (0 : ℝ) 1, G (t, x) := integral_prod_symm G hG
      _ = ∫ x : ℂ, -(a₀ x * ψ (0, x)) := by
        apply integral_congr_ae
        filter_upwards [hpath] with x hx
        change (∫ t : Icc (0 : ℝ) 1, a₀ x * advectiveTestDerivative u ψ (t.1, X t.1 x)) = _
        rw [integral_const_mul, hx]
        ring
      _ = _ := integral_neg _
  rw [hchange, hintegral, neg_add_cancel]

/-- Any continuous initially integrable composition is transported weakly.
Exact transport is composed at each time; no chain rule for the rough vorticity
or additional regularity of that vorticity is assumed. -/
theorem hasWeakTransportWithInitial_comp_of_flow
    {u X Y : ℝ → ℂ → ℂ} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → ℂ → ℝ} {a₀ : ℂ → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ a z.1 z.2) WeakEquation.spacetimeVolume)
    {B : ℝ → ℝ} (hB : Continuous B) (hB₀ : Integrable (fun x : ℂ ↦ B (a₀ x)) volume)
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖u z.1 z.2‖ ≤ U) :
    HasWeakTransportWithInitial (fun t x ↦ B (a t x)) (fun x ↦ B (a₀ x)) u := by
  have hBtransport : Flow.ExactTransport (fun t x ↦ B (a t x)) (fun x ↦ B (a₀ x)) X := by
    intro t ht
    filter_upwards [htransport t ht] with x hx
    exact congrArg B hx
  apply hasWeakTransportWithInitial_of_flow hflow
    hBtransport (hB.comp_aestronglyMeasurable ha) hB₀ hu hU hspeed

/-- The actual source renormalization class has bounded derivative, hence its
members are globally Lipschitz. -/
theorem IsRenormalization.exists_lipschitzWith {B : ℝ → ℝ} (hB : IsRenormalization B) :
    ∃ K : ℝ≥0, LipschitzWith K B := by
  obtain ⟨C, hC⟩ := hB.compactDerivative.exists_bound_of_continuous
    (hB.c1.continuous_deriv (by norm_num))
  have hC0 : 0 ≤ C := (norm_nonneg (deriv B 0)).trans (hC 0)
  refine ⟨⟨C, hC0⟩, lipschitzWith_of_nnnorm_deriv_le (hB.c1.differentiable (by norm_num)) ?_⟩
  intro x
  change ‖deriv B x‖ ≤ C
  exact hC x

/-- `B(0)=0` and its proved global Lipschitz bound make the initial source
renormalization absolutely integrable for every actual `L¹` datum. -/
theorem IsRenormalization.integrable_comp {B : ℝ → ℝ} (hB : IsRenormalization B)
    {a₀ : ℂ → ℝ} (ha₀ : Integrable a₀ volume) :
    Integrable (fun x : ℂ ↦ B (a₀ x)) volume := by
  obtain ⟨K, hK⟩ := hB.exists_lipschitzWith
  apply (ha₀.norm.const_mul (K : ℝ)).mono'
    (hB.c1.continuous.comp_aestronglyMeasurable ha₀.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x ↦ by
    simpa only [hB.zero, dist_zero_right] using hK.dist_le_mul (a₀ x) 0

/-- The bounded `C¹`, zero-at-zero, compact-derivative class stated on p. 67
satisfies the actual initial-boundary renormalized transport interface. -/
theorem hasRenormalizedTransport_of_flow
    {u X Y : ℝ → ℂ → ℂ} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {a : ℝ → ℂ → ℝ} {a₀ : ℂ → ℝ} (htransport : Flow.ExactTransport a a₀ X)
    (ha : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ a z.1 z.2) WeakEquation.spacetimeVolume)
    (ha₀ : Integrable a₀ volume)
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖u z.1 z.2‖ ≤ U) :
    HasRenormalizedTransport a a₀ u := by
  intro B hB
  exact hasWeakTransportWithInitial_comp_of_flow hflow htransport ha hB.c1.continuous
    (hB.integrable_comp ha₀) hu hU hspeed

/-- Canonical velocity, transported initial `L¹ ∩ L^q` data, and genuine joint
measurability produce an actual finite spacetime speed bound. This estimate
requires no support assumption or bounded-vorticity hypothesis. -/
theorem canonical_spacetime_speed_bound_of_flow
    {q : ℝ} (hq : 2 < q) {u X Y : ℝ → ℂ → ℂ}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → ℂ → ℝ} {ω₀ : ℂ → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (hcanonical : IsCanonicalVelocity ω u)
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    (hω₀1 : MemLp ω₀ 1 volume) (hω₀q : MemLp ω₀ (ENNReal.ofReal q) volume) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖u z.1 z.2‖ ≤ U := by
  let M : ℝ := (eLpNorm ω₀ 1 volume).toReal + (eLpNorm ω₀ (ENNReal.ofReal q) volume).toReal
  have hM0 : 0 ≤ M := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine ⟨canonicalVelocityBoundConstant q * M,
    mul_nonneg (canonicalVelocityBoundConstant_pos q).le hM0, ?_⟩
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod]
  apply Flow.ae_spacetime_bound_of_ae_slices hu
  intro t ht
  have hnorm1 := Invariants.memLp_and_eLpNorm_at_every_time hflow htransport hω₀1 t ht
  have hnormq := Invariants.memLp_and_eLpNorm_at_every_time hflow htransport hω₀q t ht
  have hMt : (eLpNorm (ω t) 1 volume).toReal +
      (eLpNorm (ω t) (ENNReal.ofReal q) volume).toReal ≤ M := by
    rw [hnorm1.2, hnormq.2]
  filter_upwards [hcanonical t ht] with x hx
  rw [hx.2]
  exact norm_canonicalVelocity_le_of_norms_le hq hnorm1.1 hnormq.1 hMt x

/-- The original and source-class renormalized weak equations follow from the
actual canonical RLF and initial `L¹ ∩ L^q`, `q > 2`. The velocity bound is proved
from these hypotheses, rather than supplied as an additional oracle. -/
theorem weak_and_renormalized_transport_of_canonical_flow
    {q : ℝ} (hq : 2 < q) {u X Y : ℝ → ℂ → ℂ}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → ℂ → ℝ} {ω₀ : ℂ → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (hcanonical : IsCanonicalVelocity ω u)
    (hω : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ ω z.1 z.2) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (fun z : ℝ × ℂ ↦ u z.1 z.2) WeakEquation.spacetimeVolume)
    (hω₀1 : MemLp ω₀ 1 volume) (hω₀q : MemLp ω₀ (ENNReal.ofReal q) volume) :
    HasWeakTransportWithInitial ω ω₀ u ∧ HasRenormalizedTransport ω ω₀ u := by
  obtain ⟨U, hU, hspeed⟩ := canonical_spacetime_speed_bound_of_flow hq hflow htransport
    hcanonical hu hω₀1 hω₀q
  exact ⟨hasWeakTransportWithInitial_of_flow hflow htransport hω
      (memLp_one_iff_integrable.mp hω₀1) hu hU hspeed,
    hasRenormalizedTransport_of_flow hflow htransport hω
      (memLp_one_iff_integrable.mp hω₀1) hu hU hspeed⟩

/-- An evolution's existing representatives and initial conditions supply the
bridge directly when its datum has the construction exponent `q > 2`.
The evolution's declared exponent `p > 1` is not strengthened. -/
theorem LagrangianEulerEvolution.weak_and_renormalized_transport
    {p : ℝ} {hp : 1 < p} {ω₀ : ℂ → ℝ} (e : LagrangianEulerEvolution p hp ω₀)
    {q : ℝ} (hq : 2 < q) (hω₀q : MemLp ω₀ (ENNReal.ofReal q) volume) :
    HasWeakTransportWithInitial e.vorticity ω₀ e.velocity ∧
      HasRenormalizedTransport e.vorticity ω₀ e.velocity := by
  have hω₀1 : MemLp ω₀ 1 volume :=
    (memLp_congr_ae e.initialVorticity).mp (e.vorticity_l1.memLp 0 ⟨le_rfl, zero_le_one⟩)
  exact weak_and_renormalized_transport_of_canonical_flow hq e.regularLagrangianFlow
    e.exactTransport e.canonical e.vorticity_measurable e.velocity_measurable hω₀1 hω₀q

end EulerLean.Euler

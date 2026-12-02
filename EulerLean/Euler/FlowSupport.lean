import EulerLean.Euler.CanonicalBounds
import EulerLean.Euler.Invariants
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Displacement and essential support from the actual Lagrangian flow

Source: Lemma 6.2, equations (6.3) and (6.5), PDF pp. 63–64,
arXiv:2610.40553v1. The conclusions concern a common conull set of flow labels
and the every-time essential support of the transported vorticity.

The main displacement theorem allows a genuine spacetime a.e. velocity bound:
joint measurability and per-time measure preservation prove that the spacetime
flow map preserves measure, so this bound holds along a common conull family of
trajectories. Scalar FTC applied to continuous-linear projections of the actual
absolutely continuous trajectories proves their displacement bound.

The canonical corollary derives one speed and one support ball from the initial
`L¹ + L^q` bound and exact transport. No uniform vorticity `L∞` hypothesis is added.
No flow existence, Euler existence, Sobolev estimate, or full Lemma 6.2 is claimed.
-/

namespace EulerLean.Flow

open MeasureTheory Measure Set
open scoped ENNReal Topology

/-- Continuous linear maps preserve actual absolute continuity. -/
theorem absolutelyContinuousOnInterval_continuousLinearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (L : E →L[ℝ] F) :
    AbsolutelyContinuousOnInterval (fun t ↦ L (f t)) a b := by
  unfold AbsolutelyContinuousOnInterval at hf ⊢
  apply squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    (fun S ↦ ?_) (by simpa only [mul_zero] using hf.const_mul ‖L‖)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  simpa only [dist_eq_norm, ← map_sub] using L.le_opNorm (f (S.2 i).1 - f (S.2 i).2)

/-- Absolute continuity and an a.e. genuine velocity bound imply displacement
at most speed times elapsed time. Only scalar FTC is needed after projecting
onto the actual endpoint displacement. -/
theorem norm_sub_le_of_ac_ae_hasDerivAt {f v : ℝ → ℂ} {a b U : ℝ}
    (hab : a ≤ b) (hU : 0 ≤ U) (hf : AbsolutelyContinuousOnInterval f a b)
    (hv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      HasDerivAt f (v t) t ∧ ‖v t‖ ≤ U) :
    ‖f b - f a‖ ≤ U * (b - a) := by
  let d : ℂ := f b - f a
  let g : ℝ → ℝ := fun t ↦ inner ℝ d (f t)
  have hg : AbsolutelyContinuousOnInterval g a b :=
    absolutelyContinuousOnInterval_continuousLinearMap hf (innerSL ℝ d)
  have hderiv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      deriv g t ≤ ‖d‖ * U := by
    filter_upwards [hv] with t ht
    have hd : HasDerivAt g (inner ℝ d (v t)) t :=
      (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t ht.1
    rw [hd.deriv]
    exact (real_inner_le_norm d (v t)).trans
      (mul_le_mul_of_nonneg_left ht.2 (norm_nonneg d))
  have hderiv' : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc a b)),
      deriv g t ≤ ‖d‖ * U := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hbound : ‖d‖ ^ 2 ≤ ‖d‖ * (U * (b - a)) := by
    have hmono := intervalIntegral.integral_mono_ae_restrict hab hg.intervalIntegrable_deriv
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ ‖d‖ * U) volume a b) hderiv'
    rw [hg.integral_deriv_eq_sub] at hmono
    have hdiff : g b - g a = ‖d‖ ^ 2 := by
      change inner ℝ d (f b) - inner ℝ d (f a) = ‖d‖ ^ 2
      rw [← inner_sub_right]
      exact real_inner_self_eq_norm_sq d
    rw [hdiff] at hmono
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_assoc, mul_left_comm,
      mul_comm] using hmono
  by_cases hd : ‖d‖ = 0
  · change ‖d‖ ≤ U * (b - a)
    rw [hd]
    exact mul_nonneg hU (sub_nonneg.mpr hab)
  · have hdpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd)
    nlinarith

/-- Every trajectory on the flow's common conull label set obeys the displacement
bound at all physical times when the actual velocity is bounded pointwise. -/
theorem IsInvertibleRegularLagrangianFlow.displacement_of_pointwise_bound
    {u X Y : ℝ → ℂ → ℂ} (hflow : IsInvertibleRegularLagrangianFlow u X Y)
    {U : ℝ} (hU : 0 ≤ U) (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, ‖u t x‖ ≤ U) :
    ∀ᵐ x ∂(volume : Measure ℂ), ∀ t ∈ Icc (0 : ℝ) 1, ‖X t x - x‖ ≤ U * t := by
  filter_upwards [hflow.trajectories] with x hx
  intro t ht
  have hac : AbsolutelyContinuousOnInterval (fun s ↦ X s x) 0 t :=
    hx.1.mono (by simpa only [uIcc_of_le ht.1, uIcc_of_le zero_le_one] using
      Icc_subset_Icc le_rfl ht.2)
  have hode : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 t)),
      HasDerivAt (fun z ↦ X z x) (u s (X s x)) s :=
    hx.2.2.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl))
  have hbound : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 t)),
      HasDerivAt (fun z ↦ X z x) (u s (X s x)) s ∧ ‖u s (X s x)‖ ≤ U := by
    filter_upwards [hode, ae_restrict_mem measurableSet_Ioo] with s hs hst
    exact ⟨hs, hu s ⟨hst.1.le, hst.2.le.trans ht.2⟩ _⟩
  simpa only [hx.2.1, sub_zero] using norm_sub_le_of_ac_ae_hasDerivAt ht.1 hU hac hbound

/-- Exact transport and the actual measure-preserving inverse transfer a common
conull displacement bound into the every-time essential-support estimate. -/
theorem IsInvertibleRegularLagrangianFlow.support_of_displacement
    {u X Y : ℝ → ℂ → ℂ} (hflow : IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → ℂ → ℝ} {ω₀ : ℂ → ℝ} (htransport : ExactTransport ω ω₀ X)
    {R₀ U : ℝ}
    (hdisplacement : ∀ᵐ x ∂(volume : Measure ℂ),
      ∀ t ∈ Icc (0 : ℝ) 1, ‖X t x - x‖ ≤ U * t)
    (hω₀ : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ Metric.ball 0 R₀ → ω₀ x = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure ℂ),
      x ∉ Metric.ball 0 (R₀ + U * t) → ω t x = 0 := by
  intro t ht
  have hinverse := hflow.inverse_at t ht
  have hEulerian := (hinverse.transport_iff (ω t) ω₀).mp (htransport t ht)
  filter_upwards [hEulerian, hinverse.right_inverse_ae,
    hinverse.inverse_measurePreserving.quasiMeasurePreserving.ae hdisplacement,
    hinverse.inverse_measurePreserving.quasiMeasurePreserving.ae hω₀] with x hx hright hd hzero
  intro hout
  rw [hx]
  apply hzero
  intro hin
  have hlabel : ‖Y t x‖ < R₀ := by
    simpa only [Metric.mem_ball, dist_zero_right] using hin
  have hmove : ‖x - Y t x‖ ≤ U * t := by
    simpa only [hright] using hd t ht
  have htriangle : ‖x‖ ≤ ‖x - Y t x‖ + ‖Y t x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - Y t x) (Y t x)
  apply hout
  simp only [Metric.mem_ball, dist_zero_right]
  linarith

/-- The every-time support bound follows from the pointwise velocity bound and
the genuine AC/ODE displacement theorem above. -/
theorem IsInvertibleRegularLagrangianFlow.support_of_pointwise_bound
    {u X Y : ℝ → ℂ → ℂ} (hflow : IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → ℂ → ℝ} {ω₀ : ℂ → ℝ} (htransport : ExactTransport ω ω₀ X)
    {R₀ U : ℝ} (hU : 0 ≤ U)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, ‖u t x‖ ≤ U)
    (hω₀ : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ Metric.ball 0 R₀ → ω₀ x = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure ℂ),
      x ∉ Metric.ball 0 (R₀ + U * t) → ω t x = 0 :=
  hflow.support_of_displacement htransport (hflow.displacement_of_pointwise_bound hU hu) hω₀

/-- One open ball works for the whole closed physical time interval. The
conclusion is every-time essential support, not pointwise support of the chosen representative. -/
theorem IsInvertibleRegularLagrangianFlow.common_support_of_pointwise_bound
    {u X Y : ℝ → ℂ → ℂ} (hflow : IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → ℂ → ℝ} {ω₀ : ℂ → ℝ} (htransport : ExactTransport ω ω₀ X)
    {R₀ U : ℝ} (hU : 0 ≤ U)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, ‖u t x‖ ≤ U)
    (hω₀ : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ Metric.ball 0 R₀ → ω₀ x = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure ℂ),
      x ∉ Metric.ball 0 (R₀ + U) → ω t x = 0 := by
  intro t ht
  filter_upwards [hflow.support_of_pointwise_bound htransport hU hu hω₀ t ht] with x hx
  intro hout
  apply hx
  exact fun hin ↦ hout (Metric.ball_subset_ball (by nlinarith [ht.2]) hin)

/-- Per-time measure preservation and the actual joint measurability in the
flow definition make its full spacetime skew map measure preserving. -/
theorem IsInvertibleRegularLagrangianFlow.spacetime_measurePreserving
    {u X Y : ℝ → ℂ → ℂ} (hflow : IsInvertibleRegularLagrangianFlow u X Y) :
    MeasurePreserving (fun p : Icc (0 : ℝ) 1 × ℂ ↦ (p.1, X p.1.1 p.2))
      ((volume : Measure (Icc (0 : ℝ) 1)).prod (volume : Measure ℂ))
      ((volume : Measure (Icc (0 : ℝ) 1)).prod (volume : Measure ℂ)) := by
  exact (MeasurePreserving.id (volume : Measure (Icc (0 : ℝ) 1))).skew_product
    (g := fun t : Icc (0 : ℝ) 1 ↦ X t.1) hflow.measurable
    (Filter.Eventually.of_forall fun t ↦ (hflow.inverse_at t.1 t.2).measurePreserving.map_eq)

/-- A genuine spacetime a.e. speed bound pulls back to a common conull set of
labels and a.e. times along their actual trajectories. No velocity bound along
the flow is assumed in this statement. -/
theorem IsInvertibleRegularLagrangianFlow.ae_speed_along_trajectories
    {u X Y : ℝ → ℂ → ℂ} (hflow : IsInvertibleRegularLagrangianFlow u X Y)
    {U : ℝ} (hu : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod
      (volume : Measure ℂ)), ‖u p.1 p.2‖ ≤ U) :
    ∀ᵐ x ∂(volume : Measure ℂ), ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)),
      ‖u t (X t x)‖ ≤ U := by
  have hμ : (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1) =
      (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [hμ] at hu
  have hcoe : MeasurePreserving
      (fun p : Icc (0 : ℝ) 1 × ℂ ↦ ((p.1 : ℝ), p.2))
      ((volume : Measure (Icc (0 : ℝ) 1)).prod (volume : Measure ℂ))
      (((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).prod (volume : Measure ℂ)) := by
    have htime : MeasurePreserving ((↑) : Icc (0 : ℝ) 1 → ℝ)
        (volume : Measure (Icc (0 : ℝ) 1))
        ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
      measurePreserving_subtype_coe measurableSet_Icc
    exact htime.prod (MeasurePreserving.id (volume : Measure ℂ))
  have hbound_subtype := hcoe.quasiMeasurePreserving.ae hu
  have hbound_flow := hflow.spacetime_measurePreserving.quasiMeasurePreserving.ae hbound_subtype
  have hswap : ∀ᵐ p ∂((volume : Measure ℂ).prod (volume : Measure (Icc (0 : ℝ) 1))),
      ‖u p.2.1 (X p.2.1 p.1)‖ ≤ U :=
    measurePreserving_swap.quasiMeasurePreserving.ae hbound_flow
  filter_upwards [ae_ae_of_ae_prod hswap] with x hx
  have hx' : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)),
      ‖u t (X t x)‖ ≤ U :=
    (ae_restrict_iff_subtype measurableSet_Icc).mpr hx
  exact hx'.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))

/-- The full displacement estimate only needs a spacetime a.e. velocity bound.
The ODE and its speed bound hold together on one conull label set. -/
theorem IsInvertibleRegularLagrangianFlow.displacement_of_spacetime_ae_bound
    {u X Y : ℝ → ℂ → ℂ} (hflow : IsInvertibleRegularLagrangianFlow u X Y)
    {U : ℝ} (hU : 0 ≤ U)
    (hu : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod
      (volume : Measure ℂ)), ‖u p.1 p.2‖ ≤ U) :
    ∀ᵐ x ∂(volume : Measure ℂ), ∀ t ∈ Icc (0 : ℝ) 1, ‖X t x - x‖ ≤ U * t := by
  filter_upwards [hflow.trajectories, hflow.ae_speed_along_trajectories hu] with x hx hspeed
  intro t ht
  have hac : AbsolutelyContinuousOnInterval (fun s ↦ X s x) 0 t :=
    hx.1.mono (by simpa only [uIcc_of_le ht.1, uIcc_of_le zero_le_one] using
      Icc_subset_Icc le_rfl ht.2)
  have hbound : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 t)),
      HasDerivAt (fun z ↦ X z x) (u s (X s x)) s ∧ ‖u s (X s x)‖ ≤ U := by
    apply (hx.2.2.and hspeed).filter_mono
    exact ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl)
  simpa only [hx.2.1, sub_zero] using norm_sub_le_of_ac_ae_hasDerivAt ht.1 hU hac hbound

/-- The a.e. inverse obeys the same displacement bound at every physical time.
Its exceptional set of Eulerian points may depend on that time. -/
theorem IsInvertibleRegularLagrangianFlow.inverse_displacement_of_spacetime_ae_bound
    {u X Y : ℝ → ℂ → ℂ} (hflow : IsInvertibleRegularLagrangianFlow u X Y)
    {U : ℝ} (hU : 0 ≤ U)
    (hu : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod
      (volume : Measure ℂ)), ‖u p.1 p.2‖ ≤ U) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure ℂ), ‖Y t x - x‖ ≤ U * t := by
  intro t ht
  have hinverse := hflow.inverse_at t ht
  filter_upwards [hinverse.inverse_measurePreserving.quasiMeasurePreserving.ae
    (hflow.displacement_of_spacetime_ae_bound hU hu), hinverse.right_inverse_ae] with x hx hright
  have h := hx t ht
  rw [hright, norm_sub_rev] at h
  exact h

/-- Every-time essential support from a genuine spacetime a.e. speed bound. -/
theorem IsInvertibleRegularLagrangianFlow.support_of_spacetime_ae_bound
    {u X Y : ℝ → ℂ → ℂ} (hflow : IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → ℂ → ℝ} {ω₀ : ℂ → ℝ} (htransport : ExactTransport ω ω₀ X)
    {R₀ U : ℝ} (hU : 0 ≤ U)
    (hu : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod
      (volume : Measure ℂ)), ‖u p.1 p.2‖ ≤ U)
    (hω₀ : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ Metric.ball 0 R₀ → ω₀ x = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure ℂ),
      x ∉ Metric.ball 0 (R₀ + U * t) → ω t x = 0 :=
  hflow.support_of_displacement htransport (hflow.displacement_of_spacetime_ae_bound hU hu) hω₀

/-- One common open support ball for every physical time, with a spacetime a.e.
velocity bound and no pointwise representative assumption. -/
theorem IsInvertibleRegularLagrangianFlow.common_support_of_spacetime_ae_bound
    {u X Y : ℝ → ℂ → ℂ} (hflow : IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → ℂ → ℝ} {ω₀ : ℂ → ℝ} (htransport : ExactTransport ω ω₀ X)
    {R₀ U : ℝ} (hU : 0 ≤ U)
    (hu : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod
      (volume : Measure ℂ)), ‖u p.1 p.2‖ ≤ U)
    (hω₀ : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ Metric.ball 0 R₀ → ω₀ x = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure ℂ),
      x ∉ Metric.ball 0 (R₀ + U) → ω t x = 0 := by
  intro t ht
  filter_upwards [hflow.support_of_spacetime_ae_bound htransport hU hu hω₀ t ht] with x hx
  intro hout
  apply hx
  exact fun hin ↦ hout (Metric.ball_subset_ball (by nlinarith [ht.2]) hin)

/-- The physical slab measure is the actual product of restricted time measure
and planar Lebesgue measure. -/
theorem spacetimeVolume_eq_restrictedTime_prod : WeakEquation.spacetimeVolume =
    ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure ℂ) := by
  rw [WeakEquation.spacetimeVolume, WeakEquation.spacetimeSlab, Measure.volume_eq_prod,
    ← Measure.restrict_prod_eq_prod_univ]

/-- For a jointly a.e. measurable representative, a bound on a.e. spatial points
at every physical time is a genuine spacetime a.e. bound. A measurable modification
is used before the reverse Fubini implication, avoiding any nonmeasurable-set shortcut. -/
theorem ae_spacetime_bound_of_ae_slices {u : ℝ → ℂ → ℂ} {U : ℝ}
    (hu : AEStronglyMeasurable (fun p : ℝ × ℂ ↦ u p.1 p.2) WeakEquation.spacetimeVolume)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure ℂ), ‖u t x‖ ≤ U) :
    ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod
      (volume : Measure ℂ)), ‖u p.1 p.2‖ ≤ U := by
  rw [spacetimeVolume_eq_restrictedTime_prod] at hu
  let v : ℝ × ℂ → ℂ := hu.mk (fun p : ℝ × ℂ ↦ u p.1 p.2)
  have heq : (fun p : ℝ × ℂ ↦ u p.1 p.2) =ᵐ[
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure ℂ)] v := hu.ae_eq_mk
  have hv : Measurable v := hu.stronglyMeasurable_mk.measurable
  have hvslices : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)),
      ∀ᵐ x ∂(volume : Measure ℂ), ‖v (t, x)‖ ≤ U := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_ae_of_ae_prod heq] with t ht heqt
    filter_upwards [hbound t (Ioo_subset_Icc_self ht), heqt] with x hx heqx
    simpa only [← heqx] using hx
  have hvbound : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod
      (volume : Measure ℂ)), ‖v p‖ ≤ U :=
    (ae_prod_iff_ae_ae (hv.norm measurableSet_Iic)).mpr hvslices
  filter_upwards [heq, hvbound] with p hp hboundp
  simpa only [hp] using hboundp

/-- The source's common speed and support bounds follow from canonical velocity,
initial `L¹ ∩ L^q` data, exact transport, and the actual RLF. No vorticity `L∞`
bound or separately assumed trajectory-speed condition is needed. -/
theorem IsInvertibleRegularLagrangianFlow.canonical_speed_displacement_support
    {q : ℝ} (hq : 2 < q) {u X Y : ℝ → ℂ → ℂ}
    (hflow : IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → ℂ → ℝ} {ω₀ : ℂ → ℝ} (htransport : ExactTransport ω ω₀ X)
    (hcanonical : Euler.IsCanonicalVelocity ω u)
    (hu : AEStronglyMeasurable (fun p : ℝ × ℂ ↦ u p.1 p.2) WeakEquation.spacetimeVolume)
    (hω₀1 : MemLp ω₀ 1 volume) (hω₀q : MemLp ω₀ (ENNReal.ofReal q) volume)
    {M R₀ : ℝ}
    (hM : (eLpNorm ω₀ 1 volume).toReal + (eLpNorm ω₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    (hsupport : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ Metric.ball 0 R₀ → ω₀ x = 0) :
    (∀ᵐ p ∂WeakEquation.spacetimeVolume, ‖u p.1 p.2‖ ≤ Euler.canonicalVelocityBoundConstant q * M) ∧
      (∀ᵐ x ∂(volume : Measure ℂ), ∀ t ∈ Icc (0 : ℝ) 1,
        ‖X t x - x‖ ≤ (Euler.canonicalVelocityBoundConstant q * M) * t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure ℂ),
        x ∉ Metric.ball 0 (R₀ + Euler.canonicalVelocityBoundConstant q * M) → ω t x = 0) := by
  have hM0 : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans hM
  have hU0 : 0 ≤ Euler.canonicalVelocityBoundConstant q * M :=
    mul_nonneg (Euler.canonicalVelocityBoundConstant_pos q).le hM0
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure ℂ),
      ‖u t x‖ ≤ Euler.canonicalVelocityBoundConstant q * M := by
    intro t ht
    have hnorm1 := Invariants.memLp_and_eLpNorm_at_every_time hflow htransport hω₀1 t ht
    have hnormq := Invariants.memLp_and_eLpNorm_at_every_time hflow htransport hω₀q t ht
    have hMt : (eLpNorm (ω t) 1 volume).toReal +
        (eLpNorm (ω t) (ENNReal.ofReal q) volume).toReal ≤ M := by
      simpa only [hnorm1.2, hnormq.2] using hM
    filter_upwards [hcanonical t ht] with x hx
    rw [hx.2]
    exact Euler.norm_canonicalVelocity_le_of_norms_le hq hnorm1.1 hnormq.1 hMt x
  have hspeed := ae_spacetime_bound_of_ae_slices hu hbound
  refine ⟨?_, hflow.displacement_of_spacetime_ae_bound hU0 hspeed,
    hflow.common_support_of_spacetime_ae_bound htransport hU0 hspeed hsupport⟩
  rwa [spacetimeVolume_eq_restrictedTime_prod]

end EulerLean.Flow

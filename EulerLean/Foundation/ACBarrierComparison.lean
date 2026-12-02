import EulerLean.Foundation.SublinearMomentGronwall
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# A genuine AC scalar barrier with an integrable coefficient

For an actual AC curve, the differential inequality is required only
where that curve is positive. Its positive part is genuinely AC by the
primary Lipschitz composition theorem. On the nonpositive region, its
actual a.e. derivative vanishes by the local-minimum theorem; on the
positive region the functions agree in a neighborhood. The proved AC
integrating-factor estimate then prevents a positive excursion.
Application to a physical support maximum must separately prove that
maximum's AC and the actual conditional differential inequality.
-/

noncomputable section
namespace EulerLean.ACBarrierComparison

open Set Filter MeasureTheory
open scoped Topology

/-- No nonnegativity or pointwise bound on g is imposed. Its genuine
L1 norm controls the positive part through the true AC Gronwall proof. -/
theorem nonpos {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : AbsolutelyContinuousOnInterval f 0 T) (hf0 : f 0 ≤ 0)
    (hg : Integrable g ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hbound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      0 < f t → deriv f t ≤ g t * f t) :
    ∀ t ∈ Icc (0 : ℝ) T, f t ≤ 0 := by
  let p := fun t : ℝ => max (f t) 0
  have hLip : LipschitzWith 1 (fun x : ℝ => max x 0) := LipschitzWith.id.max_const 0
  have hp : AbsolutelyContinuousOnInterval p 0 T :=
    IntegratedGronwall.absolutelyContinuous_comp_lipschitzOn
      (A := Set.univ) (g := fun x : ℝ => max x 0) hf hLip.lipschitzOnWith
      (fun _ _ => mem_univ _)
  have hpd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt p (deriv p t) t := by
    filter_upwards [hp.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (ht (by simpa only [uIcc_of_le hT] using Ioo_subset_Icc_self htm)).hasDerivAt
  have hderiv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      deriv p t ≤ 0 + |g t| * p t := by
    filter_upwards [hf.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      hpd, hbound, ae_restrict_mem measurableSet_Ioo] with t hft hpt hbt htm
    by_cases hpos : 0 < f t
    · have hfc := (hft (by simpa only [uIcc_of_le hT] using Ioo_subset_Icc_self htm)).continuousAt
      have heq : p =ᶠ[𝓝 t] f := by
        filter_upwards [hfc.eventually (lt_mem_nhds hpos)] with s hs
        exact max_eq_left hs.le
      rw [heq.deriv_eq, show p t = f t from max_eq_left hpos.le, zero_add]
      exact (hbt hpos).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hpos.le)
    · have hzero : p t = 0 := max_eq_right (not_lt.mp hpos)
      have hmin : IsLocalMin p t := by
        exact Eventually.of_forall fun s => by rw [hzero]; exact le_max_right _ _
      have hd0 : deriv p t = 0 := hmin.hasDerivAt_eq_zero hpt
      simp only [hd0, hzero, mul_zero, zero_add, le_refl]
  have hgabs : Integrable (fun t => |g t|) ((volume : Measure ℝ).restrict (Icc 0 T)) := by
    simpa only [Real.norm_eq_abs] using hg.norm
  have hb := SublinearMomentGronwall.linear_bound hT hp hpd
    (integrable_zero ℝ ℝ ((volume : Measure ℝ).restrict (Icc 0 T)))
    hgabs (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun t => abs_nonneg (g t)) hderiv
  have hp0 : p 0 = 0 := max_eq_right hf0
  intro t ht
  have hpt : p t ≤ 0 := by
    simpa only [hp0, Pi.zero_apply, intervalIntegral.integral_zero, add_zero, zero_mul] using hb t ht
  exact (le_max_left (f t) 0).trans hpt

/-- A natural genuine a.e. derivative may be named before the
conditional inequality is transferred to the actual derivative. -/
theorem nonpos_of_hasDerivAt {f q g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : AbsolutelyContinuousOnInterval f 0 T) (hf0 : f 0 ≤ 0)
    (hg : Integrable g ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hq : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt f (q t) t)
    (hbound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), 0 < f t → q t ≤ g t * f t) :
    ∀ t ∈ Icc (0 : ℝ) T, f t ≤ 0 := by
  apply nonpos hT hf hf0 hg
  filter_upwards [hq, hbound] with t ht hb
  rwa [ht.deriv]

end EulerLean.ACBarrierComparison

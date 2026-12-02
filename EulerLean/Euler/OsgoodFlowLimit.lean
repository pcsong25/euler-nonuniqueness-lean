import EulerLean.Euler.OsgoodFlowApproximation
import EulerLean.Euler.OsgoodFlowContinuity
import EulerLean.Euler.SmoothRegularFlow
import EulerLean.Euler.MeasurePreservingLimit

/-!
# Measure preservation from actual smooth Osgood field approximations

Actual spatial C¹ data and trace zero imply measure preservation for the
smooth approximating flows. ODE uniqueness first identifies those flows
with the selected Osgood maps. Uniform convergence of the fields with one
common speed and Osgood modulus gives genuine convergence of both map
directions. Fatou, outer regularity, and the proved pointwise inverse
identities then imply measure preservation of the limit field's constructed
maps and the full invertible RLF predicate.

The constants are fixed before the approximation index. No flow-limit or
measure-preservation oracle is assumed. This is a fixed-bounded-field result,
not the across-cutoff inverse compactness of Section6.1 or Euler existence.
-/

noncomputable section

namespace EulerLean.Euler.OsgoodFlowLimit

open Set Filter MeasureTheory PDE.Analysis.ODE
open scoped NNReal Topology

def forward (F : ℝ → Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  Osgood.twoTimeFlow F t 0 x

def inverse (F : ℝ → Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  Osgood.twoTimeFlow F 0 t x

/-- Genuine Lipschitz ODE uniqueness identifies the selected Osgood map
with the actual smooth flow. The latter need not have a globally C¹ time
extension outside the physical interval. -/
theorem twoTimeFlow_eq_flowOn {F : ℝ → Plane → Plane}
    {DF : ℝ → Plane → Plane →L[ℝ] Plane} {K : ℝ≥0} {U A C : ℝ}
    (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 2 * U ≤ A)
    (hF : IsC1FieldOn F DF 0 1 K)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖F t x‖ ≤ U)
    (hmod : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
      ‖F t x - F t y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    Osgood.twoTimeFlow F t s x = flowOn F 0 1 t s x := by
  exact hF.isLipschitzFieldOn.eq_flowOn_of_hasDerivWithinAt subset_rfl hs
    (Osgood.twoTimeFlow_diag hU hA hC hrange hF.continuousOn hspeed hmod hs x)
    (fun r hr => (Osgood.twoTimeFlow_hasDerivAt hU hA hC hrange
      hF.continuousOn hspeed hmod hs hr x).hasDerivWithinAt) t ht

/-- The actual selected smooth maps preserve Lebesgue measure in both
physical time orders, by the proved variational and Jacobian construction. -/
theorem measurePreserving_twoTimeFlow_of_isC1FieldOn {F : ℝ → Plane → Plane}
    {DF : ℝ → Plane → Plane →L[ℝ] Plane} {K : ℝ≥0} {U A C : ℝ}
    (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 2 * U ≤ A)
    (hF : IsC1FieldOn F DF 0 1 K)
    (htrace : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, LinearMap.trace ℝ Plane (DF t x).toLinearMap = 0)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖F t x‖ ≤ U)
    (hmod : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
      ‖F t x - F t y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    MeasurePreserving (Osgood.twoTimeFlow F t s) volume volume := by
  have heq : Osgood.twoTimeFlow F t s = flowOn F 0 1 t s :=
    funext (twoTimeFlow_eq_flowOn hU hA hC hrange hF hspeed hmod hs ht)
  rw [heq]
  exact SmoothFlowMeasure.measurePreserving_flowOn hF htrace ht hs

section Limit

variable {F : ℝ → Plane → Plane} {Fn : ℕ → ℝ → Plane → Plane}
  {DFn : ℕ → ℝ → Plane → Plane →L[ℝ] Plane} {Kn : ℕ → ℝ≥0} {U A C : ℝ}
  (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C) (hrange : 1 + 2 * U ≤ A)
  (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ univ))
  (hSmooth : ∀ n, IsC1FieldOn (Fn n) (DFn n) 0 1 (Kn n))
  (htrace : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
    LinearMap.trace ℝ Plane (DFn n t x).toLinearMap = 0)
  (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖F t x‖ ≤ U)
  (hspeedn : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖Fn n t x‖ ≤ U)
  (hmod : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
    ‖F t x - F t y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖)
  (hmodn : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ A →
    ‖Fn n t x - Fn n t y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖)
  (hconv : TendstoUniformlyOn (fun n (p : ℝ × Plane) => Fn n p.1 p.2)
    (Function.uncurry F) atTop (Icc (0 : ℝ) 1 ×ˢ univ))

include hU hA hC hrange hF hSmooth hspeed hspeedn hmod hmodn hconv

/-- Uniform map convergence in both time parameters and on the whole plane
is derived from the actual uniform field approximation. -/
theorem tendstoUniformlyOn_twoTimeFlow :
    TendstoUniformlyOn (fun n (p : ℝ × ℝ × Plane) => Osgood.twoTimeFlow (Fn n) p.1 p.2.1 p.2.2)
      (fun p => Osgood.twoTimeFlow F p.1 p.2.1 p.2.2) atTop
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
  Osgood.tendstoUniformlyOn_twoTimeFlow_fields hU hA hC hrange hF
    (fun n => (hSmooth n).continuousOn) hspeed hspeedn hmod hmodn hconv

include htrace

/-- Genuine smooth MP approximations and their true inverse limits give
measure preservation for every physical pair of times of the limit field. -/
theorem measurePreserving_twoTimeFlow {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    MeasurePreserving (Osgood.twoTimeFlow F t s) volume volume := by
  have hbasic : 2 * U ≤ A := by linarith
  have hj := Osgood.continuous_twoTimeFlow hU hA hC hrange hF hspeed hmod
  have hm {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      Measurable (Osgood.twoTimeFlow F t s) :=
    (hj.comp (show Continuous (fun x : Plane =>
      ((⟨t, ht⟩ : Icc (0 : ℝ) 1), (⟨s, hs⟩ : Icc (0 : ℝ) 1), x)) by fun_prop)).measurable
  have hmaps := tendstoUniformlyOn_twoTimeFlow hU hA hC hrange hF hSmooth
    hspeed hspeedn hmod hmodn hconv
  apply MeasurePreservingLimit.measurePreserving_of_ae_tendsto_inverse (hm hs ht) (hm ht hs)
    (fun n => measurePreserving_twoTimeFlow_of_isC1FieldOn hU hA hC hbasic
      (hSmooth n) (htrace n) (hspeedn n) (hmodn n) hs ht)
    (fun n => measurePreserving_twoTimeFlow_of_isC1FieldOn hU hA hC hbasic
      (hSmooth n) (htrace n) (hspeedn n) (hmodn n) ht hs)
    (Eventually.of_forall fun x => hmaps.tendsto_at (x := (t, s, x)) ⟨ht, hs, mem_univ x⟩)
    (Eventually.of_forall fun x => hmaps.tendsto_at (x := (s, t, x)) ⟨hs, ht, mem_univ x⟩)
  exact fun x => (Osgood.twoTimeFlow_inverse hU hA hC hbasic hF hspeed hmod hs ht x).2

theorem inverse_at {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Flow.IsAEMeasurePreservingInverse (forward F t) (inverse F t) := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hbasic : 2 * U ≤ A := by linarith
  refine ⟨measurePreserving_twoTimeFlow hU hA hC hrange hF hSmooth htrace
    hspeed hspeedn hmod hmodn hconv hz ht,
    (measurePreserving_twoTimeFlow hU hA hC hrange hF hSmooth htrace
      hspeed hspeedn hmod hmodn hconv ht hz).measurable,
    Eventually.of_forall ?_, Eventually.of_forall ?_⟩
  · exact fun x => (Osgood.twoTimeFlow_inverse hU hA hC hbasic hF hspeed hmod hz ht x).1
  · exact fun x => (Osgood.twoTimeFlow_inverse hU hA hC hbasic hF hspeed hmod hz ht x).2

/-- The limit field's constructed trajectories provide the full invertible
RLF. Every label is good; AC, initial identity and the actual ODE are proved
from the Osgood construction, while MP is the genuine two-direction limit. -/
theorem isInvertibleRegularLagrangianFlow :
    Flow.IsInvertibleRegularLagrangianFlow F (forward F) (inverse F) := by
  have hbasic : 2 * U ≤ A := by linarith
  refine ⟨(Osgood.continuous_forward_inverse hU hA hC hrange hF hspeed hmod).1.measurable,
    fun t ht => inverse_at hU hA hC hrange hF hSmooth htrace hspeed hspeedn hmod hmodn hconv ht,
    Eventually.of_forall ?_⟩
  intro x
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hc := Osgood.twoTimeFlow_contDiff hU hA hC hbasic hF hspeed hmod hz x
  refine ⟨hc.contDiffOn.absolutelyContinuousOnInterval,
    Osgood.twoTimeFlow_diag hU hA hC hbasic hF hspeed hmod hz x, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact Osgood.twoTimeFlow_hasDerivAt hU hA hC hbasic hF hspeed hmod hz ⟨ht.1.le, ht.2.le⟩ x

end Limit

end EulerLean.Euler.OsgoodFlowLimit

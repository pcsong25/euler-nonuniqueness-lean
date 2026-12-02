import EulerLean.Euler.RegularizedLagrangianField
import EulerLean.Euler.Flow
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Compact labels and actual Eulerian transported densities

The label space is the actual closed ball, with the comap of planar
Lebesgue measure under inclusion, the restricted initial density, and the
inclusion initial configuration. A genuinely invertible measure-preserving
whole-plane flow transports the same initial representative. Agreement of a
compact-label configuration with the flow is an explicit bridge hypothesis.
Actual integrability and change of variables identify its weighted label
integrals, and in particular its bounded-kernel velocity, with the Eulerian
transported density. Neither label agreement nor nonlinear Euler existence
is assumed as a conclusion of these definitions.
-/

noncomputable section

namespace EulerLean.Euler.CompactLabelTransport

open Set Filter MeasureTheory
open scoped NNReal Convolution Topology

abbrev Labels (R : ℝ) := {x : Plane // x ∈ Metric.closedBall (0 : Plane) R}

instance compactSpaceLabels (R : ℝ) : CompactSpace (Labels R) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Plane) R)

def labelMeasure (R : ℝ) : Measure (Labels R) :=
  (volume : Measure Plane).comap Subtype.val

instance finiteLabelMeasure (R : ℝ) : IsFiniteMeasure (labelMeasure R) where
  measure_univ_lt_top := by
    change (Measure.comap (Subtype.val : Labels R → Plane) volume) univ < ⊤
    rw [comap_subtype_coe_apply measurableSet_closedBall, image_univ, Subtype.range_val]
    exact measure_closedBall_lt_top

def weight (R : ℝ) (a₀ : Plane → ℝ) (c : Labels R) : ℝ := a₀ c

def initialConfiguration (R : ℝ) : C(Labels R, Plane) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def transported (a₀ : Plane → ℝ) (G : ℝ → Plane → Plane) (t : ℝ) (x : Plane) : ℝ :=
  a₀ (G t x)

theorem initialConfiguration_apply (R : ℝ) (c : Labels R) :
    initialConfiguration R c = (c : Plane) := rfl

theorem measurePreserving_inclusion (R : ℝ) :
    MeasurePreserving (Subtype.val : Labels R → Plane) (labelMeasure R)
      ((volume : Measure Plane).restrict (Metric.closedBall (0 : Plane) R)) :=
  measurePreserving_subtype_coe measurableSet_closedBall

theorem integrable_weight {R : ℝ} {a₀ : Plane → ℝ} (ha₀ : Integrable a₀ volume) :
    Integrable (weight R a₀) (labelMeasure R) :=
  (measurePreserving_inclusion R).integrable_comp_of_integrable ha₀.integrableOn

/-- Compact support supplies one honest positive ball radius. There is no
regularity hypothesis on the initial density in this geometric statement. -/
theorem exists_positive_support_radius {a₀ : Plane → ℝ} (hc : HasCompactSupport a₀) :
    ∃ R > 0, ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) R → a₀ x = 0 := by
  obtain ⟨R, hR, hbound⟩ := hc.isCompact.isBounded.exists_pos_norm_le
  refine ⟨R, hR, fun x hx => ?_⟩
  by_contra hne
  have hxs : x ∈ tsupport a₀ := subset_tsupport a₀ hne
  exact hx (by simpa only [Metric.mem_closedBall, dist_zero_right] using hbound x hxs)

/-- The actual label L¹ mass is the whole-plane initial L¹ mass whenever
the initial representative vanishes a.e. off the ball. -/
theorem integral_norm_weight_eq {R : ℝ} {a₀ : Plane → ℝ}
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → a₀ x = 0) :
    (∫ c : Labels R, ‖weight R a₀ c‖ ∂labelMeasure R) = ∫ x : Plane, ‖a₀ x‖ := by
  rw [show (∫ c : Labels R, ‖weight R a₀ c‖ ∂labelMeasure R) =
      ∫ x in Metric.closedBall (0 : Plane) R, ‖a₀ x‖ from
    integral_subtype_comap measurableSet_closedBall (fun x : Plane => ‖a₀ x‖)]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [hsupport] with x hx hnot
  rw [hx hnot, norm_zero]

theorem transported_forward_eq {a₀ : Plane → ℝ} {F G : ℝ → Plane → Plane} {t : ℝ}
    (hleft : Function.LeftInverse (G t) (F t)) (x : Plane) :
    transported a₀ G t (F t x) = a₀ x := by
  exact congrArg a₀ (hleft x)

/-- The actual a.e.-inverse interface gives exact all-time Lagrangian
transport of this same representative, allowing per-time inverse null sets. -/
theorem exactTransport {a₀ : Plane → ℝ} {F G : ℝ → Plane → Plane}
    (hinverse : ∀ t ∈ Icc (0 : ℝ) 1, Flow.IsAEMeasurePreservingInverse (F t) (G t)) :
    Flow.ExactTransport (transported a₀ G) a₀ F := by
  apply (Flow.exactTransport_iff_eulerian hinverse).mpr
  exact fun _ _ => Eventually.of_forall fun _ => rfl

theorem transported_initial {a₀ : Plane → ℝ} {G : ℝ → Plane → Plane}
    (hG₀ : ∀ x, G 0 x = x) : transported a₀ G 0 = a₀ :=
  funext fun x => congrArg a₀ (hG₀ x)

theorem integrable_transported {a₀ : Plane → ℝ} {G : ℝ → Plane → Plane} {t : ℝ}
    (ha₀ : Integrable a₀ volume) (hG : MeasurePreserving (G t) volume volume) :
    Integrable (transported a₀ G t) volume :=
  hG.integrable_comp_of_integrable ha₀

section WeightedIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/- Completeness is deliberately retained in the theorem's scope to require
genuine Bochner integrals in E, although the change-of-variables equality
alone remains valid for mathlib's totalized integral in an incomplete space. -/
set_option linter.unusedSectionVars false in
/-- Actual integrability on both sides precedes the weighted label/Eulerian
change of variables. Only an a.e. left-inverse identity is needed here. -/
theorem weighted_integral_identity
    {R : ℝ} {a₀ : Plane → ℝ} {F G : Plane → Plane} {X : C(Labels R, Plane)}
    {g : Plane → E} {B : ℝ}
    (ha₀ : Integrable a₀ volume)
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → a₀ x = 0)
    (hF : MeasurePreserving F volume volume) (hG : MeasurePreserving G volume volume)
    (hleft : ∀ᵐ x ∂(volume : Measure Plane), G (F x) = x)
    (hX : ∀ c : Labels R, X c = F c)
    (hg : AEStronglyMeasurable g volume) (hB : ∀ x, ‖g x‖ ≤ B) :
    Integrable (fun c : Labels R => weight R a₀ c • g (X c)) (labelMeasure R) ∧
      Integrable (fun x : Plane => a₀ (G x) • g x) volume ∧
      (∫ c : Labels R, weight R a₀ c • g (X c) ∂labelMeasure R) =
        ∫ x : Plane, a₀ (G x) • g x := by
  have hlabelWhole : Integrable (fun y : Plane => a₀ y • g (F y)) volume :=
    ha₀.smul_bdd B (hg.comp_measurePreserving hF) (Eventually.of_forall fun y => hB (F y))
  have hlabel : Integrable (fun c : Labels R => weight R a₀ c • g (X c)) (labelMeasure R) := by
    have h := (measurePreserving_inclusion R).integrable_comp_of_integrable hlabelWhole.integrableOn
    apply h.congr
    exact Eventually.of_forall fun c => by simp only [Function.comp_def, weight, hX c]
  have hEulerian : Integrable (fun x : Plane => a₀ (G x) • g x) volume :=
    (hG.integrable_comp_of_integrable ha₀).smul_bdd B hg (Eventually.of_forall hB)
  refine ⟨hlabel, hEulerian, ?_⟩
  have hmap : AEStronglyMeasurable (fun x : Plane => a₀ (G x) • g x) (Measure.map F volume) := by
    rw [hF.map_eq]
    exact hEulerian.aestronglyMeasurable
  have hchange := integral_map hF.measurable.aemeasurable hmap
  rw [hF.map_eq] at hchange
  calc
    (∫ c : Labels R, weight R a₀ c • g (X c) ∂labelMeasure R) =
        ∫ c : Labels R, a₀ c • g (F c) ∂labelMeasure R := by
      apply integral_congr_ae
      exact Eventually.of_forall fun c => by simp only [weight, hX c]
    _ = ∫ y in Metric.closedBall (0 : Plane) R, a₀ y • g (F y) :=
      integral_subtype_comap (μ := (volume : Measure Plane)) measurableSet_closedBall
        (fun y : Plane => a₀ y • g (F y))
    _ = ∫ y : Plane, a₀ y • g (F y) := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hsupport] with y hy hnot
      rw [hy hnot, zero_smul]
    _ = ∫ y : Plane, a₀ (G (F y)) • g (F y) := by
      apply integral_congr_ae
      filter_upwards [hleft] with y hy
      rw [hy]
    _ = ∫ x : Plane, a₀ (G x) • g x := hchange.symm

end WeightedIntegral

/-- For an actual bounded Lipschitz kernel, the label-generated velocity is
the genuine Eulerian convolution of the actual transported density. -/
theorem velocity_eq_integral
    {R : ℝ} {a₀ : Plane → ℝ} {F G : ℝ → Plane → Plane} {X : ℝ → C(Labels R, Plane)}
    {k : Plane → Plane} {L : ℝ≥0} {B t : ℝ}
    (ha₀ : Integrable a₀ volume)
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → a₀ x = 0)
    (hF : MeasurePreserving (F t) volume volume) (hG : MeasurePreserving (G t) volume volume)
    (hleft : ∀ᵐ x ∂(volume : Measure Plane), G t (F t x) = x)
    (hX : ∀ c : Labels R, X t c = F t c)
    (hk : LipschitzWith L k) (hB : ∀ z, ‖k z‖ ≤ B) (x : Plane) :
    Integrable (fun z : Plane => transported a₀ G t z • k (x - z)) volume ∧
      RegularizedLagrangianField.velocityAt k (weight R a₀) (labelMeasure R) (X t) x =
        ∫ z : Plane, transported a₀ G t z • k (x - z) := by
  have h := weighted_integral_identity ha₀ hsupport hF hG hleft hX
    ((hk.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun z => hB (x - z))
  exact ⟨h.2.1, h.2.2⟩

theorem velocity_eq_convolution
    {R : ℝ} {a₀ : Plane → ℝ} {F G : ℝ → Plane → Plane} {X : ℝ → C(Labels R, Plane)}
    {k : Plane → Plane} {L : ℝ≥0} {B t : ℝ}
    (ha₀ : Integrable a₀ volume)
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → a₀ x = 0)
    (hF : MeasurePreserving (F t) volume volume) (hG : MeasurePreserving (G t) volume volume)
    (hleft : ∀ᵐ x ∂(volume : Measure Plane), G t (F t x) = x)
    (hX : ∀ c : Labels R, X t c = F t c)
    (hk : LipschitzWith L k) (hB : ∀ z, ‖k z‖ ≤ B) (x : Plane) :
    RegularizedLagrangianField.velocityAt k (weight R a₀) (labelMeasure R) (X t) x =
      ((transported a₀ G t) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k) x :=
  (velocity_eq_integral ha₀ hsupport hF hG hleft hX hk hB x).2

/-- The same identity with the kernel written first; the flipped bilinear
map is precisely real scalar multiplication with its arguments reversed. -/
theorem velocity_eq_kernel_convolution
    {R : ℝ} {a₀ : Plane → ℝ} {F G : ℝ → Plane → Plane} {X : ℝ → C(Labels R, Plane)}
    {k : Plane → Plane} {L : ℝ≥0} {B t : ℝ}
    (ha₀ : Integrable a₀ volume)
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → a₀ x = 0)
    (hF : MeasurePreserving (F t) volume volume) (hG : MeasurePreserving (G t) volume volume)
    (hleft : ∀ᵐ x ∂(volume : Measure Plane), G t (F t x) = x)
    (hX : ∀ c : Labels R, X t c = F t c)
    (hk : LipschitzWith L k) (hB : ∀ z, ‖k z‖ ≤ B) (x : Plane) :
    RegularizedLagrangianField.velocityAt k (weight R a₀) (labelMeasure R) (X t) x =
      (k ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).flip, volume]
        (transported a₀ G t)) x := by
  rw [convolution_flip]
  exact velocity_eq_convolution ha₀ hsupport hF hG hleft hX hk hB x

/-- Apply the bridge to an actual regular flow at every physical time.
Label agreement stays explicit; all inverse and measure conditions follow
from that actual flow, without a common all-time inverse null-set assumption. -/
theorem velocity_eq_convolution_of_regularFlow
    {R : ℝ} {a₀ : Plane → ℝ} {u F G : ℝ → Plane → Plane} {X : ℝ → C(Labels R, Plane)}
    {k : Plane → Plane} {L : ℝ≥0} {B : ℝ}
    (ha₀ : Integrable a₀ volume)
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → a₀ x = 0)
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u F G)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : Labels R, X t c = F t c)
    (hk : LipschitzWith L k) (hB : ∀ z, ‖k z‖ ≤ B) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane,
      Integrable (fun z : Plane => transported a₀ G t z • k (x - z)) volume ∧
        RegularizedLagrangianField.velocityAt k (weight R a₀) (labelMeasure R) (X t) x =
          ((transported a₀ G t) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k) x := by
  intro t ht x
  have hi := hflow.inverse_at t ht
  exact velocity_eq_integral ha₀ hsupport hi.measurePreserving hi.inverse_measurePreserving
    hi.left_inverse_ae (hX t ht) hk hB x

end EulerLean.Euler.CompactLabelTransport

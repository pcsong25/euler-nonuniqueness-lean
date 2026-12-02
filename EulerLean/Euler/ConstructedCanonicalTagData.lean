import EulerLean.Euler.BoundedEulerSupport
import EulerLean.Euler.RegularFlowStrongTransport
import EulerLean.Patch.SourceInitialRearrangement

/-!
# Unsigned tags on one fixed constructed canonical flow

The factory family is fixed before the initial tag is supplied. The tag is
literally its initial representative composed with the SAME actual inverse.
The factory's pointwise inverse displacement gives an essential carrier;
compact representatives are explicit indicators and are not substituted
pointwise for the original density. No additional maps, tag transport,
current norm, PDE gluing, endpoint derivative or smoothness is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.ConstructedCanonicalTagData
open Set Filter MeasureTheory CompactLabelTransport
open scoped ENNReal Topology

variable {Ω₀ : Plane → ℝ} (hΩ₁ : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
  {R : ℝ} (hsΩ : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) R → Ω₀ x = 0)
  {X : ℕ → ℝ → C(Labels R, Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion Ω₀ hΩ₁ n R (X n))

include hΩ₁ hΩTop hsΩ hX

/-- The SAME actual maps are a canonical RLF, using the proved closed-time
pointwise field identity before transferring their genuine trajectory jets. -/
theorem canonicalFlow :
    Flow.IsInvertibleRegularLagrangianFlowOn 1
      (fun t => canonicalVelocity (BoundedEulerTransport.vorticity Ω₀ R X t))
      (BoundedEulerFlow.forward Ω₀ R X) (BoundedEulerFlow.inverse Ω₀ R X) := by
  have h := (BoundedEulerFlow.flow_properties hΩ₁ hΩTop hsΩ hX).regularFlow.on_unit
  refine ⟨h.measurable,h.inverse_at,?_⟩
  filter_upwards [h.trajectories] with x hx
  refine ⟨hx.1,hx.2.1,?_⟩
  filter_upwards [hx.2.2,ae_restrict_mem measurableSet_Ioo] with t ht hti
  rwa [BoundedEulerTransport.field_eq_canonicalVelocity hΩ₁ hΩTop hsΩ hX t
    ⟨hti.1.le,hti.2.le⟩] at ht

/-- Initial tag data produce actual transport, joint measurability, finite
conserved norms, a common essential carrier and explicit compact endpoint
representatives. The total density is the original fixed factory density. -/
theorem properties {μ₀ : Plane → ℝ} (hμ₁ : MemLp μ₀ 1 volume)
    (hμTop : MemLp μ₀ ⊤ volume) (hcμ : HasCompactSupport μ₀) :
    let Ω := BoundedEulerTransport.vorticity Ω₀ R X
    let μ := transported μ₀ (BoundedEulerFlow.inverse Ω₀ R X)
    Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t => canonicalVelocity (Ω t))
      (BoundedEulerFlow.forward Ω₀ R X) (BoundedEulerFlow.inverse Ω₀ R X) ∧
    Flow.ExactTransportOn 1 Ω Ω₀ (BoundedEulerFlow.forward Ω₀ R X) ∧ Ω 0 = Ω₀ ∧
    AEStronglyMeasurable (Function.uncurry Ω)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)) ∧
    Flow.ExactTransportOn 1 μ μ₀ (BoundedEulerFlow.forward Ω₀ R X) ∧ μ 0 = μ₀ ∧
    AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, MemLp (μ t) 1 volume ∧
      eLpNorm (μ t) 1 volume = eLpNorm μ₀ 1 volume ∧ MemLp (μ t) ⊤ volume ∧
      eLpNorm (μ t) ⊤ volume = eLpNorm μ₀ ⊤ volume) ∧
    ∃ Rt > 0, (∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (0 : Plane) Rt → μ t x = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        let f := Patch.SourceInitialRearrangement.compactRepresentative
          (Metric.closedBall (0 : Plane) Rt) (μ t)
        f =ᵐ[volume] μ t ∧ MemLp f 1 volume ∧ MemLp f ⊤ volume ∧ HasCompactSupport f := by
  let Ω := BoundedEulerTransport.vorticity Ω₀ R X
  let μ := transported μ₀ (BoundedEulerFlow.inverse Ω₀ R X)
  have hf := BoundedEulerFlow.flow_properties hΩ₁ hΩTop hsΩ hX
  have hRLF := canonicalFlow hΩ₁ hΩTop hsΩ hX
  have htr : Flow.ExactTransportOn 1 μ μ₀ (BoundedEulerFlow.forward Ω₀ R X) :=
    CompactLabelTransport.exactTransport hf.regularFlow.inverse_at
  have hASM : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)) := by
    have hh := BoundedEulerTransport.aestronglyMeasurable_inverse_composition
      hf.regularFlow hf.inverse_continuous hμ₁.aestronglyMeasurable
    rwa [Flow.spacetimeVolume_eq_restrictedTime_prod,
      Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hΩASM : AEStronglyMeasurable (Function.uncurry Ω)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)) := by
    have hh := BoundedEulerTransport.vorticity_measurable hΩ₁ hΩTop hsΩ hX
    rwa [Flow.spacetimeVolume_eq_restrictedTime_prod,
      Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hN (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hRLF htr hμ₁ t ht
  have hNT (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hRLF htr hμTop t ht
  refine ⟨hRLF,BoundedEulerTransport.exactTransport hΩ₁ hΩTop hsΩ hX,
    BoundedEulerTransport.initial_vorticity hΩ₁ hΩTop hsΩ hX,hΩASM,htr,
    transported_initial hf.inverse_initial,hASM,
    fun t ht => ⟨(hN t ht).1,(hN t ht).2,(hNT t ht).1,(hNT t ht).2⟩,?_⟩
  obtain ⟨Rμ,hRμ,hsμ⟩ := exists_positive_support_radius hcμ
  let U := (2 * Real.pi + 1) * RegularizedEuler.initialNorm Ω₀
  have hU : 0 ≤ U := mul_nonneg (by positivity) (RegularizedEuler.initialNorm_nonneg Ω₀)
  let Rt := max Rμ 0 + U
  have hRt : 0 < Rt := lt_of_lt_of_le hRμ (le_add_of_nonneg_right hU |>.trans'
    (le_max_left Rμ 0))
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) Rt → μ t x = 0 :=
    BoundedEulerSupport.ae_zero_outside_inverse_composition (w₀ := μ₀)
      (G := BoundedEulerFlow.inverse Ω₀ R X t) hsμ
      (Eventually.of_forall (hf.inverse_displacement t ht))
  refine ⟨Rt,hRt,hs,fun t ht => ?_⟩
  have he := Patch.SourceInitialRearrangement.compactRepresentative_ae_eq (hs t ht)
  exact ⟨he,(memLp_congr_ae he).mpr (hN t ht).1,
    (memLp_congr_ae he).mpr (hNT t ht).1,
    Patch.SourceInitialRearrangement.hasCompactSupport_compactRepresentative
      (isCompact_closedBall (0 : Plane) Rt) (μ t)⟩

end EulerLean.Euler.ConstructedCanonicalTagData

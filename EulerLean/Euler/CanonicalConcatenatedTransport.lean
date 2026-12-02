import EulerLean.Euler.ConcatenatedIntervalFlow
import EulerLean.Euler.CanonicalVelocity

/-!
# Actual canonical and jointly measurable concatenated transport

The canonical identity is literal functional congruence in a time-only
if-case, not unguarded integral additivity. The actual maps are unchanged
from ConcatenatedIntervalFlow. Joint density AE measurability uses genuine
ZERO extensions and actual time-translation PRODUCT MP; density is never
clamped. The right zero extension excludes time zero, retaining the exact
left endpoint representative at the joining time.

Original canonical RLFs/transports and independent AE endpoint-data joins
produce the new canonical RLF, total and unsigned tag transport and joint
measurability. No weak momentum, larger factory, negative anchor, endpoint
jet, smoothness or temporal infinity is assumed or concluded.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.CanonicalConcatenatedTransport
open Set Filter MeasureTheory
open Flow.ConcatenatedIntervalFlow
open scoped Topology

theorem canonicalVelocity_density (A : ℝ) (Ω₁ Ω₂ : ℝ → Plane → ℝ) (t : ℝ) (x : Plane) :
    canonicalVelocity (density A Ω₁ Ω₂ t) x=
      velocity A (fun s => canonicalVelocity (Ω₁ s)) (fun s => canonicalVelocity (Ω₂ s)) t x := by
  by_cases ht : t ≤ A
  · have he : density A Ω₁ Ω₂ t=Ω₁ t := by funext y; exact if_pos ht
    rw [he]
    exact (if_pos ht).symm
  · have he : density A Ω₁ Ω₂ t=Ω₂ (t-A) := by funext y; exact if_neg ht
    rw [he]
    exact (if_neg ht).symm

/-- Both actual zero extensions are globally AE measurable before actual
product time translation. Their sum equals the original density on its slab. -/
theorem aestronglyMeasurable_density {A B : ℝ} {μ₁ μ₂ : ℝ → Plane → ℝ}
    (h₁ : AEStronglyMeasurable (Function.uncurry μ₁)
      (((volume : Measure ℝ).restrict (Icc 0 A)).prod (volume : Measure Plane)))
    (h₂ : AEStronglyMeasurable (Function.uncurry μ₂)
      (((volume : Measure ℝ).restrict (Icc 0 B)).prod (volume : Measure Plane))) :
    AEStronglyMeasurable (Function.uncurry (density A μ₁ μ₂))
      (((volume : Measure ℝ).restrict (Icc 0 (A+B))).prod (volume : Measure Plane)) := by
  classical
  let F₁ : ℝ × Plane → ℝ := (Icc (0 : ℝ) A ×ˢ univ).indicator (Function.uncurry μ₁)
  let F₂ : ℝ × Plane → ℝ := (Ioc (0 : ℝ) B ×ˢ univ).indicator (Function.uncurry μ₂)
  have hLeft : AEStronglyMeasurable F₁ ((volume : Measure ℝ).prod (volume : Measure Plane)) := by
    apply (aestronglyMeasurable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)).mpr
    simpa only [←Measure.prod_restrict,Measure.restrict_univ] using h₁
  have hRight : AEStronglyMeasurable F₂ ((volume : Measure ℝ).prod (volume : Measure Plane)) := by
    apply (aestronglyMeasurable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ)).mpr
    have hh := h₂.mono_measure (Measure.prod_mono
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl)
    simpa only [←Measure.prod_restrict,Measure.restrict_univ] using hh
  have hShift : AEStronglyMeasurable (fun p : ℝ × Plane => F₂ (p.1-A,p.2))
      ((volume : Measure ℝ).prod (volume : Measure Plane)) := by
    have he : Prod.map (fun t : ℝ => t+(-A)) (id : Plane → Plane)=
        (fun p : ℝ × Plane => (p.1-A,p.2)) := by funext p; rfl
    have hMP : MeasurePreserving (fun p : ℝ × Plane => (p.1-A,p.2))
        ((volume : Measure ℝ).prod (volume : Measure Plane))
        ((volume : Measure ℝ).prod (volume : Measure Plane)) := by
      rw [←he]
      exact (measurePreserving_add_right (volume : Measure ℝ) (-A)).prod (MeasurePreserving.id volume)
    exact hRight.comp_quasiMeasurePreserving hMP.quasiMeasurePreserving
  have hSum : AEStronglyMeasurable (fun p : ℝ × Plane => F₁ p+F₂ (p.1-A,p.2))
      (((volume : Measure ℝ).prod (volume : Measure Plane)).restrict (Icc 0 (A+B) ×ˢ univ)) :=
    (hLeft.add hShift).restrict
  have hEq : (fun p : ℝ × Plane => F₁ p+F₂ (p.1-A,p.2)) =ᵐ[
      ((volume : Measure ℝ).prod (volume : Measure Plane)).restrict (Icc 0 (A+B) ×ˢ univ)]
      Function.uncurry (density A μ₁ μ₂) := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
    by_cases ht : p.1 ≤ A
    · have hL : p ∈ Icc (0 : ℝ) A ×ˢ (univ : Set Plane) := ⟨⟨hp.1.1,ht⟩,mem_univ _⟩
      have hR : (p.1-A,p.2) ∉ Ioc (0 : ℝ) B ×ˢ (univ : Set Plane) := by
        intro hn
        linarith only [hn.1.1,ht]
      simp only [F₁,F₂,indicator_of_mem hL,indicator_of_notMem hR,Function.uncurry,
        density,if_pos ht,add_zero]
    · have hL : p ∉ Icc (0 : ℝ) A ×ˢ (univ : Set Plane) := fun hn => ht hn.1.2
      have hR : (p.1-A,p.2) ∈ Ioc (0 : ℝ) B ×ˢ (univ : Set Plane) :=
        ⟨⟨by linarith only [ht],by linarith only [hp.1.2]⟩,mem_univ _⟩
      simp only [F₁,F₂,indicator_of_notMem hL,indicator_of_mem hR,Function.uncurry,
        density,if_neg ht,zero_add]
  simpa only [←Measure.prod_restrict,Measure.restrict_univ] using hSum.congr hEq

theorem regularFlow {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {Ω₁ Ω₂ : ℝ → Plane → ℝ} {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (h₁ : Flow.IsInvertibleRegularLagrangianFlowOn A (fun t => canonicalVelocity (Ω₁ t)) X₁ Y₁)
    (h₂ : Flow.IsInvertibleRegularLagrangianFlowOn B (fun t => canonicalVelocity (Ω₂ t)) X₂ Y₂) :
    Flow.IsInvertibleRegularLagrangianFlowOn (A+B) (fun t => canonicalVelocity (density A Ω₁ Ω₂ t))
      (forward A X₁ X₂) (inverse A Y₁ Y₂) := by
  have h := Flow.ConcatenatedIntervalFlow.regularFlow hA hB h₁ h₂
  refine ⟨h.measurable,h.inverse_at,?_⟩
  filter_upwards [h.trajectories] with x hx
  refine ⟨hx.1,hx.2.1,?_⟩
  exact hx.2.2.mono (fun t ht => by rwa [←canonicalVelocity_density A Ω₁ Ω₂ t] at ht)

/-- Actual original histories and independent AE total/tag trace joins
give the canonical concatenated history, with SAME original maps/data. -/
theorem properties {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {Ω₁ Ω₂ μ₁ μ₂ : ℝ → Plane → ℝ} {Ω₀ Ω₂₀ μ₀ μ₂₀ : Plane → ℝ}
    {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (h₁ : Flow.IsInvertibleRegularLagrangianFlowOn A (fun t => canonicalVelocity (Ω₁ t)) X₁ Y₁)
    (h₂ : Flow.IsInvertibleRegularLagrangianFlowOn B (fun t => canonicalVelocity (Ω₂ t)) X₂ Y₂)
    (hΩ₁ : Flow.ExactTransportOn A Ω₁ Ω₀ X₁) (hΩ₂ : Flow.ExactTransportOn B Ω₂ Ω₂₀ X₂)
    (hμ₁ : Flow.ExactTransportOn A μ₁ μ₀ X₁) (hμ₂ : Flow.ExactTransportOn B μ₂ μ₂₀ X₂)
    (hΩJoin : Ω₂₀ =ᵐ[volume] Ω₁ A) (hμJoin : μ₂₀ =ᵐ[volume] μ₁ A)
    (hΩ₁ASM : AEStronglyMeasurable (Function.uncurry Ω₁)
      (((volume : Measure ℝ).restrict (Icc 0 A)).prod (volume : Measure Plane)))
    (hΩ₂ASM : AEStronglyMeasurable (Function.uncurry Ω₂)
      (((volume : Measure ℝ).restrict (Icc 0 B)).prod (volume : Measure Plane)))
    (hμ₁ASM : AEStronglyMeasurable (Function.uncurry μ₁)
      (((volume : Measure ℝ).restrict (Icc 0 A)).prod (volume : Measure Plane)))
    (hμ₂ASM : AEStronglyMeasurable (Function.uncurry μ₂)
      (((volume : Measure ℝ).restrict (Icc 0 B)).prod (volume : Measure Plane))) :
    Flow.IsInvertibleRegularLagrangianFlowOn (A+B) (fun t => canonicalVelocity (density A Ω₁ Ω₂ t))
      (forward A X₁ X₂) (inverse A Y₁ Y₂) ∧
    Flow.ExactTransportOn (A+B) (density A Ω₁ Ω₂) Ω₀ (forward A X₁ X₂) ∧
    Flow.ExactTransportOn (A+B) (density A μ₁ μ₂) μ₀ (forward A X₁ X₂) ∧
    AEStronglyMeasurable (Function.uncurry (density A Ω₁ Ω₂))
      (((volume : Measure ℝ).restrict (Icc 0 (A+B))).prod (volume : Measure Plane)) ∧
    AEStronglyMeasurable (Function.uncurry (density A μ₁ μ₂))
      (((volume : Measure ℝ).restrict (Icc 0 (A+B))).prod (volume : Measure Plane)) :=
  ⟨regularFlow hA hB h₁ h₂,
    Flow.ConcatenatedIntervalFlow.exactTransport hA h₁ hΩ₁ hΩ₂ hΩJoin,
    Flow.ConcatenatedIntervalFlow.exactTransport hA h₁ hμ₁ hμ₂ hμJoin,
    aestronglyMeasurable_density hΩ₁ASM hΩ₂ASM,aestronglyMeasurable_density hμ₁ASM hμ₂ASM⟩

end EulerLean.Euler.CanonicalConcatenatedTransport

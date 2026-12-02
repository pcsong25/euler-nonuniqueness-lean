import EulerLean.Patch.PrescribedExteriorC0RegularFlow
import EulerLean.Patch.PrescribedExteriorTagTransport
import EulerLean.Euler.ActiveLocalizedTransport

/-!
# The SAME active tag is transported by a closed-C0 compact exterior

Actual original RLF/exact transport, nonnegative bounded L1 initial
data and genuine joint tag AE measurability give the prescribed
canonical(epsilon*mu)+Jgrad_xPe flow. The original field is required to
agree ONLY where the current tag is active, in the true time-plane AE
sense. No global velocity/flow congruence is asserted.

Every auxiliary density path, finite bound, speed and Osgood modulus is
DERIVED from actual transport and the scalar Pe's spatial smoothness,
closed actual Hessian C0 and ONE compact scalar carrier. No time jet,
joint spacetime infinity, auxiliary flow or transport certificate enters.
Weighted skew-MP/Fubini and genuine AC-ODE uniqueness compare initially
active labels on ONE conull set before ALL physical times. Actual
nonnegative L1 mass transfer then proves full exact transport of the
SAME original tag, and literal scalar multiplication gives signed
transport on the SAME auxiliary maps. No current support or centroid is
assumed. Construction of Pe/matching-field agreement remains separate.
-/

noncomputable section
namespace EulerLean.Patch.PrescribedExteriorC0TagTransport

open Set Filter MeasureTheory Euler PrescribedPatchWeakTransport
open PrescribedExteriorTagTransport
open scoped Topology ENNReal

theorem exists_auxiliary {T : ℝ} (hT : 0<T) (ε : ℝ)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume)
    (hpos : ∀ᵐa∂(volume : Measure Plane),0≤μ₀ a)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {Pe : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀t∈Icc (0 : ℝ) T,∀x∉K,Pe (t,x)=0)
    (hPe : ∀t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => Pe (t,x)))
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => Pe (p.1,x))) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    (hfield : ∀ᵐp∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μ p.1 p.2≠0 → u p.1 p.2=canonicalVelocity (density ε μ p.1) p.2+
        StreamTestDerivatives.streamTest Pe p) :
    ∃Z Q : ℝ → Plane → Plane,
      Flow.IsInvertibleRegularLagrangianFlowOn T
        (drift (density ε μ) (StreamTestDerivatives.streamTest Pe)) Z Q ∧
      Flow.ExactTransportOn T μ μ₀ Z ∧
      Flow.ExactTransportOn T (density ε μ) (ε • μ₀) Z ∧
      ∀ᵐa∂(volume : Measure Plane),μ₀ a≠0 → ∀t∈Icc (0 : ℝ) T,X t a=Z t a := by
  let ω := density ε μ
  have htrω : Flow.ExactTransportOn T ω (ε • μ₀) X := by
    intro t ht
    filter_upwards [htransport t ht] with a ha
    change ε*μ t (X t a)=ε*μ₀ a
    rw [ha]
  have hω₀1 : MemLp (ε • μ₀) 1 volume := h1.const_smul ε
  have hω₀T : MemLp (ε • μ₀) ⊤ volume := hTop.const_smul ε
  have hω₀3 : MemLp (ε • μ₀) 3 volume := by
    simpa using Flow.RegularFlowStrongTransport.memLp_of_one_top hω₀1 hω₀T (by norm_num : (1 : ℝ)≤3)
  have hω1 (t : ℝ) (ht : t∈Icc (0 : ℝ) T) : MemLp (ω t) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htrω hω₀1 t ht).1
  have hω3 (t : ℝ) (ht : t∈Icc (0 : ℝ) T) : MemLp (ω t) 3 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htrω hω₀3 t ht).1
  have hωTop (t : ℝ) (ht : t∈Icc (0 : ℝ) T) : MemLp (ω t) ⊤ volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htrω hω₀T t ht).1
  have hc1 : Continuous (fun t : Icc (0 : ℝ) T => (hω1 t t.property).toLp (ω t)) :=
    Flow.RegularFlowStrongTransport.continuous_toLp_one hflow htrω hω₀1
  let : Fact ((1 : ENNReal)≤3) := ⟨by norm_num⟩
  have hc3 : Continuous (fun t : Icc (0 : ℝ) T => (hω3 t t.property).toLp (ω t)) :=
    Flow.RegularFlowStrongTransport.continuous_toLp_three hflow htrω hω₀1 hω₀T
  let M := (eLpNorm (ε • μ₀) 1 volume).toReal+(eLpNorm (ε • μ₀) ⊤ volume).toReal
  have hM (t : ℝ) (ht : t∈Icc (0 : ℝ) T) :
      (eLpNorm (ω t) 1 volume).toReal+(eLpNorm (ω t) ⊤ volume).toReal≤M := by
    rw [(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htrω hω₀1 t ht).2,
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htrω hω₀T t ht).2]
  let v := drift ω (StreamTestDerivatives.streamTest Pe)
  let Z := IntervalContinuousFlow.forward T v
  let Q := IntervalContinuousFlow.inverse T v
  have haux : Flow.IsInvertibleRegularLagrangianFlowOn T v Z Q :=
    (PrescribedExteriorC0RegularFlow.regularFlow hT hK hs hPe hH hω1 hω3 hωTop hc1 hc3 hM).1
  let σ := PrescribedExteriorRegularFlow.total ω Pe
  have hσ1 := fun t ht => PrescribedExteriorC0RegularFlow.memLp_total hK hs hPe ht (hω1 t ht)
  have hσ3 := fun t ht => PrescribedExteriorC0RegularFlow.memLp_total hK hs hPe ht (hω3 t ht)
  have hσT := fun t ht => PrescribedExteriorC0RegularFlow.memLp_total hK hs hPe ht (hωTop t ht)
  have hσc1 := PrescribedExteriorC0RegularFlow.continuous_total hK hs hPe hH hω1 hc1
  have hσc3 := PrescribedExteriorC0RegularFlow.continuous_total hK hs hPe hH hω3 hc3
  obtain ⟨N,hN⟩ := PrescribedExteriorC0RegularFlow.uniform_total_bound hK hs hPe hH hω1 hωTop hM
  obtain ⟨_,U,hU,A,hA,C,hC,hrange,hspeed,hmod⟩ :=
    IntervalCanonicalFieldRegularity.source_field_inputs hT.le hσ1 hσ3 hσc1 hσc3 hσT hN
  have he (t : ℝ) (ht : t∈Icc (0 : ℝ) T) (x : Plane) : canonicalVelocity (σ t) x=v t x :=
    (PrescribedExteriorC0RegularFlow.canonical_total hK hs hPe ht (hω1 t ht) (hω3 t ht) x).2
  have hvSpeed (t : ℝ) (ht : t∈Icc (0 : ℝ) T) (x : Plane) : ‖v t x‖≤U := by
    rw [←he t ht x]
    exact hspeed t ht x
  have hvMod : ∀t∈Icc (0 : ℝ) T,∀x y,‖x-y‖≤A →
      ‖v t x-v t y‖≤C*Osgood.osgoodModulus A ‖x-y‖ := by
    intro t ht x y hxy
    rw [←he t ht x,←he t ht y]
    exact hmod t ht x y hxy
  have hAct := ActiveLocalizedTransport.active_agreement_and_exactTransport
    hT.le hU hA hC (by linarith only [hrange]) hflow haux htransport
    (memLp_one_iff_integrable.mp h1) hpos hμ hfield hvSpeed hvMod
  refine ⟨Z,Q,haux,hAct.2,?_,hAct.1⟩
  intro t ht
  filter_upwards [hAct.2 t ht] with a ha
  change ε*μ t (Z t a)=ε*μ₀ a
  rw [ha]

theorem exists_auxiliary_of_pointwise {T : ℝ} (hT : 0<T) (ε : ℝ)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume)
    (hpos : ∀ᵐa∂(volume : Measure Plane),0≤μ₀ a)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {Pe : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀t∈Icc (0 : ℝ) T,∀x∉K,Pe (t,x)=0)
    (hPe : ∀t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => Pe (t,x)))
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => Pe (p.1,x))) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    (hfield : ∀t∈Icc (0 : ℝ) T,∀x,μ t x≠0 →
      u t x=canonicalVelocity (density ε μ t) x+StreamTestDerivatives.streamTest Pe (t,x)) :
    ∃Z Q : ℝ → Plane → Plane,
      Flow.IsInvertibleRegularLagrangianFlowOn T
        (drift (density ε μ) (StreamTestDerivatives.streamTest Pe)) Z Q ∧
      Flow.ExactTransportOn T μ μ₀ Z ∧
      Flow.ExactTransportOn T (density ε μ) (ε • μ₀) Z ∧
      ∀ᵐa∂(volume : Measure Plane),μ₀ a≠0 → ∀t∈Icc (0 : ℝ) T,X t a=Z t a := by
  apply exists_auxiliary hT ε hflow htransport h1 hTop hpos hμ hK hs hPe hH
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with p hp
  exact hfield p.1 hp p.2

end EulerLean.Patch.PrescribedExteriorC0TagTransport

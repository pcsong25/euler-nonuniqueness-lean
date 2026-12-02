import EulerLean.Euler.GlobalBoundedEulerSolution
import EulerLean.Euler.PhysicalTimeWindowWeak
import EulerLean.Euler.CanonicalSpatialFlowScaling

/-!
# Physical equations, flows and transport on arbitrary finite horizons

The same global velocity and pressure satisfy the unforced momentum and
incompressibility tests on every open slab. The flow for the unscaled
velocity is regular on the whole closed interval [0,T]. The transport and
canonical convolution formulas hold for almost every point at each time.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.GlobalBoundedEulerSolution
open Set MeasureTheory WeakEquation BoundedEulerGlobalFields

variable {p : ℝ} {hp : 1 < p} {f : Plane → ℝ} {g : ℝ → Slice} {T : ℝ}

structure PhysicalLaws (T : ℝ) (f : Plane → ℝ) (g : ℝ → Slice) : Prop where
  regularFlow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => (g t).velocity)
    (fun t => (g t).flow) (fun t => (g t).inverse)
  transport : Flow.ExactTransportOn T (fun t => (g t).vorticity) f (fun t => (g t).flow)
  canonical : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
    Integrable (fun y => (g t).vorticity y • kernel (x-y)) volume ∧
    (g t).velocity x = ∫ y, (g t).vorticity y • kernel (x-y)
  local_velocity : LocallyIntegrableOn (fun z : ℝ × Plane => (g z.1).velocity z.2)
    (PositiveTimeDilationMeasure.slab T)
  local_squared_velocity : LocallyIntegrableOn (fun z : ℝ × Plane => ‖(g z.1).velocity z.2‖^2)
    (PositiveTimeDilationMeasure.slab T)
  local_pressure : LocallyIntegrableOn (fun z : ℝ × Plane => (g z.1).pressure z.2)
    (PositiveTimeDilationMeasure.slab T)
  momentum : ∀ φ : ℝ × Plane → Plane, PhysicalTimeWindowWeak.Test T φ →
    IntegrableOn (momentumDensity (fun t => (g t).velocity) (fun t => (g t).pressure) φ)
      (PositiveTimeDilationMeasure.slab T) volume ∧
    (∫ z in PositiveTimeDilationMeasure.slab T,
      momentumDensity (fun t => (g t).velocity) (fun t => (g t).pressure) φ z) = 0
  divergence : ∀ ψ : ℝ × Plane → ℝ, PhysicalTimeWindowWeak.Test T ψ →
    IntegrableOn (divergenceDensity (fun t => (g t).velocity) ψ)
      (PositiveTimeDilationMeasure.slab T) volume ∧
    (∫ z in PositiveTimeDilationMeasure.slab T, divergenceDensity (fun t => (g t).velocity) ψ z) = 0

theorem physicalLaws (hg : IsSolution p hp f g) (hT : 0 < T) : PhysicalLaws T f g := by
  obtain ⟨e, he⟩ := hg T hT
  have eqs := e.weakEuler
  rw [he.velocity, he.pressure] at eqs
  obtain ⟨hv, hv₂, hP, hM, hD⟩ := PhysicalTimeWindowWeak.equations (u := fun t => (g t).velocity)
    (P := fun t => (g t).pressure) hT eqs
  have j {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : t/T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have clock (t : ℝ) : T * (t/T) = t := by field_simp
  refine ⟨?_, ?_, ?_, hv, hv₂, hP, hM, hD⟩
  · have h := CanonicalSpatialFlowScaling.regularLagrangianFlow (d := 1) (Γ := T)
      zero_lt_one hT zero_le_one e.regularLagrangianFlow.on_unit
    have hm (F : ℝ → Plane → Plane) :
        CanonicalSpatialFlowScaling.flowMap 1 T (fun s => F (T*s)) = F := by
      funext t x
      simp [CanonicalSpatialFlowScaling.flowMap, CanonicalSpatialFlowScaling.conjugate,
        CanonicalSpatialFlowScaling.slope, div_eq_mul_inv, hT.ne']
    have hvel : CanonicalSpatialFlowScaling.velocity 1 T e.velocity = fun t => (g t).velocity := by
      funext t x
      simp [CanonicalSpatialFlowScaling.velocity, CanonicalSpatialFlowScaling.slope,
        he.velocity, div_eq_mul_inv, hT.ne']
    rw [hvel, he.flow, he.inverse, hm (fun t => (g t).flow), hm (fun t => (g t).inverse)] at h
    simpa only [CanonicalSpatialFlowScaling.slope, one_pow, one_div, inv_inv] using h
  · intro t ht
    have h := e.exactTransport _ (j ht)
    simp only [he.vorticity, he.flow, clock, Pi.smul_apply, smul_eq_mul] at h
    exact h.mono fun x hx => mul_left_cancel₀ hT.ne' hx
  · intro t ht
    have h := e.canonical _ (j ht)
    simp only [he.vorticity, he.velocity, clock, Pi.smul_apply, smul_eq_mul, ← smul_smul,
      integral_smul] at h
    filter_upwards [h] with x hx
    refine ⟨?_, ?_⟩
    · have hi := hx.1.smul T⁻¹
      change Integrable (fun y => T⁻¹ • T • (g t).vorticity y • kernel (x-y)) volume at hi
      simpa only [smul_smul T⁻¹ T, inv_mul_cancel₀ hT.ne', one_smul] using hi
    · have heq := congrArg (fun z : Plane => T⁻¹ • z) hx.2
      simpa only [smul_smul T⁻¹ T, inv_mul_cancel₀ hT.ne', one_smul] using heq

theorem conserved_essSup (hg : IsSolution p hp f g) (hf : MemLp f ⊤ volume) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (g t).vorticity ⊤ volume ∧ eLpNorm (g t).vorticity ⊤ volume = eLpNorm f ⊤ volume := by
  let T := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have hj : t ∈ Icc (0 : ℝ) T := ⟨ht, by dsimp [T]; linarith⟩
  have h := physicalLaws hg hT
  have hI := h.regularFlow.inverse_at t hj
  have hω := (hI.transport_iff _ _).mp (h.transport t hj)
  have hpres := hI.inverse_measurePreserving
  exact ⟨(memLp_congr_ae hω).mpr (hf.comp_measurePreserving hpres),
    (eLpNorm_congr_ae hω).trans (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hpres)⟩

end EulerLean.Euler.GlobalBoundedEulerSolution

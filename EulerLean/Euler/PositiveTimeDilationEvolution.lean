import EulerLean.Euler.PositiveTimeDilationWeak
import EulerLean.Euler.Definition
import EulerLean.Euler.IntervalFlowRestriction

/-!
# Restricting and rescaling an actual Euler evolution

Euler homogeneity identifies the initial interval of length `a ≤ 1` in
a unit-time solution with a unit-time solution from `a • ω₀`. All five
fields are the original fields evaluated at the dilated time, with the
velocity and vorticity multiplied by `a` and the pressure by `a²`.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.PositiveTimeDilationEvolution
open Set MeasureTheory WeakEquation PositiveTimeDilationTests PositiveTimeDilationMeasure
open scoped ENNReal

theorem mem_time {a t : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    a * t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.le ht.1, (mul_le_of_le_one_right ha.le ht.2).trans ha₁⟩

theorem measurable_comp {F : Type*} [NormedAddCommGroup F] {f : ℝ × Plane → F}
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hf : AEStronglyMeasurable f spacetimeVolume) :
    AEStronglyMeasurable (f ∘ timeMap a) spacetimeVolume := by
  have h := onSlab ha
  apply hf.comp_quasiMeasurePreserving
  refine ⟨h.measurable, ?_⟩
  rw [h.map_eq]
  exact Measure.smul_absolutelyContinuous.trans
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono (slab_subset ha₁) le_rfl))

theorem strongLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Plane → F} {r : ℝ≥0∞} {hr : 1 ≤ r} {μ : Measure Plane} {a : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hf : StrongLpPath f r hr μ) :
    StrongLpPath (fun t x => a • f (a * t) x) r hr μ := by
  let : Fact (1 ≤ r) := ⟨hr⟩
  let clock (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 := ⟨a * t, mem_time ha ha₁ t.2⟩
  have hc : Continuous clock := (continuous_const.mul continuous_subtype_val).subtype_mk _
  refine ⟨fun t ht => (hf.memLp _ (mem_time ha ha₁ ht)).const_smul a, ?_⟩
  apply ((hf.continuous.comp hc).const_smul a).congr
  intro t
  exact (MemLp.toLp_const_smul a (hf.memLp _ (clock t).2)).symm

theorem canonical {w : ℝ → Plane → ℝ} {u : ℝ → Plane → Plane} {a : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (h : IsCanonicalVelocity w u) :
    IsCanonicalVelocity (fun t x => a * w (a * t) x) (fun t x => a • u (a * t) x) := by
  intro t ht
  filter_upwards [h _ (mem_time ha ha₁ ht)] with x hx
  refine ⟨?_, ?_⟩
  · simp only [← smul_smul]
    exact hx.1.smul a
  · simp only [← smul_smul, integral_smul, hx.2]

def evolution {p : ℝ} {hp : 1 < p} {w₀ : Plane → ℝ} {a : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (e : LagrangianEulerEvolution p hp w₀) :
    LagrangianEulerEvolution p hp (fun x => a * w₀ x) where
  vorticity t x := a * e.vorticity (a * t) x
  velocity t x := a • e.velocity (a * t) x
  pressure t x := a ^ 2 * e.pressure (a * t) x
  flow t := e.flow (a * t)
  inverseFlow t := e.inverseFlow (a * t)
  vorticity_measurable := (measurable_comp ha ha₁ e.vorticity_measurable).const_mul a
  velocity_measurable := (measurable_comp ha ha₁ e.velocity_measurable).const_smul a
  vorticity_l1 := strongLp ha ha₁ e.vorticity_l1
  vorticity_lp := strongLp ha ha₁ e.vorticity_lp
  canonical := canonical ha ha₁ e.canonical
  regularLagrangianFlow := (e.regularLagrangianFlow.on_unit.restrict ha.le ha₁).normalize ha
  exactTransport t ht := by
    filter_upwards [e.exactTransport _ (mem_time ha ha₁ ht)] with x hx
    rw [hx]
  initialVorticity := by
    filter_upwards [e.initialVorticity] with x hx
    simp only [mul_zero, hx]
  weakEuler := PositiveTimeDilationWeak.weakEuler ha ha₁ e.weakEuler

end EulerLean.Euler.PositiveTimeDilationEvolution

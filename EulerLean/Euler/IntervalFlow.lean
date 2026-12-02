import EulerLean.Euler.Flow
import EulerLean.Foundation.ACTimeScaling

/-!
# Actual regular Lagrangian flows on a finite source interval

This auxiliary definition records the same genuine measurability, MP
inverse, common-label AC and ODE properties on [0,T]. The existing exact
Definition1.1 flow on [0,1] is unchanged. Positive time normalization
multiplies the ENTIRE velocity by T. In particular it does not preserve
unit canonical coefficients unless an additional true identity is proved.
-/

noncomputable section

namespace EulerLean.Flow

open Set Filter MeasureTheory
open scoped Topology

structure IsInvertibleRegularLagrangianFlowOn
    (T : ℝ) (u X Y : ℝ → ℂ → ℂ) : Prop where
  measurable : Measurable (fun p : Icc (0 : ℝ) T × ℂ => X p.1.1 p.2)
  inverse_at : ∀ t ∈ Icc (0 : ℝ) T, IsAEMeasurePreservingInverse (X t) (Y t)
  trajectories : ∀ᵐ x ∂(volume : Measure ℂ),
    AbsolutelyContinuousOnInterval (fun t => X t x) 0 T ∧ X 0 x = x ∧
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (fun s => X s x) (u t (X t x)) t

def ExactTransportOn (T : ℝ) (ω : ℝ → ℂ → ℝ) (ω₀ : ℂ → ℝ) (X : ℝ → ℂ → ℂ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure ℂ), ω t (X t x) = ω₀ x

def normalizedMap (T : ℝ) (X : ℝ → ℂ → ℂ) (t : ℝ) (x : ℂ) : ℂ := X (T * t) x

def normalizedVelocity (T : ℝ) (u : ℝ → ℂ → ℂ) (t : ℝ) (x : ℂ) : ℂ :=
  T • u (T * t) x

def normalizedDensity (T : ℝ) (ω : ℝ → ℂ → ℝ) (t : ℝ) (x : ℂ) : ℝ := ω (T * t) x

def normalizedTime {T : ℝ} (hT : 0 < T) (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) T :=
  ⟨T * t, mul_nonneg hT.le t.property.1,
    by simpa only [mul_one] using mul_le_mul_of_nonneg_left t.property.2 hT.le⟩

theorem continuous_normalizedTime {T : ℝ} (hT : 0 < T) : Continuous (normalizedTime hT) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

theorem IsInvertibleRegularLagrangianFlow.on_unit
    {u X Y : ℝ → ℂ → ℂ} (h : IsInvertibleRegularLagrangianFlow u X Y) :
    IsInvertibleRegularLagrangianFlowOn 1 u X Y :=
  ⟨h.measurable, h.inverse_at, h.trajectories⟩

/-- An actual general-interval flow has an actual normalized RLF for
the correctly scaled velocity, on ONE unchanged conull label set. -/
theorem IsInvertibleRegularLagrangianFlowOn.normalize {T : ℝ} (hT : 0 < T)
    {u X Y : ℝ → ℂ → ℂ} (h : IsInvertibleRegularLagrangianFlowOn T u X Y) :
    IsInvertibleRegularLagrangianFlow (normalizedVelocity T u) (normalizedMap T X) (normalizedMap T Y) := by
  refine ⟨?_, ?_, ?_⟩
  · have hm : Measurable (fun p : Icc (0 : ℝ) 1 × ℂ => (normalizedTime hT p.1, p.2)) :=
      ((continuous_normalizedTime hT).measurable.comp measurable_fst).prodMk measurable_snd
    exact h.measurable.comp hm
  · intro t ht
    exact h.inverse_at (T * t) (normalizedTime hT ⟨t, ht⟩).property
  · filter_upwards [h.trajectories] with x hx
    have hac : AbsolutelyContinuousOnInterval (fun t => X (T * t) x) 0 1 :=
      ACTimeScaling.normalize (f := fun s => X s x) hT hx.1
    refine ⟨hac, ?_, ?_⟩
    · simpa only [normalizedMap, mul_zero] using hx.2.1
    · filter_upwards [ACTimeScaling.ae_normalize hT hx.2.2] with t ht
      convert! ht.scomp t ((hasDerivAt_id t).const_mul T) using 1
      simp only [normalizedMap, normalizedVelocity, mul_one]

theorem ExactTransportOn.normalize {T : ℝ} (hT : 0 < T)
    {ω : ℝ → ℂ → ℝ} {ω₀ : ℂ → ℝ} {X : ℝ → ℂ → ℂ}
    (h : ExactTransportOn T ω ω₀ X) :
    ExactTransport (normalizedDensity T ω) ω₀ (normalizedMap T X) := by
  intro t ht
  exact h (T * t) (normalizedTime hT ⟨t, ht⟩).property

end EulerLean.Flow

import EulerLean.Foundation.PlanarACGluing
import EulerLean.Euler.RestartedIntervalFlow
import EulerLean.Euler.IntervalLogarithmicFlowEstimate

/-!
# Genuine concatenation of the original interval RLF maps

The second original map is composed with the FIRST endpoint map. Actual
MP pulls its common conull trajectory set back before the joining value,
planar AC and genuine AE ODE jets are proved. Measurable clamped maps are
used ONLY inside the measurability proof; the resulting maps and drift
are the literal original piecewise expressions below.

Exact transport permits the second initial datum to equal the first
actual endpoint density only AE. No speed, continuation, canonical field,
Euler momentum, endpoint jet or temporal infinity is assumed or claimed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Flow.ConcatenatedIntervalFlow
open Set Filter MeasureTheory
open Euler IntervalLogarithmicFlowEstimate
open scoped Topology

def velocity (A : ℝ) (u₁ u₂ : ℝ → Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  if t ≤ A then u₁ t x else u₂ (t-A) x

def forward (A : ℝ) (X₁ X₂ : ℝ → Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  if t ≤ A then X₁ t x else X₂ (t-A) (X₁ A x)

def inverse (A : ℝ) (Y₁ Y₂ : ℝ → Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  if t ≤ A then Y₁ t x else Y₁ A (Y₂ (t-A) x)

def density (A : ℝ) (μ₁ μ₂ : ℝ → Plane → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  if t ≤ A then μ₁ t x else μ₂ (t-A) x

/-- Actual MP/inverse algebra and common-label AC/AE jets prove the
literal concatenated RLF, including zero-length pieces. -/
theorem regularFlow {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {u₁ X₁ Y₁ u₂ X₂ Y₂ : ℝ → Plane → Plane}
    (h₁ : IsInvertibleRegularLagrangianFlowOn A u₁ X₁ Y₁)
    (h₂ : IsInvertibleRegularLagrangianFlowOn B u₂ X₂ Y₂) :
    IsInvertibleRegularLagrangianFlowOn (A+B) (velocity A u₁ u₂)
      (forward A X₁ X₂) (inverse A Y₁ Y₂) := by
  classical
  have hiA := h₁.inverse_at A ⟨hA,le_rfl⟩
  have hm₁ := measurable_clampedMap hA h₁.measurable
  have hm₂ := measurable_clampedMap hB h₂.measurable
  let F : ℝ × Plane → Plane := fun p =>
    if p.1 ≤ A then clampedMap hA X₁ p.1 p.2
    else clampedMap hB X₂ (p.1-A) (X₁ A p.2)
  have hmF : Measurable F := by
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hm₁
      (hm₂.comp ((measurable_fst.sub_const A).prodMk (hiA.measurePreserving.measurable.comp measurable_snd)))
  refine ⟨?_,?_,?_⟩
  · convert hmF.comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd) using 1
    funext p
    dsimp only [F,Function.comp_def,forward]
    by_cases ht : (p.1 : ℝ) ≤ A
    · simp only [if_pos ht]
      exact (clampedMap_eq hA X₁ ⟨p.1.property.1,ht⟩ p.2).symm
    · simp only [if_neg ht]
      exact (clampedMap_eq hB X₂
        ⟨by linarith only [ht],by linarith only [p.1.property.2]⟩ (X₁ A p.2)).symm
  · intro t ht
    by_cases htA : t ≤ A
    · change IsAEMeasurePreservingInverse
        (fun x => if t ≤ A then X₁ t x else X₂ (t-A) (X₁ A x))
        (fun x => if t ≤ A then Y₁ t x else Y₁ A (Y₂ (t-A) x))
      simpa only [if_pos htA] using h₁.inverse_at t ⟨ht.1,htA⟩
    · have hs : t-A ∈ Icc (0 : ℝ) B :=
        ⟨by linarith only [htA],by linarith only [ht.2]⟩
      have hi₂ := h₂.inverse_at (t-A) hs
      change IsAEMeasurePreservingInverse
        (fun x => if t ≤ A then X₁ t x else X₂ (t-A) (X₁ A x))
        (fun x => if t ≤ A then Y₁ t x else Y₁ A (Y₂ (t-A) x))
      simp only [if_neg htA]
      refine ⟨hi₂.measurePreserving.comp hiA.measurePreserving,
        hiA.measurable_inverse.comp hi₂.measurable_inverse,?_,?_⟩
      · filter_upwards [hiA.measurePreserving.quasiMeasurePreserving.ae hi₂.left_inverse_ae,
          hiA.left_inverse_ae] with x hx he
        change Y₁ A (Y₂ (t-A) (X₂ (t-A) (X₁ A x)))=x
        rw [hx,he]
      · filter_upwards [hi₂.inverse_measurePreserving.quasiMeasurePreserving.ae hiA.right_inverse_ae,
          hi₂.right_inverse_ae] with x hx he
        change X₂ (t-A) (X₁ A (Y₁ A (Y₂ (t-A) x)))=x
        rw [hx,he]
  · filter_upwards [h₁.trajectories,hiA.measurePreserving.quasiMeasurePreserving.ae h₂.trajectories]
      with x hx₁ hx₂
    have hRightAC : AbsolutelyContinuousOnInterval (fun t => X₂ (t-A) (X₁ A x)) A (A+B) := by
      have hBase : AbsolutelyContinuousOnInterval (fun s => X₂ s (X₁ A x))
          (-A+A) (-A+(A+B)) := by simpa only [neg_add_cancel,neg_add_cancel_left] using hx₂.1
      simpa only [neg_add_eq_sub] using RestartedIntervalFlow.absolutelyContinuous_precomp_add hBase
    have hJoin : X₁ A x=X₂ (A-A) (X₁ A x) := by simpa only [sub_self] using hx₂.2.1.symm
    have hAC := PlanarACGluing.piecewise hA (le_add_of_nonneg_right hB) hx₁.1 hRightAC hJoin
    refine ⟨hAC,?_,?_⟩
    · simpa only [forward,if_pos hA] using hx₁.2.1
    · have hJet₁ := (ae_restrict_iff' measurableSet_Ioo).mp hx₁.2.2
      have hJet₂ := (ae_restrict_iff' measurableSet_Ioo).mp hx₂.2.2
      have hShift : ∀ᵐ t ∂(volume : Measure ℝ), t-A ∈ Ioo (0 : ℝ) B →
          HasDerivAt (fun s => X₂ s (X₁ A x)) (u₂ (t-A) (X₂ (t-A) (X₁ A x))) (t-A) := by
        simpa only [sub_eq_add_neg] using
          (measurePreserving_add_right (volume : Measure ℝ) (-A)).quasiMeasurePreserving.ae hJet₂
      have hNe : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ A := by
        apply (ae_iff).2
        simp only [ne_eq,not_not,Set.ofPred_eq_eq_singleton,measure_singleton]
      filter_upwards [hJet₁.filter_mono (ae_mono Measure.restrict_le_self),
        hShift.filter_mono (ae_mono Measure.restrict_le_self),
        hNe.filter_mono (ae_mono Measure.restrict_le_self),ae_restrict_mem measurableSet_Ioo]
        with t ht₁ ht₂ htNe ht
      by_cases htA : t < A
      · have hd := ht₁ ⟨ht.1,htA⟩
        simp only [velocity,forward,if_pos htA.le]
        apply hd.congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds htA] with s hs
        have hsA : s < A := hs
        change (if s ≤ A then X₁ s x else X₂ (s-A) (X₁ A x))=X₁ s x
        exact if_pos hsA.le
      · have hAt : A < t := lt_of_le_of_ne (le_of_not_gt htA) (Ne.symm htNe)
        have hs : t-A ∈ Ioo (0 : ℝ) B :=
          ⟨by linarith only [hAt],by linarith only [ht.2]⟩
        have hd : HasDerivAt (fun s => X₂ (s-A) (X₁ A x))
            (u₂ (t-A) (X₂ (t-A) (X₁ A x))) t := by
          simpa only [Function.comp_def,one_smul,id_eq] using!
            (ht₂ hs).scomp t ((hasDerivAt_id t).sub_const A)
        simp only [velocity,forward,if_neg hAt.not_ge]
        apply hd.congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hAt] with s hs'
        have hsA : A < s := hs'
        change (if s ≤ A then X₁ s x else X₂ (s-A) (X₁ A x))=X₂ (s-A) (X₁ A x)
        exact if_neg hsA.not_ge

/-- Only actual AE equality of the second initial datum with the first
endpoint density is needed for SAME original exact transport. -/
theorem exactTransport {A B : ℝ} (hA : 0 ≤ A)
    {u₁ X₁ Y₁ X₂ : ℝ → Plane → Plane}
    (h₁ : IsInvertibleRegularLagrangianFlowOn A u₁ X₁ Y₁)
    {μ₁ μ₂ : ℝ → Plane → ℝ} {μ₀ ν₀ : Plane → ℝ}
    (htr₁ : ExactTransportOn A μ₁ μ₀ X₁) (htr₂ : ExactTransportOn B μ₂ ν₀ X₂)
    (hJoin : ν₀ =ᵐ[volume] μ₁ A) :
    ExactTransportOn (A+B) (density A μ₁ μ₂) μ₀ (forward A X₁ X₂) := by
  have hMP := (h₁.inverse_at A ⟨hA,le_rfl⟩).measurePreserving
  intro t ht
  by_cases htA : t ≤ A
  · simpa only [density,forward,if_pos htA] using htr₁ t ⟨ht.1,htA⟩
  · have hs : t-A ∈ Icc (0 : ℝ) B :=
      ⟨by linarith only [htA],by linarith only [ht.2]⟩
    filter_upwards [hMP.quasiMeasurePreserving.ae (htr₂ (t-A) hs),
      hMP.quasiMeasurePreserving.ae hJoin,htr₁ A ⟨hA,le_rfl⟩] with x hx he hi
    simpa only [density,forward,if_neg htA] using hx.trans (he.trans hi)

end EulerLean.Flow.ConcatenatedIntervalFlow

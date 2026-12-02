/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Continuity of a genuine weighted integral from a strong L1 density path and
jointly continuous Banach-valued tests on a compact spatial domain.  The raw
weighted integrals are proved integrable before identifying them with the
primary L1-L∞ pairing.  No pointwise continuity of the density is required.
This is a parameter-integral prerequisite, not a material derivative theorem. -/

noncomputable section
namespace EulerLean.MovingL1CompactIntegral
open MeasureTheory
open scoped ENNReal

variable {X Y E : Type*} [TopologicalSpace X] [MeasurableSpace Y] [TopologicalSpace Y]
  [BorelSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ν : Measure Y} [IsFiniteMeasure ν]

theorem continuous_weighted (φ : X → Y → ℝ) (hφ : ∀ x, MemLp (φ x) 1 ν)
    (hφc : Continuous (fun x => (hφ x).toLp (φ x)))
    (F : X → C(Y,E)) (hF : Continuous F) :
    (∀ x, Integrable (fun y => φ x y • F x y) ν) ∧
      Continuous (fun x => ∫ y, φ x y • F x y ∂ν) := by
  let B : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  let g (x : X) : Lp E ⊤ ν := ContinuousMap.toLp ⊤ ν ℝ (F x)
  have hgc : Continuous g := (ContinuousMap.toLp ⊤ ν ℝ).continuous.comp hF
  have hc : Continuous (fun x => B.lpPairing ν 1 ⊤ ((hφ x).toLp (φ x)) (g x)) :=
    ((B.lpPairing ν 1 ⊤).continuous.comp hφc).clm_apply hgc
  have he (x : X) : B.lpPairing ν 1 ⊤ ((hφ x).toLp (φ x)) (g x) =
      ∫ y, φ x y • F x y ∂ν := by
    rw [B.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [(hφ x).coeFn_toLp,ContinuousMap.coeFn_toLp (p:=⊤) (𝕜:=ℝ) ν (F x)] with y hy hz
    change ((hφ x).toLp (φ x)) y • (g x) y = _
    rw [hy]
    change φ x y • (ContinuousMap.toLp ⊤ ν ℝ (F x)) y = _
    rw [hz]
  refine ⟨fun x => (memLp_one_iff_integrable.mp (hφ x)).smul_of_top_left
    (ContinuousMap.memLp (p:=⊤) ν ℝ (F x)), ?_⟩
  simpa only [he] using hc

theorem continuous_weighted_of_joint (φ : X → Y → ℝ) (hφ : ∀ x, MemLp (φ x) 1 ν)
    (hφc : Continuous (fun x => (hφ x).toLp (φ x)))
    (F : X → Y → E) (hF : Continuous (Function.uncurry F)) :
    (∀ x, Integrable (fun y => φ x y • F x y) ν) ∧
      Continuous (fun x => ∫ y, φ x y • F x y ∂ν) := by
  let FC : C(X × Y,E) := ⟨Function.uncurry F,hF⟩
  exact continuous_weighted φ hφ hφc FC.curry FC.curry.continuous

end EulerLean.MovingL1CompactIntegral

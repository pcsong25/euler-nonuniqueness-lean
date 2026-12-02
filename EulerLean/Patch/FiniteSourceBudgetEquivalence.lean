import EulerLean.Patch.ExtendedSourceRotationBudget
import Mathlib.Topology.Order.Monotone

/-!
# Exact finite real/extended source budget equivalence

Given genuine temporal integrability of the literal nonnegative budget
and actual boundedness of the instantaneous range, the extended total
equals ofReal of the SAME real supremum-plus-integral expression (3.12).
The primary continuous monotone map theorem moves ofReal through the
bounded nonempty supremum. Genuine integration precedes its lintegral
identity, and both summands are nonnegative before ofReal is split.

The analytic finiteness certificates are hypotheses of this conversion
leaf. A totalized numerical real bound alone does not provide them.
No density, exterior field, rotation or global derivative is changed.
-/

noncomputable section
namespace EulerLean.Patch.FiniteSourceBudgetEquivalence

open Set Filter MeasureTheory ClusterCorrectedTransport
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem total_eq_ofReal {T r : ℝ} (hT : 0 ≤ T) (ε : ι → ℝ)
    (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane) (Ω : ℝ → ℝ)
    (hi : Integrable (LiteralNormSourceSupport.budget r ε μ V Ω)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hBdd : BddAbove (SourceRotationBudget.instantaneous r μ V Ω '' Icc (0 : ℝ) T)) :
    ExtendedSourceRotationBudget.total T r ε μ V Ω =
      ENNReal.ofReal (SourceRotationBudget.total T r ε μ V Ω) := by
  let f := SourceRotationBudget.instantaneous r μ V Ω
  let g := LiteralNormSourceSupport.budget r ε μ V Ω
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, hzero⟩⟩
  have hRange : Set.range (fun t : Icc (0 : ℝ) T => f t) = f '' Icc (0 : ℝ) T := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.property, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  have hSup : (⨆ t : Icc (0 : ℝ) T, ENNReal.ofReal (f t)) =
      ENNReal.ofReal (sSup (f '' Icc (0 : ℝ) T)) := by
    have hmap := Monotone.map_ciSup_of_continuousAt
      (f := ENNReal.ofReal) (g := fun t : Icc (0 : ℝ) T => f t)
      ENNReal.continuous_ofReal.continuousAt
      (fun _ _ hab => ENNReal.ofReal_le_ofReal hab) (hRange.symm ▸ hBdd)
    rw [← sSup_range, hRange] at hmap
    exact hmap.symm
  have hSup0 : 0 ≤ sSup (f '' Icc (0 : ℝ) T) :=
    (add_nonneg (abs_nonneg (Ω 0)) ENNReal.toReal_nonneg).trans
      (le_csSup hBdd (mem_image_of_mem f hzero))
  have hg0 : ∀ t : ℝ, 0 ≤ g t := LiteralNormSourceSupport.budget_nonneg r ε μ V Ω
  have hInt0 : 0 ≤ ∫ t in 0..T, g t :=
    intervalIntegral.integral_nonneg_of_ae_restrict hT (Eventually.of_forall hg0)
  have hIntegral : (∫⁻ t, ENNReal.ofReal (g t) ∂((volume : Measure ℝ).restrict (Icc 0 T))) =
      ENNReal.ofReal (∫ t in 0..T, g t) := by
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hg0)).symm
  change (⨆ t : Icc (0 : ℝ) T, ENNReal.ofReal (f t)) +
      (∫⁻ t, ENNReal.ofReal (g t) ∂((volume : Measure ℝ).restrict (Icc 0 T))) =
    ENNReal.ofReal (sSup (f '' Icc (0 : ℝ) T) + ∫ t in 0..T, g t)
  rw [hSup, hIntegral, ENNReal.ofReal_add hSup0 hInt0]

theorem total_le_iff {T r C0 : ℝ} (hT : 0 ≤ T) (hC0 : 0 ≤ C0) (ε : ι → ℝ)
    (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane) (Ω : ℝ → ℝ)
    (hi : Integrable (LiteralNormSourceSupport.budget r ε μ V Ω)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hBdd : BddAbove (SourceRotationBudget.instantaneous r μ V Ω '' Icc (0 : ℝ) T)) :
    ExtendedSourceRotationBudget.total T r ε μ V Ω ≤ ENNReal.ofReal C0 ↔
      SourceRotationBudget.total T r ε μ V Ω ≤ C0 := by
  rw [total_eq_ofReal hT ε μ V Ω hi hBdd, ENNReal.ofReal_le_ofReal_iff hC0]

end EulerLean.Patch.FiniteSourceBudgetEquivalence

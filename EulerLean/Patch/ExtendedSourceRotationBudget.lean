import EulerLean.Patch.SourceRotationBudget
import EulerLean.Euler.IntervalFlowRestriction

/-!
# Genuine extended source rotation budgets and finite real conversion

The extended total uses an actual ENNReal supremum and a nonnegative
lintegral. A finite bound therefore proves genuine budget integrability
from its supplied AE strong measurability, and proves boundedness BEFORE
the real supremum is used. Neither a totalized real integral nor an
unbounded real supremum is treated as evidence of finiteness.

This conversion leaf retains the exact original source budget, including
H squared, the actual frame defect and |Omega'|. All fields, density
functions and derivatives are unchanged on restriction. The instantaneous
term lifts the existing REAL source A. Actual-data applications must
separately prove finiteness of the raw spatial L-infinity norm from the
smooth compact tubes before interpreting A as that genuine real norm.
That analytic certificate is not asserted by this conversion theorem.
-/

noncomputable section
namespace EulerLean.Patch.ExtendedSourceRotationBudget

open Set Filter MeasureTheory Euler ClusterCorrectedTransport
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def total (T r : ℝ) (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (V : ℝ → Plane → Plane) (Ω : ℝ → ℝ) : ℝ≥0∞ :=
  (⨆ t : Icc (0 : ℝ) T, ENNReal.ofReal (SourceRotationBudget.instantaneous r μ V Ω t)) +
    ∫⁻ t, ENNReal.ofReal (LiteralNormSourceSupport.budget r ε μ V Ω t)
      ∂((volume : Measure ℝ).restrict (Icc 0 T))

/-- The SAME literal functions have a smaller extended budget on every
smaller original prefix; no temporal regularity is needed for this order fact. -/
theorem total_mono {T τ r : ℝ} (hτT : τ ≤ T) (ε : ι → ℝ)
    (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane) (Ω : ℝ → ℝ) :
    total τ r ε μ V Ω ≤ total T r ε μ V Ω := by
  unfold total
  apply add_le_add
  · apply iSup_le
    intro t
    exact le_iSup_of_le (⟨t.1, t.2.1, t.2.2.trans hτT⟩ : Icc (0 : ℝ) T) le_rfl
  · exact lintegral_mono_set (Icc_subset_Icc le_rfl hτT)

/-- Actual coefficient measurability and a finite EXTENDED total give
genuine L1, a bounded real supremum, and the exact real numerical bound. -/
theorem bounds_of_total {T r C0 : ℝ} (hT : 0 ≤ T) (hC0 : 0 ≤ C0)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane) (Ω : ℝ → ℝ)
    (hm : AEStronglyMeasurable (LiteralNormSourceSupport.budget r ε μ V Ω)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hb : total T r ε μ V Ω ≤ ENNReal.ofReal C0) :
    Integrable (LiteralNormSourceSupport.budget r ε μ V Ω)
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      BddAbove (SourceRotationBudget.instantaneous r μ V Ω '' Icc (0 : ℝ) T) ∧
      SourceRotationBudget.total T r ε μ V Ω ≤ C0 ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        SourceExteriorNormIdentification.spatialNorm (2 * r) (centers μ) V t + |Ω t| ≤ C0) ∧
      0 ≤ (∫ t in 0..T, LiteralNormSourceSupport.budget r ε μ V Ω t) ∧
      (∫ t in 0..T, LiteralNormSourceSupport.budget r ε μ V Ω t) ≤ C0 := by
  let S : ℝ≥0∞ := ⨆ t : Icc (0 : ℝ) T,
    ENNReal.ofReal (SourceRotationBudget.instantaneous r μ V Ω t)
  let I : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (LiteralNormSourceSupport.budget r ε μ V Ω t)
    ∂((volume : Measure ℝ).restrict (Icc 0 T))
  have hSI : S + I ≤ ENNReal.ofReal C0 := hb
  have hSle : S ≤ ENNReal.ofReal C0 := (le_add_of_nonneg_right (show 0 ≤ I from zero_le)).trans hSI
  have hIle : I ≤ ENNReal.ofReal C0 := (le_add_of_nonneg_left (show 0 ≤ S from zero_le)).trans hSI
  have hSfin : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSle
  have hIfin : I ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hIle
  have hn : 0 ≤ᵐ[((volume : Measure ℝ).restrict (Icc 0 T))]
      LiteralNormSourceSupport.budget r ε μ V Ω :=
    Eventually.of_forall (LiteralNormSourceSupport.budget_nonneg r ε μ V Ω)
  have hi : Integrable (LiteralNormSourceSupport.budget r ε μ V Ω)
      ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    (lintegral_ofReal_ne_top_iff_integrable hm hn).mp hIfin
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      SourceRotationBudget.instantaneous r μ V Ω t ≤ S.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hSfin).mp (le_iSup (fun t : Icc (0 : ℝ) T =>
      ENNReal.ofReal (SourceRotationBudget.instantaneous r μ V Ω t)) ⟨t, ht⟩)
  have hBdd : BddAbove (SourceRotationBudget.instantaneous r μ V Ω '' Icc (0 : ℝ) T) := by
    refine ⟨S.toReal, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hpoint t ht
  have hSup : sSup (SourceRotationBudget.instantaneous r μ V Ω '' Icc (0 : ℝ) T) ≤ S.toReal := by
    apply csSup_le ⟨_, mem_image_of_mem _ (show (0 : ℝ) ∈ Icc (0 : ℝ) T from ⟨le_rfl, hT⟩)⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hpoint t ht
  have hIntNonneg : 0 ≤ ∫ t, LiteralNormSourceSupport.budget r ε μ V Ω t
      ∂((volume : Measure ℝ).restrict (Icc 0 T)) := integral_nonneg_of_ae hn
  have hInt : (∫ t in 0..T, LiteralNormSourceSupport.budget r ε μ V Ω t) = I.toReal := by
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    have he := congrArg ENNReal.toReal (ofReal_integral_eq_lintegral_ofReal hi hn)
    simpa only [ENNReal.toReal_ofReal hIntNonneg] using he
  have hTotalReal : S.toReal + I.toReal ≤ C0 := by
    simpa only [ENNReal.toReal_add hSfin hIfin] using ENNReal.toReal_le_of_le_ofReal hC0 hSI
  refine ⟨hi, hBdd, ?_, ?_, ?_, ?_⟩
  · unfold SourceRotationBudget.total
    rw [hInt]
    exact (add_le_add hSup le_rfl).trans hTotalReal
  · intro t ht
    have hh := (hpoint t ht).trans (ENNReal.toReal_le_of_le_ofReal hC0 hSle)
    simpa only [SourceRotationBudget.instantaneous, add_comm] using hh
  · rw [hInt]
    exact ENNReal.toReal_nonneg
  · rw [hInt]
    exact ENNReal.toReal_le_of_le_ofReal hC0 hIle

/-- Genuine temporal L1 and the SAME real total/bounds hold on EVERY
closed prefix, including the singleton prefix. -/
theorem bounds_on_every_prefix {T r C0 : ℝ} (_hT : 0 ≤ T) (hC0 : 0 ≤ C0)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane) (Ω : ℝ → ℝ)
    (hm : AEStronglyMeasurable (LiteralNormSourceSupport.budget r ε μ V Ω)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hb : total T r ε μ V Ω ≤ ENNReal.ofReal C0) :
    ∀ τ ∈ Icc (0 : ℝ) T,
      Integrable (LiteralNormSourceSupport.budget r ε μ V Ω)
          ((volume : Measure ℝ).restrict (Icc 0 τ)) ∧
        BddAbove (SourceRotationBudget.instantaneous r μ V Ω '' Icc (0 : ℝ) τ) ∧
        SourceRotationBudget.total τ r ε μ V Ω ≤ C0 ∧
        (∀ t ∈ Icc (0 : ℝ) τ,
          SourceExteriorNormIdentification.spatialNorm (2 * r) (centers μ) V t + |Ω t| ≤ C0) ∧
        0 ≤ (∫ t in 0..τ, LiteralNormSourceSupport.budget r ε μ V Ω t) ∧
        (∫ t in 0..τ, LiteralNormSourceSupport.budget r ε μ V Ω t) ≤ C0 := by
  intro τ hτ
  exact bounds_of_total hτ.1 hC0 ε μ V Ω
    (hm.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl hτ.2) le_rfl))
    ((total_mono hτ.2 ε μ V Ω).trans hb)

end EulerLean.Patch.ExtendedSourceRotationBudget

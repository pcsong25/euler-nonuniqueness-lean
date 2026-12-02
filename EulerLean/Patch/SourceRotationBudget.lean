import EulerLean.Patch.LiteralNormSourceSupport

/-!
# The exact supremum-plus-integral rotation budget

Source: (3.12), PDF page 24. The temporal supremum is over the actual
closed physical interval; actual continuity proves its compact finiteness
before the supremum is used. The numerical source sum bounds both the
instantaneous rotation/strain and the genuine nonnegative integral.
Actual budget integrability is retained as a certificate; source wrappers
derive it from the original transport and local field regularity.
-/

noncomputable section
namespace EulerLean.Patch.SourceRotationBudget

open Set Filter MeasureTheory Euler ClusterCorrectedTransport
open scoped Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def instantaneous (r : ℝ) (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane)
    (Ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  |Ω t| + SourceExteriorNormIdentification.spatialNorm (2 * r) (centers μ) V t

def total (T r : ℝ) (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (V : ℝ → Plane → Plane) (Ω : ℝ → ℝ) : ℝ :=
  sSup (instantaneous r μ V Ω '' Icc (0 : ℝ) T) +
    ∫ t in 0..T, LiteralNormSourceSupport.budget r ε μ V Ω t

theorem bounds_of_total {T r C0 : ℝ} (hT : 0 ≤ T) (ε : ι → ℝ)
    (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane) (Ω : ℝ → ℝ)
    (hc : ContinuousOn (instantaneous r μ V Ω) (Icc (0 : ℝ) T))
    (hi : Integrable (LiteralNormSourceSupport.budget r ε μ V Ω)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hbudget : total T r ε μ V Ω ≤ C0) :
    Integrable (LiteralNormSourceSupport.budget r ε μ V Ω)
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        SourceExteriorNormIdentification.spatialNorm (2 * r) (centers μ) V t + |Ω t| ≤ C0) ∧
      (∫ t in 0..T, LiteralNormSourceSupport.budget r ε μ V Ω t) ≤ C0 := by
  have hb : BddAbove (instantaneous r μ V Ω '' Icc (0 : ℝ) T) :=
    (isCompact_Icc.image_of_continuousOn hc).bddAbove
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hSup0 : 0 ≤ sSup (instantaneous r μ V Ω '' Icc (0 : ℝ) T) :=
    (add_nonneg (abs_nonneg (Ω 0)) ENNReal.toReal_nonneg).trans
      (le_csSup hb (mem_image_of_mem _ hzero))
  have hInt0 : 0 ≤ ∫ t in 0..T, LiteralNormSourceSupport.budget r ε μ V Ω t :=
    intervalIntegral.integral_nonneg_of_ae_restrict hT (Eventually.of_forall
      (LiteralNormSourceSupport.budget_nonneg r ε μ V Ω))
  change sSup (instantaneous r μ V Ω '' Icc (0 : ℝ) T) +
    (∫ t in 0..T, LiteralNormSourceSupport.budget r ε μ V Ω t) ≤ C0 at hbudget
  refine ⟨hi, ?_, by linarith⟩
  intro t ht
  have hle := le_csSup hb (mem_image_of_mem (instantaneous r μ V Ω) ht)
  change |Ω t| + SourceExteriorNormIdentification.spatialNorm (2 * r) (centers μ) V t ≤ _ at hle
  linarith

end EulerLean.Patch.SourceRotationBudget

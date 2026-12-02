import EulerLean.Patch.SourceMeanCenter

/-!
# True mean-centroid error in the literal finite source defect

Source PDF p.34, (4.8). This finite selected-jet algebra derives the
ACTUAL mean derivative from ALL genuine centroid jets vpt_i+e_i.
The literal relative velocity using c'=deriv(actual mean) is exactly
the relative velocity using the arithmetic mean of point velocities,
minus the arithmetic mean of the actual errors. Norms and the genuine
finite NNReal maximum give the corresponding defect inequality.

No mean ODE, derivative identity, desired W/numerical/shape estimate,
zero impulse, phase change or history construction is an input. Actual
transport/averaging consumers must supply the selected jets; this lemma
does not claim to derive PDE jets itself. Empty finite types are valid.
-/

noncomputable section
namespace EulerLean.Patch.SourceDefectMeanError
open Set Filter MeasureTheory ClusterCorrectedTransport
open scoped NNReal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pointMean (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane) : ℝ → Plane :=
  SourceMeanCenter.mean (fun i t => PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i)

theorem relative_eq (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane)
    (Ω : ℝ → ℝ) {t : ℝ} (e : ι → Plane)
    (hJets : ∀ i, HasDerivAt (centers μ i)
      (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i+e i) t) (i : ι) :
    PrescribedExteriorTransport.sourceRelativeVelocity ε μ V (SourceMeanCenter.center μ)
      (deriv (SourceMeanCenter.center μ)) Ω t i =
      PrescribedExteriorTransport.sourceRelativeVelocity ε μ V (SourceMeanCenter.center μ)
        (pointMean ε μ V) Ω t i-(Fintype.card ι : ℝ)⁻¹ • ∑ j,e j := by
  have hD : deriv (SourceMeanCenter.center μ) t =
      pointMean ε μ V t+(Fintype.card ι : ℝ)⁻¹ • ∑ j,e j := by
    change deriv (SourceMeanCenter.mean (centers μ)) t=_
    rw [(SourceMeanCenter.hasDerivAt_mean hJets).deriv,Finset.sum_add_distrib,smul_add]
    rfl
  unfold PrescribedExteriorTransport.sourceRelativeVelocity
  rw [hD]
  abel

theorem defect_le (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane)
    (Ω : ℝ → ℝ) {t : ℝ} (e : ι → Plane)
    (hJets : ∀ i, HasDerivAt (centers μ i)
      (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i+e i) t) :
    (PrescribedExteriorTransport.sourceDefect ε μ V (SourceMeanCenter.center μ)
      (deriv (SourceMeanCenter.center μ)) Ω t : ℝ) ≤
      (PrescribedExteriorTransport.sourceDefect ε μ V (SourceMeanCenter.center μ)
        (pointMean ε μ V) Ω t : ℝ)+(Fintype.card ι : ℝ)⁻¹*∑ i,‖e i‖ := by
  have hAvg : ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i,e i‖ ≤
      (Fintype.card ι : ℝ)⁻¹*∑ i,‖e i‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hComp (i : ι) :
      ‖PrescribedExteriorTransport.sourceRelativeVelocity ε μ V (SourceMeanCenter.center μ)
        (deriv (SourceMeanCenter.center μ)) Ω t i‖ ≤
      (PrescribedExteriorTransport.sourceDefect ε μ V (SourceMeanCenter.center μ)
        (pointMean ε μ V) Ω t : ℝ)+(Fintype.card ι : ℝ)⁻¹*∑ i,‖e i‖ := by
    rw [relative_eq ε μ V Ω e hJets i]
    apply (norm_sub_le _ _).trans (add_le_add _ hAvg)
    have hh : ‖PrescribedExteriorTransport.sourceRelativeVelocity ε μ V (SourceMeanCenter.center μ)
        (pointMean ε μ V) Ω t i‖₊ ≤
        PrescribedExteriorTransport.sourceDefect ε μ V (SourceMeanCenter.center μ) (pointMean ε μ V) Ω t :=
      Finset.le_sup (f := fun j : ι => ‖PrescribedExteriorTransport.sourceRelativeVelocity ε μ V
        (SourceMeanCenter.center μ) (pointMean ε μ V) Ω t j‖₊) (Finset.mem_univ i)
    exact_mod_cast hh
  have hNonneg : 0 ≤
      (PrescribedExteriorTransport.sourceDefect ε μ V (SourceMeanCenter.center μ)
        (pointMean ε μ V) Ω t : ℝ)+(Fintype.card ι : ℝ)⁻¹*∑ i,‖e i‖ := by positivity
  have hSup : PrescribedExteriorTransport.sourceDefect ε μ V (SourceMeanCenter.center μ)
      (deriv (SourceMeanCenter.center μ)) Ω t ≤ Real.toNNReal
      ((PrescribedExteriorTransport.sourceDefect ε μ V (SourceMeanCenter.center μ)
        (pointMean ε μ V) Ω t : ℝ)+(Fintype.card ι : ℝ)⁻¹*∑ i,‖e i‖) := by
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm,Real.coe_toNNReal _ hNonneg]
    exact hComp i
  have hh := NNReal.coe_le_coe.mpr hSup
  simpa only [Real.coe_toNNReal _ hNonneg] using hh

end EulerLean.Patch.SourceDefectMeanError

import EulerLean.Patch.SourceDefectMeanError
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Remote gradient and centroid averaging contributions to source defect

Source PDF p.34, (4.8). Finite algebra splits the literal point-mean-frame
relative velocity into its INTERNAL point-field residual and actual remote
velocity minus its arithmetic mean. A genuine derivative bound on ONE
CONVEX region containing ALL centroids, with the honest center-radius
bound ell, gives a remote error at most 2*M*ell by primary mean value,
genuine finite sums and the positive finite cardinal. A union of disjoint
receiver balls is insufficient for this hypothesis.

The existing true-mean error identity then bounds the ACTUAL source
finite maximum by internal residual + 2*M*ell + average actual centroid
error norms. Selected PDE jets must come from the actual transport and
averaging producers; no desired mean ODE, W/shape or numerical budget is
assumed. Nonempty finite types include both source cardinalities2and4.
-/

noncomputable section
namespace EulerLean.Patch.SourceDefectGradientSplit
open Set Filter MeasureTheory ClusterCorrectedTransport SourceDefectMeanError
open scoped NNReal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem relative_eq (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane)
    (Ω : ℝ → ℝ) (t : ℝ) (i : ι) :
    PrescribedExteriorTransport.sourceRelativeVelocity ε μ V (SourceMeanCenter.center μ)
      (pointMean ε μ V) Ω t i =
      PrescribedExteriorTransport.sourceRelativeVelocity ε μ 0 (SourceMeanCenter.center μ)
        (pointMean ε μ 0) Ω t i + V t (centers μ i t)-
        (Fintype.card ι : ℝ)⁻¹ • ∑ j,V t (centers μ j t) := by
  simp only [PrescribedExteriorTransport.sourceRelativeVelocity,pointMean,SourceMeanCenter.mean,
    PrescribedExteriorTransport.sourcePointVelocity,Pi.zero_apply,add_zero]
  rw [Finset.sum_add_distrib,smul_add]
  abel

variable [Nonempty ι]

omit [DecidableEq ι] in
private theorem mean_difference_bound (b : ι → Plane) (V : Plane → Plane) (c : Plane)
    {M ell : ℝ} {S : Set Plane} (hS : Convex ℝ S) (hmem : ∀ i,b i ∈ S)
    (hV : ∀ x ∈ S,DifferentiableAt ℝ V x) (hDV : ∀ x ∈ S,‖fderiv ℝ V x‖ ≤ M)
    (hRadius : ∀ i,‖b i-c‖ ≤ ell) :
    0 ≤ M ∧ 0 ≤ ell ∧ ∀ i,
      ‖V (b i)-(Fintype.card ι : ℝ)⁻¹ • ∑ j,V (b j)‖ ≤ 2*M*ell := by
  let i₀ : ι := Classical.choice inferInstance
  have hM : 0 ≤ M := (norm_nonneg _).trans (hDV (b i₀) (hmem i₀))
  have hell : 0 ≤ ell := (norm_nonneg _).trans (hRadius i₀)
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι).ne'
  refine ⟨hM,hell,?_⟩
  intro i
  have hPair (j : ι) : ‖V (b i)-V (b j)‖ ≤ 2*M*ell := by
    have hDist : ‖b i-b j‖ ≤ 2*ell := by
      have ht := norm_sub_le (b i-c) (b j-c)
      rw [sub_sub_sub_cancel_right] at ht
      linarith only [ht,hRadius i,hRadius j]
    have hh := (hS.norm_image_sub_le_of_norm_fderiv_le hV hDV (hmem j) (hmem i)).trans
      (mul_le_mul_of_nonneg_left hDist hM)
    exact hh.trans_eq (by ring)
  have hConst : (∑ _j : ι,V (b i))=(Fintype.card ι : ℝ) • V (b i) := by simp
  have hEq : (Fintype.card ι : ℝ)⁻¹ • ∑ j,(V (b i)-V (b j)) =
      V (b i)-(Fintype.card ι : ℝ)⁻¹ • ∑ j,V (b j) := by
    rw [Finset.sum_sub_distrib,hConst,smul_sub,smul_smul,inv_mul_cancel₀ hcard,one_smul]
  rw [←hEq,norm_smul,Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (Fintype.card ι : ℝ)⁻¹*(∑ j,‖V (b i)-V (b j)‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card ι : ℝ)⁻¹*(∑ _j : ι,2*M*ell) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hPair j) (by positivity)
    _ = 2*M*ell := by simp [nsmul_eq_mul,←mul_assoc,hcard]

theorem pointMean_defect_le (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane)
    (Ω : ℝ → ℝ) (t : ℝ) {M ell : ℝ} {S : Set Plane}
    (hS : Convex ℝ S) (hmem : ∀ i,centers μ i t ∈ S)
    (hV : ∀ x ∈ S,DifferentiableAt ℝ (V t) x)
    (hDV : ∀ x ∈ S,‖fderiv ℝ (V t) x‖ ≤ M)
    (hRadius : ∀ i,‖centers μ i t-SourceMeanCenter.center μ t‖ ≤ ell) :
    (PrescribedExteriorTransport.sourceDefect ε μ V (SourceMeanCenter.center μ)
      (pointMean ε μ V) Ω t : ℝ) ≤
      (PrescribedExteriorTransport.sourceDefect ε μ 0 (SourceMeanCenter.center μ)
        (pointMean ε μ 0) Ω t : ℝ)+2*M*ell := by
  obtain ⟨hM,hell,hMean⟩ := mean_difference_bound (fun i => centers μ i t) (V t)
    (SourceMeanCenter.center μ t) hS hmem hV hDV hRadius
  have hComp (i : ι) :
      ‖PrescribedExteriorTransport.sourceRelativeVelocity ε μ V (SourceMeanCenter.center μ)
        (pointMean ε μ V) Ω t i‖ ≤
      (PrescribedExteriorTransport.sourceDefect ε μ 0 (SourceMeanCenter.center μ)
        (pointMean ε μ 0) Ω t : ℝ)+2*M*ell := by
    rw [relative_eq ε μ V Ω t i]
    rw [add_sub_assoc]
    apply (norm_add_le _ _).trans (add_le_add _ (hMean i))
    have hh := Finset.le_sup (s := Finset.univ)
      (f := fun j : ι => ‖PrescribedExteriorTransport.sourceRelativeVelocity ε μ 0
        (SourceMeanCenter.center μ) (pointMean ε μ 0) Ω t j‖₊) (Finset.mem_univ i)
    exact_mod_cast hh
  have hNonneg : 0 ≤
      (PrescribedExteriorTransport.sourceDefect ε μ 0 (SourceMeanCenter.center μ)
        (pointMean ε μ 0) Ω t : ℝ)+2*M*ell := by positivity
  have hSup : PrescribedExteriorTransport.sourceDefect ε μ V (SourceMeanCenter.center μ)
      (pointMean ε μ V) Ω t ≤ Real.toNNReal
      ((PrescribedExteriorTransport.sourceDefect ε μ 0 (SourceMeanCenter.center μ)
        (pointMean ε μ 0) Ω t : ℝ)+2*M*ell) := by
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm,Real.coe_toNNReal _ hNonneg]
    exact hComp i
  have hh := NNReal.coe_le_coe.mpr hSup
  simpa only [Real.coe_toNNReal _ hNonneg] using hh

theorem actual_defect_le (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane)
    (Ω : ℝ → ℝ) {t : ℝ} (e : ι → Plane)
    (hJets : ∀ i, HasDerivAt (centers μ i)
      (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i+e i) t)
    {M ell : ℝ} {S : Set Plane} (hS : Convex ℝ S) (hmem : ∀ i,centers μ i t ∈ S)
    (hV : ∀ x ∈ S,DifferentiableAt ℝ (V t) x)
    (hDV : ∀ x ∈ S,‖fderiv ℝ (V t) x‖ ≤ M)
    (hRadius : ∀ i,‖centers μ i t-SourceMeanCenter.center μ t‖ ≤ ell) :
    (PrescribedExteriorTransport.sourceDefect ε μ V (SourceMeanCenter.center μ)
      (deriv (SourceMeanCenter.center μ)) Ω t : ℝ) ≤
      (PrescribedExteriorTransport.sourceDefect ε μ 0 (SourceMeanCenter.center μ)
        (pointMean ε μ 0) Ω t : ℝ)+2*M*ell+(Fintype.card ι : ℝ)⁻¹*∑ i,‖e i‖ := by
  exact (SourceDefectMeanError.defect_le ε μ V Ω e hJets).trans
    (add_le_add (pointMean_defect_le ε μ V Ω t hS hmem hV hDV hRadius) le_rfl)

end EulerLean.Patch.SourceDefectGradientSplit

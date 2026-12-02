import EulerLean.Patch.SourceMeanCenter

/-!
# Actual mean-center source defect from closed continuity only

Source PDF p.24. Actual continuous separated center paths and C0 of V
on the receiving graphs give continuous literal finite point velocities.
The actual arithmetic mean is AC and its true derivative is L1. Together
with Omega AC these produce GENUINE integrability and measurability of
the exact finite supremum source defect, not a surrogate bound.

The original SAME-flow application derives all centroid/mean regularity
from initial L1 compact data and retains the literal exterior
u minus the canonical field of the whole signed finite cluster. No
joint time infinity, Pe, field jet, mean derivative, source-defect
measurability or numerical budget certificate is assumed. Qualitative
L1 does not assert numerical source-budget smallness.
-/

noncomputable section
namespace EulerLean.Patch.SourceMeanCenterC0
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceMeanCenter
open scoped ENNReal NNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual source point velocities are continuous along the physical
centroid paths. Kernel continuity is used only away from its singularity,
as proved from the actual strict separation. -/
theorem continuousOn_sourcePointVelocity (ε : ι → ℝ) {b : ι → ℝ → Plane}
    {T ell : ℝ} (hell : 0 < ell)
    (hb : ∀ i, ContinuousOn (b i) (Icc (0 : ℝ) T))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    {V : ℝ → Plane → Plane} {S : ι → Set (ℝ × Plane)}
    (hV : ∀ i, ContinuousOn (Function.uncurry V) (S i))
    (hgraph : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, b i t) ∈ S i) (i : ι) :
    ContinuousOn (fun t => PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (Icc (0 : ℝ) T) := by
  have hpoint : ContinuousOn (fun t => V t (b i t)) (Icc (0 : ℝ) T) :=
    (hV i).comp (continuousOn_id.prodMk (hb i)) (fun t ht => hgraph t ht i)
  have hk (j : ι) (hj : j ∈ Finset.univ.erase i) :
      ContinuousOn (fun t => kernel (b i t - b j t)) (Icc (0 : ℝ) T) := by
    intro t ht
    have hn : b i t - b j t ≠ 0 := norm_pos_iff.mp (hell.trans_le (hsep t ht i j (Finset.mem_erase.mp hj).1))
    have hd : ContinuousWithinAt (fun s => b i s - b j s) (Icc (0 : ℝ) T) t := (hb i).sub (hb j) t ht
    exact (KernelGradient.hasFDerivAt_kernel hn).continuousAt.comp_continuousWithinAt
      (f := fun s => b i s - b j s) hd
  exact (continuousOn_finsetSum _ (fun j hj => (hk j hj).const_smul (ε j))).add hpoint

/-- The ACTUAL source finite maximum with c equal to the true arithmetic
mean and a equal to its literal derivative is genuinely integrable. No
defect measurability or integrated budget is an input. -/
theorem integrable_sourceDefect (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {T ell : ℝ}
    (hT : 0 < T) (hell : 0 < ell)
    (hb : ∀ i, AbsolutelyContinuousOnInterval (centers μ i) 0 T)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    {V : ℝ → Plane → Plane} {S : ι → Set (ℝ × Plane)}
    (hV : ∀ i, ContinuousOn (Function.uncurry V) (S i))
    (hgraph : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, centers μ i t) ∈ S i) :
    Integrable (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
      (center μ) (deriv (center μ)) Ω t : ℝ)) ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  let τ := (volume : Measure ℝ).restrict (Icc 0 T)
  let W := PrescribedExteriorTransport.sourceRelativeVelocity ε μ V (center μ) (deriv (center μ)) Ω
  have hc (i : ι) : ContinuousOn (centers μ i) (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using (hb i).continuousOn
  have hcc : ContinuousOn (center μ) (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using (absolutelyContinuous_center hb).continuousOn
  have hΩc : ContinuousOn Ω (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using hΩ.continuousOn
  have hp (i : ι) := continuousOn_sourcePointVelocity ε hell
    (fun j => (hb j).continuousOn.mono Icc_subset_uIcc) hsep hV hgraph i
  have hd := integrable_deriv_center hT hb
  have hperp : Continuous (perp : Plane → Plane) := continuous_const.mul continuous_id
  have hrot (i : ι) : ContinuousOn (fun t => Ω t • perp (centers μ i t - center μ t)) (Icc (0 : ℝ) T) :=
    hΩc.smul (hperp.comp_continuousOn ((hc i).sub hcc))
  have hWi (i : ι) : Integrable (fun t => W t i) τ := by
    exact ((hp i).integrableOn_compact isCompact_Icc |>.sub hd).sub
      ((hrot i).integrableOn_compact isCompact_Icc)
  have hsup (s : Finset ι) : AEStronglyMeasurable
      (fun t => s.sup (fun i => ‖W t i‖₊)) τ := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (⊥ : ℝ≥0)) τ)
    | @insert i s hi ih =>
      convert! (hWi i).aestronglyMeasurable.nnnorm.sup ih using 1
      funext t
      simp only [Finset.sup_insert, Pi.sup_apply]
  have hmeas : AEStronglyMeasurable
      (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V (center μ) (deriv (center μ)) Ω t : ℝ)) τ :=
    continuous_subtype_val.comp_aestronglyMeasurable (hsup Finset.univ)
  have hsum : Integrable (fun t => ∑ i, ‖W t i‖) τ :=
    integrable_finsetSum _ (fun i _ => (hWi i).norm)
  apply hsum.mono' hmeas
  filter_upwards [] with t
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  have hle : Finset.univ.sup (fun i => ‖W t i‖₊) ≤ ∑ i, ‖W t i‖₊ :=
    Finset.sup_le (fun i _ => Finset.single_le_sum
      (fun j _ => show 0 ≤ ‖W t j‖₊ from bot_le) (Finset.mem_univ i))
  change ((Finset.univ.sup fun i => ‖W t i‖₊ : ℝ≥0) : ℝ) ≤ ∑ i, ‖W t i‖
  have hh := NNReal.coe_le_coe.mpr hle
  simpa only [NNReal.coe_sum, coe_nnnorm] using hh

/-- SAME physical transport derives the actual mean and literal source W data.
No numerical budget bound is inferred from its genuine L1 certificate. -/
theorem transported_source_data (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane} {T ell : ℝ} (hT : 0 < T) (hell : 0 < ell)
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    {S : ι → Set (ℝ × Plane)}
    (hV : ∀ i, ContinuousOn (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (S i))
    (hgraph : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, centers μ i t) ∈ S i) :
    (∀ i, AbsolutelyContinuousOnInterval (centers μ i) 0 T) ∧
      AbsolutelyContinuousOnInterval (center μ) 0 T ∧
      ContinuousOn (center μ) (Icc (0 : ℝ) T) ∧
      Integrable (deriv (center μ)) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (center μ) ((Fintype.card ι : ℝ)⁻¹ • ∑ i, centroidRate (μ i) u t) t ∧
        deriv (center μ) t = (Fintype.card ι : ℝ)⁻¹ • ∑ i, centroidRate (μ i) u t) ∧
      (∀ i, ContinuousOn (fun t => PrescribedExteriorTransport.sourcePointVelocity ε (centers μ)
        (ClusterVarianceDynamics.exteriorField ε μ u) t i) (Icc (0 : ℝ) T)) ∧
      AEStronglyMeasurable (fun t => (PrescribedExteriorTransport.sourceDefect ε μ
        (ClusterVarianceDynamics.exteriorField ε μ u) (center μ) (deriv (center μ)) Ω t : ℝ))
          ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable (fun t => (PrescribedExteriorTransport.sourceDefect ε μ
        (ClusterVarianceDynamics.exteriorField ε μ u) (center μ) (deriv (center μ)) Ω t : ℝ))
          ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  have hcent (i : ι) := IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
    (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed
  have hb (i : ι) : AbsolutelyContinuousOnInterval (centers μ i) 0 T := (hcent i).2.1
  have hMean := absolutelyContinuous_center hb
  have hMeanC : ContinuousOn (center μ) (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using hMean.continuousOn
  have hPoint (i : ι) := continuousOn_sourcePointVelocity ε hell
    (fun j => (hb j).continuousOn.mono Icc_subset_uIcc) hsep hV hgraph i
  have hW := integrable_sourceDefect ε hT hell hb hsep hΩ hV hgraph
  refine ⟨hb,hMean,hMeanC,integrable_deriv_center hT hb,?_,hPoint,hW.aestronglyMeasurable,hW⟩
  filter_upwards [ae_all_iff.mpr fun i => (hcent i).2.2.1] with t ht
  have hm := hasDerivAt_mean ht
  exact ⟨hm,hm.deriv⟩

end EulerLean.Patch.SourceMeanCenterC0

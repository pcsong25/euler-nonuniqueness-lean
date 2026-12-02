import EulerLean.Patch.SourceNormLocalization
import EulerLean.Patch.LiteralNormSourceSupport
import EulerLean.Foundation.KernelIntegrability
import Mathlib.Topology.Order.IsLUB
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Source coefficient measurability without a support stop

Actual jointly AE measurable densities have AE measurable totalized
centroids, without a first-moment integrability or centroid-continuity
assumption. Continuous local fields are evaluated using a genuine
measurable zero extension. Countable dense offsets identify each actual
compact norm maximum; local smoothness proves finiteness before its
identification with the literal open-ball essential norm.

No global original velocity, future support, centroid AC or coefficient
integrability is assumed. This module proves measurability only; a
separate genuine finite cost hypothesis is needed to infer integrability.
-/

noncomputable section
namespace EulerLean.Patch.SourceCoefficientMeasurability

open Set Filter MeasureTheory Euler ClusterCorrectedTransport MaterialStreamHessian
open scoped ENNReal NNReal Topology

theorem centroid_aestronglyMeasurable {T : ℝ} {μ : ℝ → Plane → ℝ}
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
    AEStronglyMeasurable (TransportMoment.centroid μ)
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  have hx : AEStronglyMeasurable (fun p : ℝ × Plane => p.2)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) :=
    measurable_snd.aestronglyMeasurable
  exact (hμ.smul hx).integral_prod_right'

theorem local_evaluation_aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure ℝ} {S : Set (ℝ × Plane)} {F : ℝ × Plane → E}
    (hS : IsOpen S) (hF : ContinuousOn F S) {g : ℝ → ℝ × Plane}
    (hg : AEMeasurable g ν) (hmem : ∀ᵐ t ∂ν, g t ∈ S) :
    AEStronglyMeasurable (fun t => F (g t)) ν := by
  classical
  have hExt : Measurable (S.piecewise F (fun _ => 0)) :=
    hF.measurable_piecewise continuousOn_const hS.measurableSet
  apply (hExt.comp_aemeasurable hg).aestronglyMeasurable.congr
  filter_upwards [hmem] with t ht
  exact piecewise_eq_of_mem S F (fun _ => 0) ht

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem mean_center_aestronglyMeasurable {T : ℝ} {μ : ι → ℝ → Plane → ℝ}
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
    AEStronglyMeasurable (SourceMeanCenter.center μ)
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  convert!
    (Finset.aestronglyMeasurable_sum Finset.univ
      (fun i _ => centroid_aestronglyMeasurable (hμ i))).const_smul ((Fintype.card ι : ℝ)⁻¹) using 1
  funext t
  simp only [SourceMeanCenter.center, SourceMeanCenter.mean, centers,
    CorrectedEnergyStatic.center, TransportMoment.centroid, Finset.sum_apply, Pi.smul_apply]

theorem sourcePointVelocity_aestronglyMeasurable (ε : ι → ℝ) {T : ℝ}
    {b : ι → ℝ → Plane}
    (hb : ∀ i, AEStronglyMeasurable (b i) ((volume : Measure ℝ).restrict (Icc 0 T)))
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContinuousOn (Function.uncurry V) S)
    (hgraph : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, b i t) ∈ S) (i : ι) :
    AEStronglyMeasurable (fun t => PrescribedExteriorTransport.sourcePointVelocity ε b V t i)
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  have hp := local_evaluation_aestronglyMeasurable hS hV
    (measurable_id.aemeasurable.prodMk (hb i).aemeasurable)
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hgraph t ht i)
  have hk (j : ι) : AEStronglyMeasurable (fun t => ε j • kernel (b i t - b j t))
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
    have hm : AEMeasurable (fun t => kernel (b i t - b j t))
        ((volume : Measure ℝ).restrict (Icc 0 T)) :=
      measurable_kernel.comp_aemeasurable ((hb i).sub (hb j)).aemeasurable
    convert! hm.aestronglyMeasurable.const_smul (ε j) using 1
  convert! (Finset.aestronglyMeasurable_sum (Finset.univ.erase i) (fun j _ => hk j)).add hp using 1
  funext t
  simp only [PrescribedExteriorTransport.sourcePointVelocity, Finset.sum_apply, Pi.add_apply]
  rfl

/-- A countable dense subset replaces the uncountable compact supremum.
Its finite value is independently guaranteed by each continuous slice. -/
theorem coefficient_aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {r T : ℝ} {b : ι → ℝ → Plane}
    {F : ι → ℝ → Plane → E}
    (hcont : ∀ i (t : ℝ), t ∈ Icc (0 : ℝ) T →
      Continuous (fun z : Metric.closedBall (0 : Plane) r => F i t (b i t + z)))
    (hmeas : ∀ i (z : Metric.closedBall (0 : Plane) r),
      AEStronglyMeasurable (fun t => F i t (b i t + z)) ((volume : Measure ℝ).restrict (Icc 0 T))) :
    AEStronglyMeasurable (SourceExteriorNormRegularity.coefficient r b F)
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Metric.closedBall (0 : Plane) r)
  have : Countable D := hDc.to_subtype
  have hi (i : ι) : AEStronglyMeasurable
      (fun t => sSup (Set.range (fun z : Metric.closedBall (0 : Plane) r => ‖F i t (b i t + z)‖₊)))
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
    have hm := (AEMeasurable.iSup (fun z : D => (hmeas i z).aemeasurable.nnnorm)).aestronglyMeasurable
    apply hm.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hDd.ciSup' (hcont i t ht).nnnorm
  have hsup (s : Finset ι) : AEStronglyMeasurable
      (fun t => s.sup (fun i => sSup (Set.range
        (fun z : Metric.closedBall (0 : Plane) r => ‖F i t (b i t + z)‖₊))))
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (⊥ : ℝ≥0)) _)
    | @insert i s hiS ih =>
      convert! (hi i).sup ih using 1
      funext t
      simp only [Finset.sup_insert, Pi.sup_apply]
  exact NNReal.continuous_coe.comp_aestronglyMeasurable (hsup Finset.univ)

omit [Fintype ι] [DecidableEq ι] in
theorem offset_evaluation_aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {r T : ℝ} {b : ι → ℝ → Plane}
    (hb : ∀ i, AEStronglyMeasurable (b i) ((volume : Measure ℝ).restrict (Icc 0 T)))
    {F : ℝ × Plane → E} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hF : ContinuousOn F S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, x ∈ Metric.closedBall (b j t) r → (t, x) ∈ S)
    (j : ι) (z : Metric.closedBall (0 : Plane) r) :
    AEStronglyMeasurable (fun t => F (t, b j t + z))
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  apply local_evaluation_aestronglyMeasurable hS hF
    (measurable_id.aemeasurable.prodMk ((hb j).aemeasurable.add_const (z : Plane)))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  apply hTube t ht j
  simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using z.property

theorem norms_aestronglyMeasurable {r T : ℝ} (hr : 0 < r) (ε : ι → ℝ)
    {b : ι → ℝ → Plane}
    (hb : ∀ i, AEStronglyMeasurable (b i) ((volume : Measure ℝ).restrict (Icc 0 T)))
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, x ∈ Metric.closedBall (b j t) r → (t, x) ∈ S) :
    AEStronglyMeasurable (SourceExteriorNormIdentification.spatialNorm r b V)
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AEStronglyMeasurable (SourceExteriorNormIdentification.materialNorm r ε b V)
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AEStronglyMeasurable (SourceExteriorNormIdentification.hessianNorm r b V)
        ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  have hJ := SourceExteriorNormRegularity.contDiffOn_spatialJacobian hS hV
  have hDJ := (contDiffOn_infty_iff_fderiv_of_isOpen hS).mp hJ
  have hH := SourceExteriorNormRegularity.continuousOn_spatialHessian hS hV
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
    SourceExteriorNormIdentification.field_continuity ε hS hV (hTube t ht)
  have hOff (t : ℝ) (j : ι) (z : Metric.closedBall (0 : Plane) r) :
      b j t + z ∈ Metric.closedBall (b j t) r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using z.property
  have hA : AEStronglyMeasurable (SourceExteriorNormRegularity.spatialNorm r b V)
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
    apply coefficient_aestronglyMeasurable
    · intro j t ht
      exact ((hc t ht).1 j).comp_continuous (continuous_const.add continuous_subtype_val) (hOff t j)
    · intro j z
      exact offset_evaluation_aestronglyMeasurable hb hS hJ.continuousOn hTube j z
  have hHmeas : AEStronglyMeasurable (SourceExteriorNormRegularity.hessianNorm r b V)
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
    apply coefficient_aestronglyMeasurable
    · intro j t ht
      exact ((hc t ht).2.2 j).comp_continuous (continuous_const.add continuous_subtype_val) (hOff t j)
    · intro j z
      exact offset_evaluation_aestronglyMeasurable hb hS hH hTube j z
  have hgraph : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, b i t) ∈ S :=
    fun t ht i => hTube t ht i _ (Metric.mem_closedBall_self hr.le)
  have hPoint (i : ι) := sourcePointVelocity_aestronglyMeasurable ε hb hS hV.continuousOn hgraph i
  have hB : AEStronglyMeasurable (SourceExteriorSourceNorms.materialNorm r ε b V)
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
    apply coefficient_aestronglyMeasurable
    · intro ij t ht
      exact ((hc t ht).2.1 ij.1 ij.2).comp_continuous
        (continuous_const.add continuous_subtype_val) (hOff t ij.2)
    · intro ij z
      have hEval : Continuous (fun q :
          ((ℝ × Plane) →L[ℝ] (Plane →L[ℝ] Plane)) × (ℝ × Plane) => q.1 q.2) :=
        continuous_fst.clm_apply continuous_snd
      exact hEval.comp_aestronglyMeasurable
        ((offset_evaluation_aestronglyMeasurable hb hS hDJ.2.continuousOn hTube ij.2 z).prodMk
          (aestronglyMeasurable_const.prodMk (hPoint ij.1)))
  have hEq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
    SourceExteriorNormIdentification.norms_eq_closed hr ε hS hV (hTube t ht)
  refine ⟨hA.congr ?_, hB.congr ?_, hHmeas.congr ?_⟩
  · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht => (hEq t ht).1.symm
  · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht => (hEq t ht).2.1.symm
  · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht => (hEq t ht).2.2.symm

theorem sourceDefect_aestronglyMeasurable (ε : ι → ℝ) {T : ℝ} (hT : 0 ≤ T)
    {μ : ι → ℝ → Plane → ℝ}
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContinuousOn (Function.uncurry V) S)
    (hgraph : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, centers μ i t) ∈ S) :
    AEStronglyMeasurable (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
      (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ))
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  let τ := (volume : Measure ℝ).restrict (Icc 0 T)
  let W := PrescribedExteriorTransport.sourceRelativeVelocity ε μ V
    (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω
  have hb (i : ι) : AEStronglyMeasurable (centers μ i) τ :=
    centroid_aestronglyMeasurable (hμ i)
  have hc : AEStronglyMeasurable (SourceMeanCenter.center μ) τ :=
    mean_center_aestronglyMeasurable hμ
  have hd : AEStronglyMeasurable (deriv (SourceMeanCenter.center μ)) τ :=
    aestronglyMeasurable_deriv _ _
  have hΩc : ContinuousOn Ω (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT] using hΩ.continuousOn
  have hΩm : AEStronglyMeasurable Ω τ := hΩc.aestronglyMeasurable measurableSet_Icc
  have hperp : Continuous (perp : Plane → Plane) := continuous_const.mul continuous_id
  have hWi (i : ι) : AEStronglyMeasurable (fun t => W t i) τ :=
    ((sourcePointVelocity_aestronglyMeasurable ε hb hS hV hgraph i).sub hd).sub
      (hΩm.smul (hperp.comp_aestronglyMeasurable ((hb i).sub hc)))
  have hsup (s : Finset ι) : AEStronglyMeasurable (fun t => s.sup (fun i => ‖W t i‖₊)) τ := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (⊥ : ℝ≥0)) τ)
    | @insert i s hi ih =>
      convert! (hWi i).nnnorm.sup ih using 1
      funext t
      simp only [Finset.sup_insert, Pi.sup_apply]
  exact NNReal.continuous_coe.comp_aestronglyMeasurable (hsup Finset.univ)

theorem source_data_aestronglyMeasurable {κ : Type*} [Fintype κ] [LinearOrder κ] {r T : ℝ}
    (hr : 0 < r) (hT : 0 ≤ T) (ε : κ → ℝ) {μ : κ → ℝ → Plane → ℝ}
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x,
      x ∈ Metric.closedBall (centers μ j t) (2 * r) → (t, x) ∈ S) :
    (∀ i, AEStronglyMeasurable (centers μ i) ((volume : Measure ℝ).restrict (Icc 0 T))) ∧
      AEStronglyMeasurable (SourceMeanCenter.center μ) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AEStronglyMeasurable (deriv (SourceMeanCenter.center μ)) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AEStronglyMeasurable (SourceExteriorNormIdentification.spatialNorm (2 * r) (centers μ) V)
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AEStronglyMeasurable (SourceExteriorNormIdentification.materialNorm (2 * r) ε (centers μ) V)
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AEStronglyMeasurable (SourceExteriorNormIdentification.hessianNorm (2 * r) (centers μ) V)
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AEStronglyMeasurable (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
        (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t : ℝ))
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AEStronglyMeasurable (LiteralNormSourceSupport.budget r ε μ V Ω)
        ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  have hb (i : κ) := centroid_aestronglyMeasurable (hμ i)
  obtain ⟨hA, hB, hH⟩ := norms_aestronglyMeasurable (by positivity : 0 < 2 * r) ε hb hS hV hTube
  have hgraph : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, centers μ i t) ∈ S :=
    fun t ht i => hTube t ht i _ (Metric.mem_closedBall_self (by positivity))
  have hW := sourceDefect_aestronglyMeasurable ε hT hμ hΩ hS hV.continuousOn hgraph
  refine ⟨hb, mean_center_aestronglyMeasurable hμ, aestronglyMeasurable_deriv _ _, hA, hB, hH, hW, ?_⟩
  dsimp only [LiteralNormSourceSupport.budget, RotationCost.budget]
  convert! ((((hA.add hB).add hH).add (hH.pow 2)).add
    (aestronglyMeasurable_deriv Ω ((volume : Measure ℝ).restrict (Icc 0 T))).norm).add hW using 1

end EulerLean.Patch.SourceCoefficientMeasurability

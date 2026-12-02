/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
import EulerLean.Imported.LeanPDE.JointRepresentativeFubini
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Order.ProjIcc

/-! Exact pinned product-L2 section reconstruction.
Read-only LeanPDE revision188c7213dc6d05ac2eb37bfaa612fac638d51d4e.
Original SectionReconstruction132 ef8b0177, Distance52 3c9ad51e,
JointRepresentative65 4fd9655b and Fubini148 78f495b5.
Original SHA256 values at that exact revision:
* SectionReconstruction.lean: ef8b017703244775f410c730230316f40e92ab16261f79105e079d9103ef6221
* StronglyMeasurable/Distance.lean: 3c9ad51e3efb3adeb76b14bfdd74d87a604fe6ed39605e309ad66ee47f73f425
* Lp/JointRepresentative.lean: 4fd9655bc23a75d9c4afcfa9ef7b55b372a1dc21b049ba161549b05870a49488
* Lp/Fubini.lean: 78f495b5a55294f125a8314bc05b8eec8f75fb2487005a98d1196be71cf2d9f0
Exact theorem types and mathematical proof mechanism retained. Module/public
syntax, imports, unrelated joint/pi theorems and visibility are adapted;
locked4.33 uses aemeasurable_pi_iff.mpr for AEMeasurable.of_eval
and dif_pos for dite_eq_left, without changing mathematical terms.
Only the INNER measure is s-finite. ProductL2 membership derives actual AE
section membership and class-valued measurability through countable distances.
Genuine squared-norm integrability precedes Fubini and exact norm recovery.
No time continuity or section/class measurability oracle is an input.
Full Apache2 license: LICENSES/LeanPDE-Apache-2.0.txt. -/
noncomputable section
open Filter TopologicalSpace unitInterval
open scoped ENNReal MeasureTheory
namespace MeasureTheory

private theorem aestronglyMeasurable_of_aemeasurable_dist
    {α X : Type*} [MeasurableSpace α] [MetricSpace X] [SeparableSpace X] [Nonempty X]
    {μ : Measure α} {f : α → X}
    (hdist : ∀ x : X, AEMeasurable (fun t ↦ dist (f t) x) μ) :
    AEStronglyMeasurable f μ := by
  have hcube : AEStronglyMeasurable
      (fun t n ↦ Metric.PiNatEmbed.distDenseSeq X n (f t)) μ := by
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_pi_iff.mpr
    intro n
    exact continuous_projIcc.measurable.comp_aemeasurable (hdist (denseSeq X n))
  have hembed := (Metric.PiNatEmbed.isUniformEmbedding_embed
    (Metric.PiNatEmbed.injective_distDenseSeq (X := X))).isEmbedding
  have hlift : AEStronglyMeasurable
      (fun t ↦ Metric.PiNatEmbed.toPiNat (f t) :
        α → Metric.PiNatEmbed X (fun _ : ℕ ↦ I) (Metric.PiNatEmbed.distDenseSeq X)) μ :=
    hembed.aestronglyMeasurable_comp_iff.mp hcube
  exact Metric.PiNatEmbed.continuous_distDenseSeq_inv.comp_aestronglyMeasurable hlift

section RealFubini

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite ν]

/-- Tonelli gives one-sided Fubini for a nonnegative integrable real function,
without any finiteness assumption on the outer measure. -/
private theorem integral_prod_nonneg {f : α × β → ℝ}
    (hf : Integrable f (μ.prod ν)) (hnonneg : 0 ≤ᵐ[μ.prod ν] f) :
    (∫ z, f z ∂μ.prod ν) = ∫ t, ∫ x, f (t, x) ∂ν ∂μ := by
  have hsections : ∀ᵐ t ∂μ, Integrable (fun x ↦ f (t, x)) ν :=
    ((integrable_prod_iff hf.aestronglyMeasurable).1 hf).1
  have hnonneg_sections : ∀ᵐ t ∂μ, 0 ≤ᵐ[ν] fun x ↦ f (t, x) :=
    Measure.ae_ae_of_ae_prod hnonneg
  have hnonneg_integrals : 0 ≤ᵐ[μ] fun t ↦ ∫ x, f (t, x) ∂ν :=
    hnonneg_sections.mono fun _ ht ↦ integral_nonneg_of_ae ht
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnonneg_integrals
      hf.aestronglyMeasurable.integral_prod_right']
  congr 1
  rw [lintegral_prod _ hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [hsections, hnonneg_sections] with t ht htnonneg
  exact (ofReal_integral_eq_lintegral_ofReal ht htnonneg).symm

/-- An integrable real function on a product has the indicated iterated integral.
Only the inner measure is s-finite; the outer measure is arbitrary. The proof applies
Tonelli to the positive and negative parts, without interchanging the measures. -/
private theorem integral_prod_real (f : α × β → ℝ) (hf : Integrable f (μ.prod ν)) :
    (∫ z, f z ∂μ.prod ν) = ∫ t, ∫ x, f (t, x) ∂ν ∂μ := by
  have hfneg : Integrable (fun z ↦ (Real.toNNReal (-f z) : ℝ)) (μ.prod ν) := by
    simpa only [Pi.neg_apply] using hf.neg.real_toNNReal
  rw [integral_eq_integral_pos_part_sub_integral_neg_part hf,
    integral_prod_nonneg hf.real_toNNReal
      (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _),
    integral_prod_nonneg hfneg
      (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _),
    ← integral_sub hf.real_toNNReal.integral_prod_left hfneg.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [((integrable_prod_iff hf.aestronglyMeasurable).1 hf).1] with t ht
  exact (integral_eq_integral_pos_part_sub_integral_neg_part ht).symm
end RealFubini

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β}

private theorem Lp.norm_eq_of_ae_eq_L2_sections [SFinite ν]
    (u : Lp (Lp E 2 ν) 2 μ) (U : Lp E 2 (μ.prod ν))
    (hsection : ∀ᵐ t ∂μ, (fun x ↦ U (t, x)) =ᵐ[ν] (u t : β → E)) :
    ‖U‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg U) (norm_nonneg u)).1
  rw [Lp.norm_sq_eq_integral_norm_sq U, Lp.norm_sq_eq_integral_norm_sq u,
    integral_prod_real _ ((Lp.memLp U).norm.integrable_sq)]
  apply integral_congr_ae
  filter_upwards [hsection] with t ht
  calc
    (∫ x, ‖U (t, x)‖ ^ 2 ∂ν) = ∫ x, ‖(u t) x‖ ^ 2 ∂ν :=
      integral_congr_ae (ht.fun_comp fun v : E ↦ ‖v‖ ^ 2)
    _ = ‖u t‖ ^ 2 := (Lp.norm_sq_eq_integral_norm_sq (u t)).symm

private theorem dist_sq_eq_integral_of_ae_eq
    (u v : Lp E 2 ν) {f : β → E} (hf : f =ᵐ[ν] (u : β → E)) :
    dist u v ^ 2 = ∫ x, ‖f x - v x‖ ^ 2 ∂ν := by
  rw [dist_eq_norm, Lp.norm_sq_eq_integral_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v, hf] with x hsub hx
  rw [hsub, hx, Pi.sub_apply]

variable [SFinite ν]

/-- Every product-space L² function has an Bochner L² class of spatial sections,
provided the spatial L² space is separable. Slice membership and strong measurability
of the section map are derived from product L² membership. The reconstructed class has
exactly the product L² norm; its representative is specified only almost everywhere. -/
theorem MemLp.exists_L2_sections [SeparableSpace (Lp E 2 ν)]
    {U : α × β → E} (hU : MemLp U 2 (μ.prod ν)) :
    ∃ u : Lp (Lp E 2 ν) 2 μ,
      (∀ᵐ t ∂μ, (fun x ↦ U (t, x)) =ᵐ[ν] (u t : β → E)) ∧
      ‖u‖ = ‖hU.toLp U‖ := by
  classical
  have hsq : Integrable (fun z ↦ ‖U z‖ ^ 2) (μ.prod ν) :=
    hU.norm.integrable_sq
  have hslices : ∀ᵐ t ∂μ, MemLp (fun x ↦ U (t, x)) 2 ν := by
    filter_upwards [hU.aestronglyMeasurable.prodMk_left,
      ((integrable_prod_iff hsq.aestronglyMeasurable).mp hsq).1] with t ht htsq
    exact (memLp_two_iff_integrable_sq_norm ht).mpr htsq
  let v (t : α) : Lp E 2 ν :=
    if ht : MemLp (fun x ↦ U (t, x)) 2 ν then ht.toLp (fun x ↦ U (t, x)) else 0
  have hvsec : ∀ᵐ t ∂μ, (fun x ↦ U (t, x)) =ᵐ[ν] (v t : β → E) := by
    filter_upwards [hslices] with t ht
    dsimp only [v]
    rw [dif_pos ht]
    exact ht.coeFn_toLp.symm
  have hvmeas : AEStronglyMeasurable v μ := by
    apply aestronglyMeasurable_of_aemeasurable_dist
    intro w
    have hw : AEStronglyMeasurable (fun z : α × β ↦ w z.2) (μ.prod ν) :=
      ((Lp.stronglyMeasurable w).comp_measurable measurable_snd).aestronglyMeasurable
    have hdist : AEMeasurable
        (fun t ↦ √(∫ x, ‖U (t, x) - w x‖ ^ 2 ∂ν)) μ :=
      ((hU.aestronglyMeasurable.sub hw).norm.pow 2).integral_prod_right'.aemeasurable.sqrt
    apply hdist.congr
    filter_upwards [hvsec] with t ht
    rw [← dist_sq_eq_integral_of_ae_eq (v t) w ht, Real.sqrt_sq dist_nonneg]
  have hvnorm : (fun t ↦ ∫ x, ‖U (t, x)‖ ^ 2 ∂ν) =ᵐ[μ] fun t ↦ ‖v t‖ ^ 2 := by
    filter_upwards [hvsec] with t ht
    calc
      (∫ x, ‖U (t, x)‖ ^ 2 ∂ν) = ∫ x, ‖(v t) x‖ ^ 2 ∂ν :=
        integral_congr_ae (ht.fun_comp fun y : E ↦ ‖y‖ ^ 2)
      _ = ‖v t‖ ^ 2 := (Lp.norm_sq_eq_integral_norm_sq (v t)).symm
  have hv : MemLp v 2 μ :=
    (memLp_two_iff_integrable_sq_norm hvmeas).mpr
      (hsq.integral_prod_left.congr hvnorm)
  have hsection : ∀ᵐ t ∂μ,
      (fun x ↦ U (t, x)) =ᵐ[ν] ((hv.toLp v) t : β → E) := by
    filter_upwards [hvsec, hv.coeFn_toLp] with t ht hvt
    rw [hvt]
    exact ht
  refine ⟨hv.toLp v, hsection, ?_⟩
  refine (Lp.norm_eq_of_ae_eq_L2_sections (hv.toLp v) (hU.toLp U) ?_).symm
  have htoLp : ∀ᵐ t ∂μ,
      (fun x ↦ (hU.toLp U) (t, x)) =ᵐ[ν] fun x ↦ U (t, x) :=
    Measure.ae_ae_of_ae_prod hU.coeFn_toLp
  filter_upwards [htoLp, hsection] with t ht hs
  exact Filter.EventuallyEq.trans ht hs

end MeasureTheory

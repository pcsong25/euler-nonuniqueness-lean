import EulerLean.Patch.PrescribedExteriorTransport
import EulerLean.Patch.CompactLabelScalarMaximum
import EulerLean.Patch.IntervalCentroidTransport
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The actual mean center and measurable source rotation defect

Source: Lemma3.2, PDF page24. The path c is the literal arithmetic mean
of the actual component centroids. Genuine AC proves its AC and actual
a.e. derivative formula. Primary derivative measurability and actual AC
integrability apply to its literal derivative. The prescribed exterior
field is smooth only on the given neighborhood of the center graphs.
Separation makes each actual point-kernel path continuous. No source
defect measurability, regularity or budget bound is supplied as an oracle.
-/

noncomputable section
namespace EulerLean.Patch.SourceMeanCenter

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open scoped ENNReal NNReal Topology

variable {ι : Type*} [Fintype ι]

def mean (b : ι → ℝ → Plane) (t : ℝ) : Plane :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, b i t

def center (μ : ι → ℝ → Plane → ℝ) : ℝ → Plane := mean (centers μ)

theorem absolutelyContinuous_mean {b : ι → ℝ → Plane} {T : ℝ}
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T) :
    AbsolutelyContinuousOnInterval (mean b) 0 T := by
  classical
  have hs (s : Finset ι) : AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, b i t) 0 T := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0 : Plane))).contDiffOn.absolutelyContinuousOnInterval
    | @insert i s hi ih =>
      convert! (hb i).add ih using 1
      funext t
      simp only [Finset.sum_insert hi, Pi.add_apply]
  exact AbsolutelyContinuousOnInterval.const_smul (Fintype.card ι : ℝ)⁻¹ (hs Finset.univ)

theorem hasDerivAt_mean {b : ι → ℝ → Plane} {db : ι → Plane} {t : ℝ}
    (hb : ∀ i, HasDerivAt (b i) (db i) t) :
      HasDerivAt (mean b) ((Fintype.card ι : ℝ)⁻¹ • ∑ i, db i) t := by
  have hs : HasDerivAt (fun s => ∑ i, b i s) (∑ i, db i) t :=
    HasDerivAt.fun_sum (fun i _ => hb i)
  convert! HasDerivAt.const_smul (Fintype.card ι : ℝ)⁻¹ hs using 1

theorem deriv_mean_ae {b : ι → ℝ → Plane} {T : ℝ} (hT : 0 ≤ T)
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (mean b) ((Fintype.card ι : ℝ)⁻¹ • ∑ i, deriv (b i) t) t ∧
      deriv (mean b) t = (Fintype.card ι : ℝ)⁻¹ • ∑ i, deriv (b i) t := by
  have hd (i : ι) : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (b i) (deriv (b i) t) t := by
    filter_upwards [(hb i).boundedVariationOn.ae_differentiableAt_of_mem_uIcc.filter_mono
      (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (ht (by simpa only [uIcc_of_le hT] using Ioo_subset_Icc_self htm)).hasDerivAt
  filter_upwards [ae_all_iff.mpr hd] with t ht
  exact ⟨hasDerivAt_mean ht, (hasDerivAt_mean ht).deriv⟩

theorem absolutelyContinuous_center {μ : ι → ℝ → Plane → ℝ} {T : ℝ}
    (hb : ∀ i, AbsolutelyContinuousOnInterval (centers μ i) 0 T) :
    AbsolutelyContinuousOnInterval (center μ) 0 T := absolutelyContinuous_mean hb

theorem aestronglyMeasurable_deriv_center (μ : ι → ℝ → Plane → ℝ) (T : ℝ) :
    AEStronglyMeasurable (deriv (center μ)) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
  aestronglyMeasurable_deriv _ _

theorem integrable_deriv_center {μ : ι → ℝ → Plane → ℝ} {T : ℝ} (hT : 0 < T)
    (hb : ∀ i, AbsolutelyContinuousOnInterval (centers μ i) 0 T) :
    Integrable (deriv (center μ)) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
  (integrable_norm_iff (aestronglyMeasurable_deriv_center μ T)).mp
    (CompactLabelScalarMaximum.integrable_norm_deriv hT (absolutelyContinuous_center hb))

variable [DecidableEq ι]

/-- Actual source point velocities are continuous along the physical
centroid paths. Kernel continuity is used only away from its singularity,
as proved from the actual strict separation. -/
theorem continuousOn_sourcePointVelocity (ε : ι → ℝ) {b : ι → ℝ → Plane}
    {T ell : ℝ} (hT : 0 ≤ T) (hell : 0 < ell)
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hgraph : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, b i t) ∈ S) (i : ι) :
    ContinuousOn (fun t => PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (Icc (0 : ℝ) T) := by
  have hc (j : ι) : ContinuousOn (b j) (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT] using (hb j).continuousOn
  have hpoint : ContinuousOn (fun t => V t (b i t)) (Icc (0 : ℝ) T) :=
    hV.continuousOn.comp (continuousOn_id.prodMk (hc i)) (fun t ht => hgraph t ht i)
  have hk (j : ι) (hj : j ∈ Finset.univ.erase i) :
      ContinuousOn (fun t => kernel (b i t - b j t)) (Icc (0 : ℝ) T) := by
    intro t ht
    have hn : b i t - b j t ≠ 0 := norm_pos_iff.mp (hell.trans_le (hsep t ht i j (Finset.mem_erase.mp hj).1))
    have hd : ContinuousWithinAt (fun s => b i s - b j s) (Icc (0 : ℝ) T) t := (hc i).sub (hc j) t ht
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
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hgraph : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, centers μ i t) ∈ S) :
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
  have hp (i : ι) := continuousOn_sourcePointVelocity ε hT.le hell hb hsep hS hV hgraph i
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

theorem aestronglyMeasurable_sourceDefect (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {T ell : ℝ}
    (hT : 0 < T) (hell : 0 < ell)
    (hb : ∀ i, AbsolutelyContinuousOnInterval (centers μ i) 0 T)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hgraph : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, centers μ i t) ∈ S) :
    AEStronglyMeasurable (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
      (center μ) (deriv (center μ)) Ω t : ℝ)) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
  (integrable_sourceDefect ε hT hell hb hsep hΩ hS hV hgraph).aestronglyMeasurable

/-- The SAME actual physical transport derives the source mean-center
AC/derivative and true defect integrability, rather than adding any of
these regularity assertions to a source application. -/
theorem transported_source_data (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane} {T ell : ℝ} (hT : 0 < T) (hell : 0 < ell)
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, Integrable (μ₀ i) volume) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hgraph : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, centers μ i t) ∈ S) :
    AbsolutelyContinuousOnInterval (center μ) 0 T ∧
      Integrable (deriv (center μ)) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (center μ) ((Fintype.card ι : ℝ)⁻¹ • ∑ i, centroidRate (μ i) u t) t ∧
        deriv (center μ) t = (Fintype.card ι : ℝ)⁻¹ • ∑ i, centroidRate (μ i) u t) ∧
      Integrable (fun t => (PrescribedExteriorTransport.sourceDefect ε μ V
        (center μ) (deriv (center μ)) Ω t : ℝ)) ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  have hcent (i : ι) := IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
    (h1 i) (hc i) (hμ i) hu hU hspeed
  have hb (i : ι) : AbsolutelyContinuousOnInterval (centers μ i) 0 T := (hcent i).2.1
  refine ⟨absolutelyContinuous_center hb, integrable_deriv_center hT hb, ?_,
    integrable_sourceDefect ε hT hell hb hsep hΩ hS hV hgraph⟩
  filter_upwards [ae_all_iff.mpr fun i => (hcent i).2.2.1] with t ht
  have hm := hasDerivAt_mean ht
  exact ⟨hm, hm.deriv⟩

end EulerLean.Patch.SourceMeanCenter

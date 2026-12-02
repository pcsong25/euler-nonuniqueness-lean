import EulerLean.Patch.SourceEssentialSupport
import EulerLean.Patch.TransportMoment

/-!
# The true raw support-radius maximum and its continuity

Source: the first-stop argument on PDF page 80. The maximum is taken
over finite component indices and each ACTUAL initial density-measure
support. Compactness and genuine joint flow continuity prove continuity
of this maximum. No maximum-continuity or all-label confinement oracle
is supplied.

For the actual MP transport, this radius gives a genuine current closed
essential carrier. Conversely, a current closed essential carrier bounds
every essential label, hence the radius itself. Thus a scalar first-stop
argument uses the same support geometry as the transported densities,
without arbitrary null padding in the label set.
-/

noncomputable section
namespace EulerLean.Patch.SourceSupportRadiusContinuity

open Set Filter MeasureTheory Euler SourceEssentialSupport
open scoped Topology NNReal

variable {ι : Type*} [Fintype ι]

def rawRadius (μ₀ : ι → Plane → ℝ) (X : ℝ → Plane → Plane) (b : ι → ℝ → Plane) (t : ℝ) : ℝ :=
  ((Finset.univ.sup (fun i => sSup (Set.range (fun a : essentialSupport (μ₀ i) =>
    ‖X t a - b i t‖₊)))) : ℝ≥0)

theorem rawRadius_nonneg (μ₀ : ι → Plane → ℝ) (X : ℝ → Plane → Plane)
    (b : ι → ℝ → Plane) (t : ℝ) : 0 ≤ rawRadius μ₀ X b t := NNReal.coe_nonneg _

/-- Primary compact-sup continuity and a genuine finite supremum prove
the actual radius continuous on the whole physical time interval. -/
theorem continuousOn_rawRadius {μ₀ : ι → Plane → ℝ} {X : ℝ → Plane → Plane}
    {b : ι → ℝ → Plane} {T : ℝ} (hT : 0 ≤ T)
    (hK : ∀ i, IsCompact (essentialSupport (μ₀ i)))
    (hX : ContinuousOn (Function.uncurry X) (Icc (0 : ℝ) T ×ˢ univ))
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T) :
    ContinuousOn (rawRadius μ₀ X b) (Icc (0 : ℝ) T) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hc : Continuous (fun t : Icc (0 : ℝ) T =>
      (Finset.univ.sup (fun i => sSup (Set.range (fun a : essentialSupport (μ₀ i) =>
        ‖X t a - b i t‖₊))) : ℝ≥0)) := by
    apply Continuous.finset_sup_apply
    intro i _
    let := isCompact_iff_compactSpace.mp (hK i)
    have hp : Continuous (fun p : Icc (0 : ℝ) T × essentialSupport (μ₀ i) =>
        ((p.1 : ℝ), (p.2 : Plane))) := by fun_prop
    have hXi : Continuous (fun p : Icc (0 : ℝ) T × essentialSupport (μ₀ i) => X p.1 p.2) :=
      hX.comp_continuous hp (fun p => ⟨p.1.property, mem_univ _⟩)
    have hbi : Continuous (fun t : Icc (0 : ℝ) T => b i t) :=
      continuousOn_iff_continuous_domRestrict.mp (by simpa only [uIcc_of_le hT] using (hb i).continuousOn)
    simpa only [image_univ] using
      (isCompact_univ : IsCompact (Set.univ : Set (essentialSupport (μ₀ i)))).continuous_sSup
        (hXi.sub (hbi.comp continuous_fst)).nnnorm
  exact NNReal.continuous_coe.comp hc

theorem norm_le_rawRadius {μ₀ : ι → Plane → ℝ} {X : ℝ → Plane → Plane} {b : ι → ℝ → Plane} {t : ℝ}
    (hK : ∀ i, IsCompact (essentialSupport (μ₀ i)))
    (hX : Continuous (X t)) (i : ι) {a : Plane} (ha : a ∈ essentialSupport (μ₀ i)) :
    ‖X t a - b i t‖ ≤ rawRadius μ₀ X b t := by
  let := isCompact_iff_compactSpace.mp (hK i)
  have hf : Continuous (fun a : essentialSupport (μ₀ i) => X t a - b i t) :=
    (hX.comp continuous_subtype_val).sub continuous_const
  have hbdd : BddAbove (Set.range (fun a : essentialSupport (μ₀ i) => ‖X t a - b i t‖₊)) := by
    simpa only [image_univ] using (isCompact_univ.image hf.nnnorm).bddAbove
  exact NNReal.coe_le_coe.mpr ((le_csSup hbdd (mem_range_self (⟨a, ha⟩ : essentialSupport (μ₀ i)))).trans
    (Finset.le_sup (f := fun j => sSup (Set.range (fun a : essentialSupport (μ₀ j) =>
      ‖X t a - b j t‖₊))) (Finset.mem_univ i)))

theorem rawRadius_le_of_all_labels {μ₀ : ι → Plane → ℝ} {X : ℝ → Plane → Plane}
    {b : ι → ℝ → Plane} {t R : ℝ} (hR : 0 ≤ R)
    (hne : ∀ i, (essentialSupport (μ₀ i)).Nonempty)
    (hbound : ∀ i, ∀ a ∈ essentialSupport (μ₀ i), ‖X t a - b i t‖ ≤ R) :
    rawRadius μ₀ X b t ≤ R := by
  let R' : ℝ≥0 := ⟨R, hR⟩
  change (((Finset.univ.sup (fun i => sSup (Set.range (fun a : essentialSupport (μ₀ i) =>
    ‖X t a - b i t‖₊)))) : ℝ≥0) : ℝ) ≤ (R' : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  have hRange : (Set.range (fun a : essentialSupport (μ₀ i) => ‖X t a - b i t‖₊)).Nonempty := by
    obtain ⟨a, ha⟩ := hne i
    exact ⟨_, ⟨⟨a, ha⟩, rfl⟩⟩
  apply csSup_le hRange
  rintro _ ⟨a, rfl⟩
  exact NNReal.coe_le_coe.mp (hbound i a a.property)

/-- The literal radius bounds the actual current density at every time,
using genuine initial AE support and the actual MP inverse transport. -/
theorem ae_support_rawRadius {T : ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume)
    (hpos : ∀ i, ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ i a)
    (hK : ∀ i, IsCompact (essentialSupport (μ₀ i)))
    (hX : ∀ t ∈ Icc (0 : ℝ) T, Continuous (X t)) (b : ι → ℝ → Plane) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (b i t) (rawRadius μ₀ X b t) → μ i t x = 0 := by
  intro t ht i
  apply TransportedCompactSupport.support_of_image_subset (hflow.inverse_at t ht) (htransport i t ht)
    (ae_zero_outside (h1 i).aestronglyMeasurable (hpos i))
  rintro _ ⟨a, ha, rfl⟩
  exact Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using norm_le_rawRadius hK (hX t ht) i ha)

theorem rawRadius_le_of_ae_support {T : ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume)
    (hne : ∀ i, (essentialSupport (μ₀ i)).Nonempty)
    (hX : ∀ t ∈ Icc (0 : ℝ) T, Continuous (X t)) (b : ι → ℝ → Plane)
    {t R : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hR : 0 ≤ R)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (b i t) R → μ i t x = 0) :
    rawRadius μ₀ X b t ≤ R := by
  apply rawRadius_le_of_all_labels hR hne
  intro i a ha
  have himage := image_subset_closed (hflow.inverse_at t ht).measurePreserving (hX t ht)
    (h1 i).aestronglyMeasurable (htransport i t ht) Metric.isClosed_closedBall (hs i)
  simpa only [dist_eq_norm] using Metric.mem_closedBall.mp (himage (mem_image_of_mem _ ha))

/-- Actual initial compact data construct the essential label compacta;
the same physical transport and joint continuous representative give a
continuous radius and its EXACT essential closed-ball characterization. -/
theorem source_properties {T : ℝ} (hT : 0 ≤ T) {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume)
    (hpos : ∀ i, ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ i a)
    (hmass : ∀ i, (∫ a : Plane, μ₀ i a) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hX : ContinuousOn (Function.uncurry X) (Icc (0 : ℝ) T ×ˢ univ))
    (b : ι → ℝ → Plane) (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T) :
    ContinuousOn (rawRadius μ₀ X b) (Icc (0 : ℝ) T) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ a ∈ essentialSupport (μ₀ i),
        ‖X t a - b i t‖ ≤ rawRadius μ₀ X b t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (b i t) (rawRadius μ₀ X b t) → μ i t x = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ R ≥ 0,
        rawRadius μ₀ X b t ≤ R ↔
          ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (b i t) R → μ i t x = 0 := by
  have hK (i : ι) : IsCompact (essentialSupport (μ₀ i)) :=
    isCompact_essentialSupport (h1 i).aestronglyMeasurable (hc i)
      (Eventually.of_forall fun x hx => image_eq_zero_of_notMem_tsupport hx)
  have hne (i : ι) : (essentialSupport (μ₀ i)).Nonempty := nonempty_essentialSupport (h1 i) (hpos i) (hmass i)
  have hXt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Continuous (X t) := by
    rw [← continuousOn_univ]
    exact hX.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩)
  have hs := ae_support_rawRadius hflow htransport h1 hpos hK hXt b
  refine ⟨continuousOn_rawRadius hT hK hX hb,
    fun t ht i a ha => norm_le_rawRadius hK (hXt t ht) i ha, hs, ?_⟩
  intro t ht R hR
  constructor
  · intro hle i
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hm => hn (Metric.closedBall_subset_closedBall hle hm))
  · intro hsupport
    exact rawRadius_le_of_ae_support hflow htransport h1 hne hXt b ht hR hsupport

end EulerLean.Patch.SourceSupportRadiusContinuity

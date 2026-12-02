import EulerLean.Euler.IntervalFlow
import EulerLean.Foundation.CompactMaximumAC

/-!
# Essential support in the actual compact transported image

Source: the transported-support maximum argument on PDF page 80. Exact
transport and the genuine measure-preserving inverse put the current
density, almost everywhere, in the actual forward image of an initial
support set. Continuity on a compact initial set makes that image closed
and gives genuine maximizing labels. The original density may have
arbitrary values on a null set; a compactly supported representative is
constructed explicitly instead of asserting pointwise support for it.

Every-time statements retain their per-time spatial null sets. No joint
support assertion, maximizing-label derivative, support growth estimate,
or stopping-time conclusion is assumed or proved here.
-/

noncomputable section
namespace EulerLean.Patch.TransportedCompactSupport

open Set MeasureTheory
open scoped Topology

/-- No continuity or measurability of the initial support set is needed
for this almost-everywhere image inclusion. -/
theorem support_image {X Y : ℂ → ℂ} (h : Flow.IsAEMeasurePreservingInverse X Y)
    {w w₀ : ℂ → ℝ} (ht : ∀ᵐ a ∂(volume : Measure ℂ), w (X a) = w₀ a)
    {K : Set ℂ} (hs : ∀ᵐ a ∂(volume : Measure ℂ), a ∉ K → w₀ a = 0) :
    ∀ᵐ x ∂(volume : Measure ℂ), x ∉ X '' K → w x = 0 := by
  have he := (h.transport_iff w w₀).mp ht
  filter_upwards [he, h.right_inverse_ae,
    h.inverse_measurePreserving.quasiMeasurePreserving.ae hs] with x hx hi hz
  intro hout
  rw [hx]
  apply hz
  intro hin
  exact hout ⟨Y x, hin, hi⟩

/-- Any actual bound on all transported labels transfers to essential
support. The target set is unrestricted; no measurable-image shortcut
is used in the proof. -/
theorem support_of_image_subset {X Y : ℂ → ℂ} (h : Flow.IsAEMeasurePreservingInverse X Y)
    {w w₀ : ℂ → ℝ} (ht : ∀ᵐ a ∂(volume : Measure ℂ), w (X a) = w₀ a)
    {K S : Set ℂ} (hs : ∀ᵐ a ∂(volume : Measure ℂ), a ∉ K → w₀ a = 0)
    (hXS : X '' K ⊆ S) :
    ∀ᵐ x ∂(volume : Measure ℂ), x ∉ S → w x = 0 := by
  filter_upwards [support_image h ht hs] with x hx
  exact fun hout => hx (fun hin => hout (hXS hin))

theorem compact_image {X : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hX : ContinuousOn X K) :
    IsCompact (X '' K) ∧ IsClosed (X '' K) ∧ MeasurableSet (X '' K) := by
  have hc := hK.image_of_continuousOn hX
  exact ⟨hc, hc.isClosed, hc.isClosed.measurableSet⟩

/-- The image indicator supplies a genuinely compactly supported
representative, with the unchanged current function almost everywhere. -/
theorem exists_compactly_supported_representative {X Y : ℂ → ℂ}
    (h : Flow.IsAEMeasurePreservingInverse X Y) {w w₀ : ℂ → ℝ}
    (ht : ∀ᵐ a ∂(volume : Measure ℂ), w (X a) = w₀ a)
    {K : Set ℂ} (hs : ∀ᵐ a ∂(volume : Measure ℂ), a ∉ K → w₀ a = 0)
    (hK : IsCompact K) (hX : ContinuousOn X K) :
    ∃ f : ℂ → ℝ, f =ᵐ[volume] w ∧ HasCompactSupport f ∧
      Function.support f ⊆ X '' K := by
  classical
  let f := (X '' K).indicator w
  have hfs : Function.support f ⊆ X '' K := by
    intro x hx
    by_contra hn
    exact hx (indicator_of_notMem hn w)
  refine ⟨f, ?_, HasCompactSupport.of_support_subset_isCompact
    (hK.image_of_continuousOn hX) hfs, hfs⟩
  filter_upwards [support_image h ht hs] with x hx
  by_cases hin : x ∈ X '' K
  · exact indicator_of_mem hin w
  · simpa only [f, indicator_of_notMem hin] using (hx hin).symm

/-- A continuous observable on the actual label image has a genuine
finite maximum, which controls the essential support of the density. -/
theorem support_of_maximum {X Y : ℂ → ℂ} (h : Flow.IsAEMeasurePreservingInverse X Y)
    {w w₀ : ℂ → ℝ} (ht : ∀ᵐ a ∂(volume : Measure ℂ), w (X a) = w₀ a)
    {K : Set ℂ} (hs : ∀ᵐ a ∂(volume : Measure ℂ), a ∉ K → w₀ a = 0)
    (hK : IsCompact K) {q : ℂ → ℝ} (hq : ContinuousOn (fun a => q (X a)) K) :
    ∀ᵐ x ∂(volume : Measure ℂ),
      CompactMaximumAC.maximum (fun _ a => q (X a)) K 0 < q x → w x = 0 := by
  have hb : X '' K ⊆ {x | q x ≤ CompactMaximumAC.maximum (fun _ a => q (X a)) K 0} := by
    rintro _ ⟨a, ha, rfl⟩
    exact CompactMaximumAC.le_maximum (F := fun _ a => q (X a)) (t := 0) hK hq ha
  simpa only [mem_ofPred_eq, not_le] using support_of_image_subset h ht hs hb

/-- A contact value of this maximum is attained by an actual initial
label. This is a value statement, not a differentiable choice of labels. -/
theorem contact_label {X : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {q : ℂ → ℝ} (hq : ContinuousOn (fun a => q (X a)) K) {B : ℝ}
    (hB : CompactMaximumAC.maximum (fun _ a => q (X a)) K 0 = B) :
    ∃ a ∈ K, X a ∈ X '' K ∧ q (X a) = B := by
  obtain ⟨a, ha, heq⟩ := CompactMaximumAC.maximum_attained
    (F := fun _ a => q (X a)) (t := 0) hK hne hq
  exact ⟨a, ha, mem_image_of_mem X ha, heq.trans hB⟩

/-- The same actual interval flow transfers the initial support at
every physical time, with no claim of a common spatial exceptional set. -/
theorem support_image_at_every_time {T : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {w : ℝ → ℂ → ℝ} {w₀ : ℂ → ℝ} (ht : Flow.ExactTransportOn T w w₀ X)
    {K : Set ℂ} (hs : ∀ᵐ a ∂(volume : Measure ℂ), a ∉ K → w₀ a = 0) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure ℂ),
      x ∉ X t '' K → w t x = 0 := by
  intro t htm
  exact support_image (hflow.inverse_at t htm) (ht t htm) hs

theorem compact_support_at_every_time {T : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {w : ℝ → ℂ → ℝ} {w₀ : ℂ → ℝ} (ht : Flow.ExactTransportOn T w w₀ X)
    {K : Set ℂ} (hs : ∀ᵐ a ∂(volume : Measure ℂ), a ∉ K → w₀ a = 0)
    (hK : IsCompact K) (hX : ∀ t ∈ Icc (0 : ℝ) T, ContinuousOn (X t) K) :
    ∀ t ∈ Icc (0 : ℝ) T,
      IsCompact (X t '' K) ∧ IsClosed (X t '' K) ∧ MeasurableSet (X t '' K) ∧
      (∀ᵐ x ∂(volume : Measure ℂ), x ∉ X t '' K → w t x = 0) := by
  intro t htm
  obtain ⟨hc, hcl, hm⟩ := compact_image hK (hX t htm)
  exact ⟨hc, hcl, hm, support_image_at_every_time hflow ht hs t htm⟩

/-- The genuine time-dependent compact label maximum bounds every
current density. Only per-time spatial null sets are asserted. -/
theorem support_of_maximum_at_every_time {T : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {w : ℝ → ℂ → ℝ} {w₀ : ℂ → ℝ} (ht : Flow.ExactTransportOn T w w₀ X)
    {K : Set ℂ} (hs : ∀ᵐ a ∂(volume : Measure ℂ), a ∉ K → w₀ a = 0)
    (hK : IsCompact K) {q : ℝ → ℂ → ℝ}
    (hq : ∀ t ∈ Icc (0 : ℝ) T, ContinuousOn (fun a => q t (X t a)) K) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure ℂ),
      CompactMaximumAC.maximum (fun s a => q s (X s a)) K t < q t x → w t x = 0 := by
  intro t htm
  exact support_of_maximum (hflow.inverse_at t htm) (ht t htm) hs hK (hq t htm)

end EulerLean.Patch.TransportedCompactSupport

import EulerLean.Patch.HighMomentInterpolation
import EulerLean.Patch.TransportedCompactSupport
import Mathlib.MeasureTheory.Measure.Support

/-!
# The genuine essential initial label support

Source: the compact transported-support argument on PDF page 80.
Labels are the topological support of the ACTUAL positive density measure,
not an arbitrary compact superset that may contain null padding. Actual
unit mass and essential compactness give a nonempty compact label set.
The original real density vanishes almost everywhere off this set, even
when its representative has arbitrary values on a null set.

Actual MP and exact transport pull each current essential closed bound
back to a density-weighted conull label set. Global continuity of the
actual map makes that preimage closed; measure support then upgrades the
bound to EVERY essential label. This requires genuine continuous maps,
not an assertion about an arbitrary AE RLF representative.
-/

noncomputable section
namespace EulerLean.Patch.SourceEssentialSupport

open Set Filter MeasureTheory Euler HighMomentInterpolation
open scoped ENNReal Topology

def essentialSupport (μ : Plane → ℝ) : Set Plane := (densityMeasure μ).support

theorem isClosed_essentialSupport (μ : Plane → ℝ) : IsClosed (essentialSupport μ) :=
  Measure.isClosed_support

/-- The original density, including its original null-set values, is
zero ALMOST EVERYWHERE outside its genuine positive-measure support. -/
theorem ae_zero_outside {μ : Plane → ℝ} (hm : AEStronglyMeasurable μ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) :
    ∀ᵐ x ∂(volume : Measure Plane), x ∉ essentialSupport μ → μ x = 0 := by
  have hsupport : ∀ᵐ x ∂densityMeasure μ, x ∈ essentialSupport μ := Measure.support_mem_ae
  have hh := (ae_withDensity_iff' hm.aemeasurable.ennreal_ofReal).mp hsupport
  filter_upwards [hh, hpos] with x hx hpx
  intro hnot
  have hz : ENNReal.ofReal (μ x) = 0 := by
    by_contra hn
    exact hnot (hx hn)
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hz) hpx

/-- The primary measure support lies in every genuine closed essential
bound. This is a weighted-AE conclusion, not pointwise support of μ. -/
theorem support_subset_closed {μ : Plane → ℝ} (hm : AEStronglyMeasurable μ volume)
    {S : Set Plane} (hS : IsClosed S)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ S → μ x = 0) :
    essentialSupport μ ⊆ S := by
  apply Measure.support_subset_of_isClosed hS
  apply (ae_withDensity_iff' hm.aemeasurable.ennreal_ofReal).mpr
  filter_upwards [hs] with x hx
  intro hweight
  by_contra hnot
  exact hweight (by rw [hx hnot, ENNReal.ofReal_zero])

theorem isCompact_essentialSupport {μ : Plane → ℝ} (hm : AEStronglyMeasurable μ volume)
    {S : Set Plane} (hS : IsCompact S)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ S → μ x = 0) :
    IsCompact (essentialSupport μ) :=
  hS.of_isClosed_subset (isClosed_essentialSupport μ) (support_subset_closed hm hS.isClosed hs)

/-- Actual probability normalization makes the genuine measure support
nonempty, without selecting a point where a representative is nonzero. -/
theorem nonempty_essentialSupport {μ : Plane → ℝ} (h1 : MemLp μ 1 volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1) :
    (essentialSupport μ).Nonempty := by
  let := isProbability_densityMeasure h1 hpos hmass
  apply Measure.nonempty_support
  intro hz
  have htotal : densityMeasure μ univ = 1 := measure_univ
  rw [hz] at htotal
  norm_num at htotal

/-- One fixed, actual, nonempty compact initial label set is obtained
from the real datum's genuine mass and essential compact bound. -/
theorem initial_support_properties {μ : Plane → ℝ} (h1 : MemLp μ 1 volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1)
    {b : Plane} {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b R → μ x = 0) :
    IsCompact (essentialSupport μ) ∧ (essentialSupport μ).Nonempty ∧
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ essentialSupport μ → μ x = 0) ∧
      essentialSupport μ ⊆ Metric.closedBall b R :=
  ⟨isCompact_essentialSupport h1.aestronglyMeasurable (isCompact_closedBall b R) hs,
    nonempty_essentialSupport h1 hpos hmass, ae_zero_outside h1.aestronglyMeasurable hpos,
    support_subset_closed h1.aestronglyMeasurable Metric.isClosed_closedBall hs⟩

/-- MP pulls back the CURRENT essential closed bound, exact transport
identifies the actual initial weight, and continuity upgrades the result
to ALL genuine initial support labels. Null padding is never introduced. -/
theorem image_subset_closed {X : Plane → Plane}
    (hMP : MeasurePreserving X (volume : Measure Plane) volume) (hX : Continuous X)
    {μ μ₀ : Plane → ℝ} (hμ₀ : AEStronglyMeasurable μ₀ volume)
    (ht : ∀ᵐ a ∂(volume : Measure Plane), μ (X a) = μ₀ a)
    {S : Set Plane} (hS : IsClosed S)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ S → μ x = 0) :
    X '' essentialSupport μ₀ ⊆ S := by
  have hlabel : ∀ᵐ a ∂(volume : Measure Plane), a ∉ X ⁻¹' S → μ₀ a = 0 := by
    filter_upwards [ht, hMP.quasiMeasurePreserving.ae hs] with a hta hsa
    intro hout
    rw [← hta]
    exact hsa hout
  have hpre : essentialSupport μ₀ ⊆ X ⁻¹' S :=
    support_subset_closed hμ₀ (hS.preimage hX) hlabel
  rintro _ ⟨a, ha, rfl⟩
  exact hpre ha

/-- EVERY original physical time has the ALL-essential-label geometry.
The density's spatial exceptional set may depend on that time; no false
joint or uniform spatial-null-set assertion is used. -/
theorem image_subset_closed_at_every_time {T : ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (ht : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : AEStronglyMeasurable μ₀ volume)
    (hX : ∀ t ∈ Icc (0 : ℝ) T, Continuous (X t))
    {S : ℝ → Set Plane} (hS : ∀ t ∈ Icc (0 : ℝ) T, IsClosed (S t))
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane), x ∉ S t → μ t x = 0) :
    ∀ t ∈ Icc (0 : ℝ) T, X t '' essentialSupport μ₀ ⊆ S t := by
  intro t htm
  exact image_subset_closed (hflow.inverse_at t htm).measurePreserving (hX t htm) hμ₀
    (ht t htm) (hS t htm) (hs t htm)

theorem all_labels_mem_closedBall {T r : ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (ht : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : AEStronglyMeasurable μ₀ volume)
    (hX : ∀ t ∈ Icc (0 : ℝ) T, Continuous (X t)) (b : ℝ → Plane)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (b t) r → μ t x = 0) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ a ∈ essentialSupport μ₀, X t a ∈ Metric.closedBall (b t) r := by
  have himage := image_subset_closed_at_every_time hflow ht hμ₀ hX
    (fun _ _ => Metric.isClosed_closedBall) hs
  exact fun t htm a ha => himage t htm (mem_image_of_mem _ ha)

/-- The SAME essential label set also gives the genuine current compact
image and the current density's a.e. containment in it. -/
theorem compact_essential_image {X Y : Plane → Plane} (h : Flow.IsAEMeasurePreservingInverse X Y)
    {μ μ₀ : Plane → ℝ} (ht : ∀ᵐ a ∂(volume : Measure Plane), μ (X a) = μ₀ a)
    (h1 : MemLp μ₀ 1 volume) (hpos : ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ a)
    (hK : IsCompact (essentialSupport μ₀)) (hX : ContinuousOn X (essentialSupport μ₀)) :
    IsCompact (X '' essentialSupport μ₀) ∧
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ X '' essentialSupport μ₀ → μ x = 0) :=
  ⟨hK.image_of_continuousOn hX,
    TransportedCompactSupport.support_image h ht (ae_zero_outside h1.aestronglyMeasurable hpos)⟩

/-- With a genuine continuous map and compact essential initial support,
the actual transported image is EXACTLY the current measure support. -/
theorem essentialSupport_eq_image {X Y : Plane → Plane} (h : Flow.IsAEMeasurePreservingInverse X Y)
    {μ μ₀ : Plane → ℝ} (ht : ∀ᵐ a ∂(volume : Measure Plane), μ (X a) = μ₀ a)
    (h1 : MemLp μ₀ 1 volume) (hpos : ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ a)
    (hK : IsCompact (essentialSupport μ₀)) (hX : Continuous X) :
    essentialSupport μ = X '' essentialSupport μ₀ := by
  have hback := (h.transport_iff μ μ₀).mp ht
  have hbackEq : μ =ᵐ[volume] (fun x => μ₀ (Y x)) := hback
  have hm : AEStronglyMeasurable μ volume :=
    (h1.aestronglyMeasurable.comp_quasiMeasurePreserving
      h.inverse_measurePreserving.quasiMeasurePreserving).congr hbackEq.symm
  have hp : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x := by
    filter_upwards [hback, h.inverse_measurePreserving.quasiMeasurePreserving.ae hpos] with x hx hpx
    rwa [hx]
  have himage := compact_essential_image h ht h1 hpos hK hX.continuousOn
  exact Set.Subset.antisymm (support_subset_closed hm himage.1.isClosed himage.2)
    (image_subset_closed h.measurePreserving hX h1.aestronglyMeasurable ht
      (isClosed_essentialSupport μ) (ae_zero_outside hm hp))

end EulerLean.Patch.SourceEssentialSupport

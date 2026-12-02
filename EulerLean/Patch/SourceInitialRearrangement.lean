import EulerLean.Patch.DiskDensity
import EulerLean.Euler.IntervalFlow
import Mathlib.Probability.IdentDistrib

/-!
# Actual initial disk-rearrangement certificates

Source: Lemma 3.2, PDF page 24. Rearrangement here means literal equality
of the pushforward Lebesgue measures of the real density and the actual
normalized disk. Primary mathlib `IdentDistrib` applies to these infinite
underlying measures; no probability-space instance is assumed. Genuine
Lp membership is transferred before the unit-mass integral is evaluated.

A supplied essential compact bound gives an explicit compactly supported
representative by an indicator, with no continuity or flow hypothesis.
The original density, its weighted integrals, and the actual interval
transport are unchanged almost everywhere. This does not assert that the
original representative has pointwise compact support, or derive any
initial concentration/energy estimate from rearrangement alone.
-/

noncomputable section
namespace EulerLean.Patch.SourceInitialRearrangement

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem identDistrib_of_map_eq {η : ℝ} {μ : Plane → ℝ}
    (hμ : AEMeasurable μ volume)
    (hmap : Measure.map μ volume = Measure.map (DiskDensity.density η) volume) :
    IdentDistrib μ (DiskDensity.density η) volume volume :=
  ⟨hμ, (DiskDensity.measurable_density η).aemeasurable, hmap⟩

/-- All finite and infinite Lp certificates, actual value bounds and unit
mass follow from the literal rearrangement of the normalized disk. -/
theorem initial_properties {η : ℝ} (hη : 0 < η) {μ : Plane → ℝ}
    (hμ : AEMeasurable μ volume)
    (hmap : Measure.map μ volume = Measure.map (DiskDensity.density η) volume) :
    (∀ p : ℝ≥0∞, MemLp μ p volume) ∧
      (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) ∧
      (∀ᵐ x ∂(volume : Measure Plane), μ x ≤ (Real.pi * η ^ 2)⁻¹) ∧
      (∫ x : Plane, μ x) = 1 := by
  have hd := identDistrib_of_map_eq hμ hmap
  have hLp : ∀ p : ℝ≥0∞, MemLp μ p volume := fun p =>
    hd.symm.memLp_snd (DiskDensity.memLp_density η p)
  refine ⟨hLp, ?_, ?_, ?_⟩
  · exact hd.symm.ae_snd measurableSet_Ici
      (Eventually.of_forall (DiskDensity.density_nonneg η))
  · exact hd.symm.ae_snd measurableSet_Iic
      (Eventually.of_forall (DiskDensity.density_le η))
  · have hI : Integrable μ volume := memLp_one_iff_integrable.mp (hLp 1)
    exact hd.integral_eq.trans (DiskDensity.integral_density hη)

theorem eLpNorm_eq_disk {η : ℝ} {μ : Plane → ℝ}
    (hμ : AEMeasurable μ volume)
    (hmap : Measure.map μ volume = Measure.map (DiskDensity.density η) volume)
    (p : ℝ≥0∞) : eLpNorm μ p volume = eLpNorm (DiskDensity.density η) p volume :=
  (identDistrib_of_map_eq hμ hmap).eLpNorm_eq p

def compactRepresentative (K : Set Plane) (μ : Plane → ℝ) : Plane → ℝ := K.indicator μ

theorem compactRepresentative_ae_eq {K : Set Plane} {μ : Plane → ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ K → μ x = 0) :
    compactRepresentative K μ =ᵐ[volume] μ := by
  filter_upwards [hs] with x hx
  by_cases hin : x ∈ K
  · exact indicator_of_mem hin μ
  · simpa only [compactRepresentative, indicator_of_notMem hin] using (hx hin).symm

theorem hasCompactSupport_compactRepresentative {K : Set Plane} (hK : IsCompact K)
    (μ : Plane → ℝ) : HasCompactSupport (compactRepresentative K μ) := by
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro x hx
  by_contra hn
  exact hx (indicator_of_notMem hn μ)

theorem compactRepresentative_map_eq {K : Set Plane} {μ : Plane → ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ K → μ x = 0) :
    Measure.map (compactRepresentative K μ) volume = Measure.map μ volume :=
  Measure.map_congr (compactRepresentative_ae_eq hs)

theorem exists_compact_representative {K : Set Plane} (hK : IsCompact K) {μ : Plane → ℝ}
    (hμ : AEMeasurable μ volume)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ K → μ x = 0) :
    ∃ f : Plane → ℝ, f =ᵐ[volume] μ ∧ AEMeasurable f volume ∧
      HasCompactSupport f ∧ Function.support f ⊆ K ∧ Measure.map f volume = Measure.map μ volume := by
  have he := compactRepresentative_ae_eq hs
  refine ⟨compactRepresentative K μ, he, hμ.congr he.symm,
    hasCompactSupport_compactRepresentative hK μ, ?_, compactRepresentative_map_eq hs⟩
  intro x hx
  by_contra hn
  exact hx (indicator_of_notMem hn μ)

/-- Integrability and values of weighted moments transfer on the same
actual representative class, without a new moment or transport premise. -/
theorem weighted_integral_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : Plane → ℝ} (hfg : f =ᵐ[volume] g) (W : Plane → E) :
    (Integrable (fun x => f x • W x) volume ↔ Integrable (fun x => g x • W x) volume) ∧
      (∫ x : Plane, f x • W x) = ∫ x : Plane, g x • W x := by
  have he : (fun x => f x • W x) =ᵐ[volume] (fun x => g x • W x) :=
    hfg.mono fun x hx => by simp only [hx]
  exact ⟨integrable_congr he, integral_congr_ae he⟩

theorem exactTransportOn_congr_initial {T : ℝ} {ω : ℝ → Plane → ℝ}
    {f g : Plane → ℝ} {X : ℝ → Plane → Plane} (hfg : f =ᵐ[volume] g) :
    Flow.ExactTransportOn T ω f X ↔ Flow.ExactTransportOn T ω g X := by
  constructor
  · intro ht t htime
    filter_upwards [ht t htime, hfg] with x hx hfx
    exact hx.trans hfx
  · intro ht t htime
    filter_upwards [ht t htime, hfg] with x hx hfx
    exact hx.trans hfx.symm

end EulerLean.Patch.SourceInitialRearrangement

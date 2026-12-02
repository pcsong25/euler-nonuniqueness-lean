import EulerLean.Euler.Flow
import EulerLean.Euler.Transport
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Vorticity invariants from genuine exact transport

Source: Theorem 1.2 (PDF p. 3) and Lemma 6.5 (PDF pp. 66–67).
The Casimir and norm conclusions are proved from the actual measure-preserving
inverse maps and the exact transport identity. They are not additional assumptions
on an evolution. These lemmas prove neither flow existence nor renormalization.

All conclusions hold at every time of the closed physical interval. The
exceptional set of spatial labels may depend on that time, as in Definition 1.1.
-/

namespace EulerLean.Invariants

open MeasureTheory Set
open scoped ENNReal

variable {u X Y : ℝ → ℂ → ℂ} {ω : ℝ → ℂ → ℝ} {ω₀ : ℂ → ℝ}

/-- Every initially absolutely integrable Casimir remains integrable and retains
its integral at every time. No global measurability assumption on `B` is needed. -/
theorem casimirs_at_every_time
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (htransport : Flow.ExactTransport ω ω₀ X)
    (B : ℝ → ℝ) (hB₀ : Integrable (B ∘ ω₀) volume) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (B ∘ ω t) volume ∧
        (∫ x : ℂ, B (ω t x)) = ∫ x : ℂ, B (ω₀ x) := by
  intro t ht
  have hinverse := hflow.inverse_at t ht
  exact Transport.casimir_conserved_of_inverse hinverse.measurePreserving
    hinverse.inverse_measurePreserving hinverse.right_inverse_ae (htransport t ht) hB₀

/-- Every extended `Lʳ` seminorm is conserved at every time, including the
essential supremum when `r = ∞`. Only initial a.e. strong measurability is needed;
the equality also holds when that seminorm is infinite. -/
theorem eLpNorm_at_every_time
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (htransport : Flow.ExactTransport ω ω₀ X)
    (hω₀ : AEStronglyMeasurable ω₀ volume) (r : ℝ≥0∞) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      eLpNorm (ω t) r volume = eLpNorm ω₀ r volume := by
  intro t ht
  have hinverse := hflow.inverse_at t ht
  have heulerian : ω t =ᵐ[volume] ω₀ ∘ Y t :=
    (hinverse.transport_iff (ω t) ω₀).mp (htransport t ht)
  calc
    eLpNorm (ω t) r volume = eLpNorm (ω₀ ∘ Y t) r volume :=
      eLpNorm_congr_ae heulerian
    _ = eLpNorm ω₀ r volume :=
      eLpNorm_comp_measurePreserving hω₀ hinverse.inverse_measurePreserving

/-- Membership in every `Lʳ`, including `L∞`, is equivalent to initial membership.
This equivalence needs no separate measurability assumption: membership on either
side supplies the measurability transferred by the corresponding flow map. -/
theorem memLp_iff_at_every_time
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (htransport : Flow.ExactTransport ω ω₀ X) (r : ℝ≥0∞) :
    ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) r volume ↔ MemLp ω₀ r volume := by
  intro t ht
  have hinverse := hflow.inverse_at t ht
  have heulerian : ω t =ᵐ[volume] ω₀ ∘ Y t :=
    (hinverse.transport_iff (ω t) ω₀).mp (htransport t ht)
  constructor
  · intro hω
    exact (memLp_congr_ae (htransport t ht)).mp
      (hω.comp_measurePreserving hinverse.measurePreserving)
  · intro hω₀
    exact (memLp_congr_ae heulerian).mpr
      (hω₀.comp_measurePreserving hinverse.inverse_measurePreserving)

/-- Each initially finite `Lʳ` norm stays finite and has its original value at
every time. In particular `r = ∞` is covered without a limiting argument. -/
theorem memLp_and_eLpNorm_at_every_time
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (htransport : Flow.ExactTransport ω ω₀ X)
    {r : ℝ≥0∞} (hω₀ : MemLp ω₀ r volume) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      MemLp (ω t) r volume ∧ eLpNorm (ω t) r volume = eLpNorm ω₀ r volume := by
  intro t ht
  exact ⟨(memLp_iff_at_every_time hflow htransport r t ht).mpr hω₀,
    eLpNorm_at_every_time hflow htransport hω₀.aestronglyMeasurable r t ht⟩

end EulerLean.Invariants

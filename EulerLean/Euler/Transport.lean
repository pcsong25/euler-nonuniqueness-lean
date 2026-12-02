import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Casimirs preserved by exact measure-preserving transport

Source: Definition 1.1 (PDF p. 3) and the change-of-variables argument in
Section 6.1, Lemma 6.5 (PDF pp. 66–67).

These lemmas prove a consequence of exact transport at a given time. They do
not construct a flow or prove the Euler or renormalized transport equation.
The every-time result keeps the source quantifiers: for each time, transport
holds for almost every label. No common exceptional set for all times is assumed.
-/

namespace EulerLean.Transport

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {X : α → α} {w₀ w : α → ℝ} {B : ℝ → ℝ}

/-- Exact transport and measure preservation transfer initial Casimir integrability.

Only a.e. strong measurability of the current composition is needed here; in
particular, a measurable Casimir and an a.e. measurable vorticity suffice.
An inverse flow is not needed for this change-of-variables consequence.
-/
theorem casimir_integrable (hX : MeasurePreserving X μ μ)
    (htransport : (w ∘ X) =ᵐ[μ] w₀)
    (hBw : AEStronglyMeasurable (B ∘ w) μ)
    (hB₀ : Integrable (B ∘ w₀) μ) : Integrable (B ∘ w) μ := by
  have hcomp : ((B ∘ w) ∘ X) =ᵐ[μ] B ∘ w₀ := htransport.fun_comp B
  exact (hX.integrable_comp hBw).mp (hB₀.congr hcomp.symm)

/-- Change of variables identifies the Casimir integrals under exact transport.

This equality uses mathlib's total Bochner integral. The theorem
`casimir_conserved` below also proves integrability from the initial datum, so
its conservation conclusion applies to absolutely integrable Casimirs.
-/
theorem casimir_integral_eq (hX : MeasurePreserving X μ μ)
    (htransport : (w ∘ X) =ᵐ[μ] w₀)
    (hBw : AEStronglyMeasurable (B ∘ w) μ) :
    (∫ x, B (w x) ∂μ) = ∫ x, B (w₀ x) ∂μ := by
  have hmap : AEStronglyMeasurable (B ∘ w) (Measure.map X μ) := by
    simpa only [hX.map_eq] using hBw
  calc
    (∫ x, B (w x) ∂μ) = ∫ x, B (w (X x)) ∂μ := by
      simpa only [hX.map_eq, Function.comp_apply] using
        (integral_map hX.measurable.aemeasurable hmap)
    _ = ∫ x, B (w₀ x) ∂μ := integral_congr_ae (htransport.fun_comp B)

/-- Every initially absolutely integrable Casimir remains integrable and has
the same integral after exact measure-preserving transport. -/
theorem casimir_conserved (hX : MeasurePreserving X μ μ)
    (htransport : (w ∘ X) =ᵐ[μ] w₀)
    (hBw : AEStronglyMeasurable (B ∘ w) μ)
    (hB₀ : Integrable (B ∘ w₀) μ) :
    Integrable (B ∘ w) μ ∧ (∫ x, B (w x) ∂μ) = ∫ x, B (w₀ x) ∂μ :=
  ⟨casimir_integrable hX htransport hBw hB₀, casimir_integral_eq hX htransport hBw⟩

/-- A measurable real Casimir and an a.e. measurable current vorticity supply
the measurability needed in `casimir_conserved`. -/
theorem casimir_conserved_of_measurable (hX : MeasurePreserving X μ μ)
    (htransport : (w ∘ X) =ᵐ[μ] w₀) (hw : AEMeasurable w μ)
    (hB : Measurable B) (hB₀ : Integrable (B ∘ w₀) μ) :
    Integrable (B ∘ w) μ ∧ (∫ x, B (w x) ∂μ) = ∫ x, B (w₀ x) ∂μ :=
  casimir_conserved hX htransport (hB.comp_aemeasurable hw).aestronglyMeasurable hB₀

/-- A measure-preserving a.e. inverse turns the labelwise transport identity
into the inverse-flow representation of the current vorticity. -/
theorem inverse_transport {F : α → α} (hF : MeasurePreserving F μ μ)
    (hinverse : (X ∘ F) =ᵐ[μ] id) (htransport : (w ∘ X) =ᵐ[μ] w₀) :
    w =ᵐ[μ] w₀ ∘ F := by
  have hpull : ((w ∘ X) ∘ F) =ᵐ[μ] w₀ ∘ F :=
    hF.quasiMeasurePreserving.ae_eq htransport
  filter_upwards [hpull, hinverse] with x htrans hinv
  change w (X (F x)) = w₀ (F x) at htrans
  change X (F x) = x at hinv
  simpa only [hinv, Function.comp_apply] using htrans

/-- An a.e. measure-preserving inverse removes the extra measurability
assumption on the current Casimir: initial absolute integrability suffices,
even when no global measurability assumption on `B` is supplied. -/
theorem casimir_conserved_of_inverse {F : α → α}
    (hX : MeasurePreserving X μ μ) (hF : MeasurePreserving F μ μ)
    (hinverse : (X ∘ F) =ᵐ[μ] id) (htransport : (w ∘ X) =ᵐ[μ] w₀)
    (hB₀ : Integrable (B ∘ w₀) μ) :
    Integrable (B ∘ w) μ ∧ (∫ x, B (w x) ∂μ) = ∫ x, B (w₀ x) ∂μ := by
  have hback : w =ᵐ[μ] w₀ ∘ F := inverse_transport hF hinverse htransport
  have hBw : AEStronglyMeasurable (B ∘ w) μ :=
    (hF.integrable_comp_of_integrable hB₀).aestronglyMeasurable.congr
      (hback.fun_comp B).symm
  exact casimir_conserved hX htransport hBw hB₀

/-- Conservation holds at every time if the exact transport identity holds
for almost every label at each time. The time index may in particular be `[0,1]`.
-/
theorem casimir_conserved_at_every_time {T : Type*} {Xt : T → α → α}
    {wt : T → α → ℝ} (hX : ∀ t, MeasurePreserving (Xt t) μ μ)
    (htransport : ∀ t, (wt t ∘ Xt t) =ᵐ[μ] w₀)
    (hBw : ∀ t, AEStronglyMeasurable (B ∘ wt t) μ)
    (hB₀ : Integrable (B ∘ w₀) μ) :
    ∀ t, Integrable (B ∘ wt t) μ ∧
      (∫ x, B (wt t x) ∂μ) = ∫ x, B (w₀ x) ∂μ :=
  fun t => casimir_conserved (hX t) (htransport t) (hBw t) hB₀

/-- Every initially absolutely integrable Casimir is conserved at each time
when exact transport and a.e. measure-preserving inverse maps hold at each time. -/
theorem casimir_conserved_at_every_time_of_inverse {T : Type*}
    {Xt Ft : T → α → α} {wt : T → α → ℝ}
    (hX : ∀ t, MeasurePreserving (Xt t) μ μ)
    (hF : ∀ t, MeasurePreserving (Ft t) μ μ)
    (hinverse : ∀ t, (Xt t ∘ Ft t) =ᵐ[μ] id)
    (htransport : ∀ t, (wt t ∘ Xt t) =ᵐ[μ] w₀)
    (hB₀ : Integrable (B ∘ w₀) μ) :
    ∀ t, Integrable (B ∘ wt t) μ ∧
      (∫ x, B (wt t x) ∂μ) = ∫ x, B (w₀ x) ∂μ :=
  fun t => casimir_conserved_of_inverse (hX t) (hF t) (hinverse t) (htransport t) hB₀

end EulerLean.Transport

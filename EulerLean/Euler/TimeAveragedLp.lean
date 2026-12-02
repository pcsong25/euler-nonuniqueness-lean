import EulerLean.Imported.LeanPDE.IntegralMinkowski

/-!
# Genuine time averages from joint measurable finite-Lp sections

An actual integrable scalar weight and a uniform bound on genuine spatial
Lp sections supply finite integrated section norms. The proved Minkowski
core first gives almost-everywhere integrability of the time sections and
then Lp membership of their actual complete-Banach Bochner integrals.
No averaging membership, representative commutation, or convergence is assumed.
The parameter measure can be restricted to a finite physical time interval;
the weight need only be integrable, so smooth compact time tests are included.
-/

namespace EulerLean.Euler.TimeAveragedLp

open MeasureTheory Filter
open scoped ENNReal

theorem weighted_average_memLp
    {T X E : Type*} [MeasurableSpace T] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure T} {ν : Measure X} [SFinite μ] [SigmaFinite ν]
    {p : ℝ} (hp : 1 ≤ p) {F : T → X → E}
    (hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν))
    {h : T → ℝ} (hh : Integrable h μ) {M : ℝ} (hM : 0 ≤ M)
    (hsections : ∀ᵐ t ∂μ, MemLp (F t) (ENNReal.ofReal p) ν ∧
      (eLpNorm (F t) (ENNReal.ofReal p) ν).toReal ≤ M) :
    (∀ᵐ x ∂ν, Integrable (fun t => h t • F t x) μ) ∧
      MemLp (fun x => ∫ t, h t • F t x ∂μ) (ENNReal.ofReal p) ν ∧
      (eLpNorm (fun x => ∫ t, h t • F t x ∂μ) (ENNReal.ofReal p) ν).toReal ≤
        (∫ t, ‖h t‖ ∂μ) * M := by
  let G : X × T → E := fun z => h z.2 • F z.2 z.1
  have hG : AEStronglyMeasurable G (ν.prod μ) :=
    (hh.aestronglyMeasurable.comp_fst.smul hF).prod_swap
  have hbound : (∫⁻ t, eLpNorm (fun x => G (x, t)) (ENNReal.ofReal p) ν ∂μ) ≤
      ENNReal.ofReal ((∫ t, ‖h t‖ ∂μ) * M) := by
    calc
      _ ≤ ∫⁻ t, ‖h t‖ₑ * ENNReal.ofReal M ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hsections] with t ht
        change eLpNorm (h t • F t) (ENNReal.ofReal p) ν ≤ _
        rw [eLpNorm_const_smul]
        apply mul_le_mul le_rfl _ bot_le bot_le
        rw [← ENNReal.ofReal_toReal ht.1.eLpNorm_ne_top]
        exact ENNReal.ofReal_le_ofReal ht.2
      _ = (∫⁻ t, ‖h t‖ₑ ∂μ) * ENNReal.ofReal M :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = _ := by
        rw [← ofReal_integral_norm_eq_lintegral_enorm hh,
          ENNReal.ofReal_mul (integral_nonneg fun _ => norm_nonneg _)]
  have hfin := hbound.trans_lt ENNReal.ofReal_lt_top
  have hAE := ae_integrable_of_lintegral_eLpNorm_lt_top hp hG hfin
  have hnorm := eLpNorm_integral_le_lintegral_eLpNorm hp hG
  have hLp : MemLp (fun x => ∫ t, G (x, t) ∂μ) (ENNReal.ofReal p) ν :=
    ⟨hG.integral_prod_right', hnorm.trans_lt hfin⟩
  refine ⟨hAE, hLp, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) hM)
    (hnorm.trans hbound)

end EulerLean.Euler.TimeAveragedLp

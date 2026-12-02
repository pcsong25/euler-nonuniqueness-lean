import EulerLean.Patch.CorrectedEnergyStatic

/-!
# The original corrected energy from literal potential differences

Source: (7.2), PDF p.76. Actual L1 of mu*(P-P(b)) and mu first give
actual L1 of mu*P by adding the genuine integrable constant row.
Only then does unit mass justify subtraction inside the integral and
the finite original-energy rewrite. No scalar regularity, time jet,
energy law, moment equation or source-rate identity is assumed.
-/

noncomputable section
namespace EulerLean.Patch.PotentialDifferenceEnergy
open Set Filter MeasureTheory Euler CorrectedEnergyStatic
open scoped ENNReal

theorem weighted_integrable {μ P : Plane → ℝ} {b : Plane}
    (hμ : Integrable μ volume)
    (hD : Integrable (fun x : Plane => μ x * (P x - P b)) volume) :
    Integrable (fun x : Plane => μ x * P x) volume := by
  apply (hD.add (hμ.mul_const (P b))).congr
  exact Eventually.of_forall (fun x => by simp only [Pi.add_apply]; ring)

/-- The literal original corrected energy is retained. Every original
Pe-weighted row is genuinely L1 before the constant terms are canceled. -/
theorem correctedEnergy_eq_differences {ι : Type*} [Fintype ι] [LinearOrder ι]
    (η : ℝ) (ε : ι → ℝ) (μ : ι → Plane → ℝ) (P : Plane → ℝ)
    (h1 : ∀ i, Integrable (μ i) volume) (hmass : ∀ i, (∫ x : Plane, μ i x) = 1)
    (hD : ∀ i, Integrable (fun x : Plane => μ i x * (P x - P (center (μ i)))) volume) :
    (∀ i, Integrable (fun x : Plane => μ i x * P x) volume) ∧
      correctedEnergy η ε μ P = ClusterEnergy.kineticEnergy ε μ - pointHamiltonian ε μ -
        (∑ i, ε i * ∫ x : Plane, μ i x * (P x - P (center (μ i)))) -
        (Fintype.card ι : ℝ) / 2 * LogEnergyIntegrability.selfEnergy (DiskDensity.density η) := by
  have hi (i : ι) := weighted_integrable (h1 i) (hD i)
  have hrow (i : ι) : (∫ x : Plane, μ i x * (P x - P (center (μ i)))) =
      (∫ x : Plane, μ i x * P x) - P (center (μ i)) := by
    simp_rw [mul_sub]
    rw [integral_sub (hi i) ((h1 i).mul_const _), integral_mul_const, hmass i, one_mul]
  refine ⟨hi, ?_⟩
  simp_rw [hrow]
  simp only [mul_sub, Finset.sum_sub_distrib, correctedEnergy]
  ring

end EulerLean.Patch.PotentialDifferenceEnergy

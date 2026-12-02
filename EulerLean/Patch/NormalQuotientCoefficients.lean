import EulerLean.Patch.TwoAngleRestriction
import EulerLean.Patch.WienerNormalDifference

/-!
# Genuine one-angle coefficients of the actual radial normal quotient

Source (7.13), PDF p.82, and its quadratic/difference bounds on p.84.
The pair normal-remainder array is restricted by the actual beta=0
operation: each one-angle coefficient is a genuine sum of beta frequencies.
Its actual continuous reconstruction is r_theta/(1+r)-r_theta, and adding
the actual derivative coefficients gives the literal quotient r_theta/(1+r).
No beta-support property or Fourier injectivity is assumed.

Genuine input/output weighted summability precedes the transferred bounds
2 E0 E1 and 6 E1 E2. Actual coefficient subtraction transfers BOTH tame
terms 16 S1 D2 + 4 S2 D1. With only E1<=1/2, the full quotient has true
weighted sums and bounds 2 E1 and 4 E2. There is no E2 smallness condition.
The denominator is proved nonzero and the numerator is the actual angular
derivative of the reconstructed graph, not a supplied tangent.

These are fixed-graph factors. Full nonlinear radial/area reduction,
Frechet linearization and contour dynamics remain separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.NormalQuotientCoefficients
open CircularMultiplier WienerConvolution WienerLogDifference FourierAngularDerivative WienerNormalRemainder
local notation "𝕋" => AddCircle (2 * Real.pi)

def remainder (f : ℤ → ℂ) : ℤ → ℂ := TwoAngleRestriction.coefficients (WienerNormalRemainder.coefficients f)
def full (f : ℤ → ℂ) : ℤ → ℂ := derivativeCoefficients f + remainder f

theorem weighted_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 0 f ≤ 1 / 2) :
    Summable (fun m => weight ρ 0 m * ‖remainder f m‖) ∧
      Summable (fun m => weight ρ 1 m * ‖remainder f m‖) ∧
      wienerNorm ρ 0 (remainder f) ≤ 2 * wienerNorm ρ 0 f * wienerNorm ρ 1 f ∧
      wienerNorm ρ 1 (remainder f) ≤ 6 * wienerNorm ρ 1 f * wienerNorm ρ 2 f := by
  have h := WienerNormalRemainder.weighted_bounds hρ hf hs
  have h0 := TwoAngleRestriction.coefficients_weighted_bound hρ 0 h.1
  have h1 := TwoAngleRestriction.coefficients_weighted_bound hρ 1 h.2.1
  exact ⟨h0.1,h1.1,h0.2.trans h.2.2.1,h1.2.trans h.2.2.2⟩

theorem actual_remainder {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖))
    (hs : wienerNorm ρ 0 f ≤ 1 / 2) (θ : ℝ) :
    1 + angular f θ ≠ 0 ∧
      angular (remainder f) θ = deriv (angular f) θ / (1 + angular f θ)-deriv (angular f) θ := by
  have h := WienerNormalRemainder.actual_normal_remainder hρ hf hs θ 0
  have hp := (WienerNormalRemainder.weighted_bounds hρ hf hs).1
  have h0 := TwoAngleFourierReconstruction.summable_of_weighted hρ 0 hp
  refine ⟨h.1, ?_⟩
  change FourierReconstruction.reconstruct
    (TwoAngleRestriction.coefficients (WienerNormalRemainder.coefficients f)) (θ : 𝕋) = _
  rw [TwoAngleRestriction.reconstruct_apply h0]
  exact h.2

theorem tame_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 2 m * ‖g m‖))
    (hfs : wienerNorm ρ 1 f ≤ 1 / 2) (hgs : wienerNorm ρ 1 g ≤ 1 / 2) :
    Summable (fun m => weight ρ 1 m * ‖(remainder f - remainder g) m‖) ∧
      wienerNorm ρ 1 (remainder f - remainder g) ≤
        16 * (wienerNorm ρ 1 f+wienerNorm ρ 1 g) * wienerNorm ρ 2 (f - g)+
          4 * (wienerNorm ρ 2 f+wienerNorm ρ 2 g) * wienerNorm ρ 1 (f - g) := by
  have hf1 := (summable_lower (k := 1) hf).1
  have hg1 := (summable_lower (k := 1) hg).1
  have hf0 := (summable_lower (k := 0) hf1).2.trans hfs
  have hg0 := (summable_lower (k := 0) hg1).2.trans hgs
  have hF := TwoAngleFourierReconstruction.summable_of_weighted hρ 0
    (WienerNormalRemainder.weighted_bounds hρ hf hf0).1
  have hG := TwoAngleFourierReconstruction.summable_of_weighted hρ 0
    (WienerNormalRemainder.weighted_bounds hρ hg hg0).1
  have h := WienerNormalDifference.tame_normal_difference hρ hf hg hfs hgs
  have hr := TwoAngleRestriction.coefficients_weighted_bound hρ 1 h.1
  rw [TwoAngleRestriction.coefficients_sub hF hG] at hr
  exact ⟨hr.1,hr.2.trans h.2⟩

theorem full_weighted_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1 / 2) :
    Summable (fun m => weight ρ 0 m * ‖full f m‖) ∧
      Summable (fun m => weight ρ 1 m * ‖full f m‖) ∧
      wienerNorm ρ 0 (full f) ≤ 2 * wienerNorm ρ 1 f ∧
      wienerNorm ρ 1 (full f) ≤ 4 * wienerNorm ρ 2 f := by
  have hf1 := (summable_lower (k := 1) hf).1
  have h01 := (summable_lower (k := 0) hf1).2
  have hQ := weighted_bounds hρ hf (h01.trans hs)
  have hD0 := derivative_weighted 0 hf1
  have hD1 := derivative_weighted 1 hf
  have h0 := weighted_add (weight ρ 0) (fun m => (weight_pos ρ 0 m).le) _ _ hD0.1 hQ.1
  have h1 := weighted_add (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _ hD1.1 hQ.2.1
  have hE1 : 0 ≤ wienerNorm ρ 1 f := tsum_nonneg (fun m => mul_nonneg (weight_pos ρ 1 m).le (norm_nonneg _))
  have hE2 : 0 ≤ wienerNorm ρ 2 f := tsum_nonneg (fun m => mul_nonneg (weight_pos ρ 2 m).le (norm_nonneg _))
  refine ⟨h0.1,h1.1,?_,?_⟩
  · have hsmall := mul_le_mul_of_nonneg_right (h01.trans hs) hE1
    have hh : wienerNorm ρ 0 (full f) ≤ wienerNorm ρ 0 (derivativeCoefficients f)+wienerNorm ρ 0 (remainder f) := h0.2
    nlinarith only [hh,hD0.2,hQ.2.2.1,hsmall]
  · have hsmall := mul_le_mul_of_nonneg_right hs hE2
    have hh : wienerNorm ρ 1 (full f) ≤ wienerNorm ρ 1 (derivativeCoefficients f)+wienerNorm ρ 1 (remainder f) := h1.2
    nlinarith only [hh,hD1.2,hQ.2.2.2,hsmall]

theorem actual_full {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖))
    (hs : wienerNorm ρ 0 f ≤ 1 / 2) (θ : ℝ) :
    1 + angular f θ ≠ 0 ∧ angular (full f) θ = deriv (angular f) θ / (1 + angular f θ) := by
  have hf1 := (summable_lower (k := 1) hf).1
  have hc := CircularLogSeriesVelocity.summability_of_weighted hρ hf1
  have hD := summable_derivativeCoefficients hc.2
  have hQ := (weighted_bounds hρ hf hs).1
  have hQN : Summable (fun m => ‖remainder f m‖) := hQ.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => le_mul_of_one_le_left (norm_nonneg _) (WienerProjections.one_le_weight hρ 0 m))
  have h := actual_remainder hρ hf hs θ
  refine ⟨h.1, ?_⟩
  change FourierReconstruction.reconstruct (derivativeCoefficients f+remainder f) (θ : 𝕋) = _
  rw [FourierReconstruction.reconstruct_add hD hQN]
  change angular (derivativeCoefficients f) θ+angular (remainder f) θ = _
  rw [← (hasDerivAt_angular hc.1 hc.2 θ).deriv,h.2]
  ring


theorem full_tame_difference {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖))
    (hg : Summable (fun m => weight ρ 2 m * ‖g m‖))
    (hfs : wienerNorm ρ 1 f ≤ 1 / 2) (hgs : wienerNorm ρ 1 g ≤ 1 / 2) :
    Summable (fun m => weight ρ 1 m * ‖(full f - full g) m‖) ∧
      wienerNorm ρ 1 (full f - full g) ≤ wienerNorm ρ 2 (f - g)+
        16 * (wienerNorm ρ 1 f+wienerNorm ρ 1 g) * wienerNorm ρ 2 (f - g)+
          4 * (wienerNorm ρ 2 f+wienerNorm ρ 2 g) * wienerNorm ρ 1 (f - g) := by
  have hd := derivative_weighted 1
    (weighted_sub (weight ρ 2) (fun m => (weight_pos ρ 2 m).le) f g hf hg)
  have hq := tame_difference hρ hf hg hfs hgs
  have he : full f - full g = derivativeCoefficients (f - g)+(remainder f - remainder g) := by
    rw [full,full,← WienerNormalDifference.derivative_sub]
    abel
  have h := weighted_add (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _ hd.1 hq.1
  rw [he]
  refine ⟨h.1, ?_⟩
  have hb : wienerNorm ρ 1 (derivativeCoefficients (f - g)+(remainder f - remainder g)) ≤
      wienerNorm ρ 1 (derivativeCoefficients (f - g))+wienerNorm ρ 1 (remainder f - remainder g) := h.2
  exact (hb.trans (add_le_add hd.2 hq.2)).trans_eq (by ring)

end EulerLean.Patch.NormalQuotientCoefficients

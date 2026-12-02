import EulerLean.Patch.NormalQuotientCoefficients
import EulerLean.Patch.RadialSelfNormalExpansion

/-!
# Actual real-profile values of the one-angle normal quotient coefficients

Source PDF pp.82--84. Conjugate-symmetric graph coefficients have genuinely
conjugate-symmetric angular derivative coefficients. The actual absolutely
summable derivative reconstruction is therefore real, and the proved
profile derivative identifies it with the real physical radial derivative.

For genuine W(rho,2) input and E1<=1 / 2, the SAME full/remainder coefficient
arrays from NormalQuotientCoefficients reconstruct exactly the REAL values
`profile_theta/profile` and `profile_theta/profile-profile_theta`.
Reality of the quotient or of an assigned tangent is not an input. The
actual reconstructed graph, profile and derivative are used throughout.
No full radial PDE or complex-analytic real-part map is claimed.
-/

noncomputable section
namespace EulerLean.Patch.RadialNormalQuotientReality
open CircularMultiplier FourierAngularDerivative FourierRadialConstraints WienerNormalRemainder
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

theorem derivative_reality {f : ℤ → ℂ} (hr : ∀ m, f (-m) = star (f m)) (m : ℤ) :
    derivativeCoefficients f (-m) = star (derivativeCoefficients f m) := by
  simp only [derivativeCoefficients,Int.cast_neg,Complex.ofReal_neg,hr,star_mul,
    Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
  ring

theorem actual_derivative_real {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hd : Summable (fun m : ℤ => |(m:ℝ)| * ‖f m‖))
    (hr : ∀ m, f (-m) = star (f m)) (θ : ℝ) :
    deriv (angular f) θ = ((deriv (profile f) θ : ℝ) : ℂ) := by
  have hR := real_reconstruct (summable_derivativeCoefficients hd) (derivative_reality hr) (θ : 𝕋)
  have hD := (hasDerivAt_angular hf hd θ).deriv
  change ((angular (derivativeCoefficients f) θ).re : ℂ) = angular (derivativeCoefficients f) θ at hR
  rw [← hD,← RadialSelfNormalExpansion.derivative_profile hf hd θ] at hR
  exact hR.symm

theorem actual_full {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1 / 2)
    (hr : ∀ m, f (-m) = star (f m)) (θ : ℝ) :
    angular (NormalQuotientCoefficients.full f) θ = ((deriv (profile f) θ / profile f θ : ℝ):ℂ) := by
  have hf1 := (summable_lower (k := 1) hf).1
  have hc := CircularLogSeriesVelocity.summability_of_weighted hρ hf1
  have h0 := (summable_lower (k := 0) hf1).2.trans hs
  have hQ := (NormalQuotientCoefficients.actual_full hρ hf h0 θ).2
  have hP := profile_complex hc.1 hr θ
  change (profile f θ : ℂ) = 1+angular f θ at hP
  rw [actual_derivative_real hc.1 hc.2 hr θ,← hP] at hQ
  simpa only [Complex.ofReal_div] using hQ

theorem actual_remainder {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1 / 2)
    (hr : ∀ m, f (-m) = star (f m)) (θ : ℝ) :
    angular (NormalQuotientCoefficients.remainder f) θ =
      ((deriv (profile f) θ / profile f θ-deriv (profile f) θ : ℝ):ℂ) := by
  have hf1 := (summable_lower (k := 1) hf).1
  have hc := CircularLogSeriesVelocity.summability_of_weighted hρ hf1
  have h0 := (summable_lower (k := 0) hf1).2.trans hs
  have hQ := (NormalQuotientCoefficients.actual_remainder hρ hf h0 θ).2
  have hP := profile_complex hc.1 hr θ
  change (profile f θ : ℂ) = 1+angular f θ at hP
  rw [actual_derivative_real hc.1 hc.2 hr θ,← hP] at hQ
  simpa only [Complex.ofReal_div,Complex.ofReal_sub] using hQ

end EulerLean.Patch.RadialNormalQuotientReality

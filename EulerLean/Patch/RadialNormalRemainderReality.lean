import EulerLean.Patch.RadialNormalRemainderValue

/-!
# Actual conjugate reality of the physical normal-remainder coefficients

Source PDF pp.82--86. The actual fixed-graph value theorem reconstructs
these SAME coefficients as a REAL scalar function. Surjectivity of the
real angular quotient gives reality at EVERY circle point. Actual
conjugate-reflection reconstruction and recovery of its Fourier
coefficients then prove the literal symmetry F(-m)=conj(F(m)).

Genuine absolute coefficient summability precedes reconstruction and
coefficient recovery. No Fourier injectivity, assigned coefficient
reality, complex-holomorphic projection or contour dynamics is assumed.
-/

noncomputable section
namespace EulerLean.Patch.RadialNormalRemainderReality
open CircularMultiplier FourierReconstruction WienerReality WienerRadialProjection RadialNormalRemainder
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

theorem reality_of_real_reconstruction {F : ℤ → ℂ}
    (hF : Summable (fun m => ‖F m‖)) (hr : ∀ θ : 𝕋, star (reconstruct F θ) = reconstruct F θ) (m : ℤ) :
    F (-m) = star (F m) := by
  have hRF := summable_norm_coefficientReflection hF
  have he : reconstruct (coefficientReflection F) = reconstruct F := by
    ext θ
    exact (reconstruct_reflection hF θ).trans (hr θ)
  have hc := congrArg (fun G : C(𝕋,ℂ) => fourierCoeff G (-m)) he
  rw [fourierCoeff_reconstruct hRF,fourierCoeff_reconstruct hF] at hc
  simpa only [coefficientReflection,neg_neg] using hc.symm

theorem reconstruction_real {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1 / 2)
    (hr : ∀ m, f (-m) = star (f m)) (ε : ℝ) (θ : 𝕋) :
    star (reconstruct (coefficients ε f) θ) = reconstruct (coefficients ε f) θ := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
  change star (FourierAngularDerivative.angular (coefficients ε f) t) =
    FourierAngularDerivative.angular (coefficients ε f) t
  rw [RadialNormalRemainderValue.actual_remainder hρ hf hs hr ε t]
  simp

theorem coefficients_reality {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1 / 2)
    (hr : ∀ m, f (-m) = star (f m)) (ε : ℝ) (m : ℤ) :
    coefficients ε f (-m) = star (coefficients ε f m) := by
  have hN := (RadialNormalRemainder.weighted_bound hρ hf hs ε).1
  have hn := (CircularLogSeriesVelocity.summability_of_weighted hρ hN).1
  exact reality_of_real_reconstruction hn (reconstruction_real hρ hf hs hr ε) m

end EulerLean.Patch.RadialNormalRemainderReality

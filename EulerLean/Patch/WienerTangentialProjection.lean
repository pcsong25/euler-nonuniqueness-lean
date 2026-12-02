import EulerLean.Patch.WienerRadialProjection
import Mathlib.Tactic

/-!
# Actual real-linear tangential projection of a complex Fourier velocity

Source PDF pp.82--84. The literal operation is
`realPart ((-I) * shift(-1) f)`. Genuine weighted summability is derived
before its norm estimate at EVERY natural order and nonnegative radius.
Its reconstructed function is exactly Im(exp(-I*theta)*reconstruct f).
The operator costs 2^k*exp(rho) and no additional input derivative.

Subtraction commutes with the actual shift, real-part, radial and tangential
operations; the matching difference estimate uses genuine summability of
both inputs before subtraction. These operations are physical REAL-linear;
no complex-holomorphic real-part map or contour PDE is claimed.
-/

noncomputable section
namespace EulerLean.Patch.WienerTangentialProjection
open CircularMultiplier WienerRadialProjection WienerLogDifference FourierReconstruction
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

def tangential (f : ℤ → ℂ) : ℤ → ℂ :=
  WienerRadialProjection.realPart ((-Complex.I) • shift (-1) f)

theorem realPart_sub (f g : ℤ → ℂ) :
    WienerRadialProjection.realPart f-WienerRadialProjection.realPart g =
      WienerRadialProjection.realPart (f-g) := by
  funext m
  simp only [WienerRadialProjection.realPart,WienerReality.coefficientReflection,
    Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,Complex.star_def,map_sub]
  ring

theorem shift_sub (d : ℤ) (f g : ℤ → ℂ) : shift d f-shift d g = shift d (f-g) := rfl

theorem radial_sub (f g : ℤ → ℂ) : radial f-radial g = radial (f-g) := by
  simpa only [radial,shift_sub] using realPart_sub (shift (-1) f) (shift (-1) g)

theorem tangential_sub (f g : ℤ → ℂ) : tangential f-tangential g = tangential (f-g) := by
  unfold tangential
  rw [realPart_sub,← smul_sub,shift_sub]

theorem weighted_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m * ‖f m‖)) :
    Summable (fun m => weight ρ k m * ‖tangential f m‖) ∧
      wienerNorm ρ k (tangential f) ≤ (2:ℝ)^k * Real.exp ρ * wienerNorm ρ k f := by
  have hS := shift_weighted hρ k (-1) hf
  have hI : Summable (fun m => weight ρ k m * ‖((-Complex.I) • shift (-1) f) m‖) := by
    simpa only [Pi.smul_apply,norm_smul,norm_neg,Complex.norm_I,one_mul] using hS.1
  have he : wienerNorm ρ k ((-Complex.I) • shift (-1) f) = wienerNorm ρ k (shift (-1) f) := by
    simp only [wienerNorm,Pi.smul_apply,norm_smul,norm_neg,Complex.norm_I,one_mul]
  have hR := realPart_weighted ρ k hI
  rw [he] at hR
  exact ⟨hR.1,hR.2.trans (by simpa only [weight,Int.cast_neg,Int.cast_one,abs_neg,abs_one,
    one_add_one_eq_two,mul_one] using hS.2)⟩

theorem weighted_difference {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m * ‖f m‖))
    (hg : Summable (fun m => weight ρ k m * ‖g m‖)) :
    Summable (fun m => weight ρ k m * ‖(tangential f-tangential g) m‖) ∧
      wienerNorm ρ k (tangential f-tangential g) ≤ (2:ℝ)^k * Real.exp ρ * wienerNorm ρ k (f-g) := by
  rw [tangential_sub]
  exact weighted_bound hρ k (weighted_sub _ (fun m => (weight_pos ρ k m).le) f g hf hg)

theorem reconstruct_tangential {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (θ : 𝕋) :
    reconstruct (tangential f) θ = (((fourier (-1) θ * reconstruct f θ).im : ℝ):ℂ) := by
  have hS : Summable (fun m => ‖shift (-1) f m‖) :=
    hf.comp_injective (fun _ _ h => sub_left_inj.mp h)
  have hI : Summable (fun m => ‖((-Complex.I) • shift (-1) f) m‖) := by
    simpa only [Pi.smul_apply,norm_smul,norm_neg,Complex.norm_I,one_mul] using hS
  rw [tangential,reconstruct_realPart hI,reconstruct_smul hS,reconstruct_shift (-1) hf]
  simp only [ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

end EulerLean.Patch.WienerTangentialProjection

import EulerLean.Patch.WienerDividedDifferenceFunctions
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Actual T-minus reflection and the real radial chord logarithm

Source PDF p.83, (7.15). Genuine summability precedes reflection of the
one- and two-angle series. This identifies the actual T-minus function
with its off-diagonal quotient. For an actual real reconstructed graph,
T-minus is the conjugate of T-plus. Coefficient conjugate symmetry is
also proved to give an actual real graph, rather than assumed to do so.

The literal radial chord factors as the unit chord times (1+T-plus).
The small source Wiener norm proves this second factor nonzero. Real
logarithms of norms, equivalently real parts of principal complex logs,
then give (7.15) off the diagonal. No branch-dependent complex log
product law, diagonal 0/0 value, contour equation or PDE is assumed.
-/

noncomputable section
namespace EulerLean.Patch.WienerChordLog
open Set Filter Complex WienerConvolution WienerDividedDifference WienerDividedDifferenceFunctions
open scoped Topology
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

theorem fourier_argument_neg (m : ℤ) (θ : 𝕋) : fourier m (-θ) = fourier (-m) θ := by
  simp only [fourier_apply, smul_neg, neg_smul]

theorem fourier_argument_add (m : ℤ) (θ β : 𝕋) :
    fourier m (θ + β) = fourier m θ * fourier m β := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem reconstruct_reflection {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (θ : 𝕋) :
    FourierReconstruction.reconstruct (reflection f) θ = FourierReconstruction.reconstruct f (-θ) := by
  have hr : Summable (fun m => ‖reflection f m‖) := by
    simpa only [Function.comp_def, reflection] using hf.comp_injective neg_injective
  rw [FourierReconstruction.apply_eq_tsum hr θ, FourierReconstruction.apply_eq_tsum hf (-θ)]
  rw [← (Equiv.neg ℤ).tsum_eq (fun m => f m * fourier m (-θ))]
  apply tsum_congr
  intro m
  simp only [reflection, Equiv.neg_apply, fourier_argument_neg, neg_neg]

theorem reconstruct_pair_reflection {f : ℤ × ℤ → ℂ} (hf : Summable (fun p => ‖f p‖))
    (x : 𝕋 × 𝕋) :
    TwoAngleFourierReconstruction.reconstruct (fun p => f (-p)) x =
      TwoAngleFourierReconstruction.reconstruct f (-x) := by
  have hr := hf.comp_injective neg_injective
  rw [TwoAngleFourierReconstruction.apply_eq_tsum hr x,
    TwoAngleFourierReconstruction.apply_eq_tsum hf (-x)]
  rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq
    (fun p => f p * (fourier p.1 (-x).1 * fourier p.2 (-x).2))]
  apply tsum_congr
  intro p
  simp only [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg, fourier_argument_neg, neg_neg]

theorem reconstruct_real {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hreal : ∀ m, f (-m) = star (f m)) (θ : 𝕋) :
    star (FourierReconstruction.reconstruct f θ) = FourierReconstruction.reconstruct f θ := by
  have hs := (FourierReconstruction.hasSum_apply hf θ).summable
  rw [FourierReconstruction.apply_eq_tsum hf θ]
  change Complex.conjCLE.toContinuousLinearMap (∑' m, f m * fourier m θ) = _
  rw [Complex.conjCLE.toContinuousLinearMap.map_tsum hs]
  change (∑' m, star (f m * fourier m θ)) = _
  rw [← (Equiv.neg ℤ).tsum_eq (fun m => star (f m * fourier m θ))]
  apply tsum_congr
  intro m
  simp only [Equiv.neg_apply, hreal, fourier_neg, Complex.star_def, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

theorem minus_offDiagonal {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖))
    (x : 𝕋 × 𝕋) (hx : fourier 1 x.1 ≠ fourier 1 x.2) :
    TwoAngleFourierReconstruction.reconstruct (minusCoefficients f) x =
      (fourier (-1) x.1 * FourierReconstruction.reconstruct f x.1 -
        fourier (-1) x.2 * FourierReconstruction.reconstruct f x.2) /
          (fourier (-1) x.1 - fourier (-1) x.2) := by
  have hr : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖reflection f m‖) := by
    simpa only [Function.comp_def, reflection, weight_reflection] using hf.comp_injective neg_injective
  have h0 : Summable (fun m => ‖f m‖) := hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => le_mul_of_one_le_left (norm_nonneg _) (WienerProjections.one_le_weight hρ 1 m))
  have hp := TwoAngleFourierReconstruction.summable_of_weighted hρ 0 (plus_bound ρ 0 (reflection f) hr).1
  change TwoAngleFourierReconstruction.reconstruct (fun p => plusCoefficients (reflection f) (-p)) x = _
  rw [reconstruct_pair_reflection hp x]
  have hx' : fourier 1 (-x).1 ≠ fourier 1 (-x).2 := by
    intro he
    apply hx
    have hh := congrArg (star : ℂ → ℂ) he
    simpa only [Prod.fst_neg, Prod.snd_neg, fourier_argument_neg, fourier_neg,
      Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply] using hh
  rw [plus_offDiagonal hρ hr (-x) hx']
  simp only [Prod.fst_neg, Prod.snd_neg, fourier_argument_neg, reconstruct_reflection h0, neg_neg]

theorem minus_eq_star_plus {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖))
    (hreal : ∀ θ, star (FourierReconstruction.reconstruct f θ) = FourierReconstruction.reconstruct f θ)
    (x : 𝕋 × 𝕋) (hx : fourier 1 x.1 ≠ fourier 1 x.2) :
    TwoAngleFourierReconstruction.reconstruct (minusCoefficients f) x =
      star (TwoAngleFourierReconstruction.reconstruct (plusCoefficients f) x) := by
  rw [minus_offDiagonal hρ hf x hx, plus_offDiagonal hρ hf x hx]
  simp only [star_div₀, star_sub, star_mul, hreal, fourier_neg, Complex.star_def]
  congr 1
  ring

def chord (f : ℤ → ℂ) (x : 𝕋 × 𝕋) : ℂ :=
  (1 + FourierReconstruction.reconstruct f x.1) * fourier 1 x.1 -
    (1 + FourierReconstruction.reconstruct f x.2) * fourier 1 x.2

theorem chord_factorization {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖)) (x : 𝕋 × 𝕋) :
    chord f x = (fourier 1 x.1 - fourier 1 x.2) *
      (1 + TwoAngleFourierReconstruction.reconstruct (plusCoefficients f) x) := by
  have h0 : Summable (fun m => ‖f m‖) := hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => le_mul_of_one_le_left (norm_nonneg _) (WienerProjections.one_le_weight hρ 1 m))
  have hp := TwoAngleFourierReconstruction.summable_of_weighted hρ 0 (plus_bound ρ 0 f hf).1
  rw [mul_add, mul_one, plus_numerator h0 hp x]
  unfold chord
  ring

theorem norm_unit_chord (θ β : 𝕋) :
    ‖fourier 1 θ - fourier 1 β‖ = ‖fourier 1 (θ - β) - 1‖ := by
  have he : fourier 1 θ - fourier 1 β = (fourier 1 (θ - β) - 1) * fourier 1 β := by
    have hh := fourier_argument_add 1 (θ - β) β
    rw [sub_add_cancel] at hh
    rw [hh]
    ring
  rw [he, norm_mul]
  simp only [fourier_apply, Circle.norm_coe, mul_one]

theorem chord_log_factorization {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖))
    (hsmall : CircularMultiplier.wienerNorm ρ 1 f < 1)
    (hreal : ∀ θ, star (FourierReconstruction.reconstruct f θ) = FourierReconstruction.reconstruct f θ)
    (x : 𝕋 × 𝕋) (hx : fourier 1 x.1 ≠ fourier 1 x.2) :
    Real.log ‖chord f x‖ = (CircularLogFourier.kernel 1 (x.1 - x.2)).re +
      (1 / 2 : ℝ) * ((Complex.log (1 + TwoAngleFourierReconstruction.reconstruct (plusCoefficients f) x)).re +
        (Complex.log (1 + TwoAngleFourierReconstruction.reconstruct (minusCoefficients f) x)).re) := by
  let p := TwoAngleFourierReconstruction.reconstruct (plusCoefficients f) x
  have hpn : ‖p‖ < 1 :=
    (((TwoAngleFourierReconstruction.reconstruct (plusCoefficients f)).norm_coe_le_norm x).trans
      (norm_plus_le hρ hf)).trans_lt hsmall
  have hp : 1 + p ≠ 0 := by
    intro h
    have he : p = -(1 : ℂ) := by linear_combination h
    rw [he, norm_neg, norm_one] at hpn
    exact (lt_irrefl (1 : ℝ)) hpn
  have hm : ‖1 + TwoAngleFourierReconstruction.reconstruct (minusCoefficients f) x‖ = ‖1 + p‖ := by
    rw [minus_eq_star_plus hρ hf hreal x hx]
    change ‖1 + star p‖ = _
    rw [← star_one, ← star_add, norm_star]
    simp only [star_one]
  rw [chord_factorization hρ hf x, norm_mul, Real.log_mul
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)) (norm_ne_zero_iff.mpr hp),
    norm_unit_chord, Complex.log_re, Complex.log_re, hm]
  simp only [CircularLogFourier.kernel, Complex.ofReal_re]
  dsimp only [p]
  ring

theorem real_radial_chord_log {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖))
    (hsmall : CircularMultiplier.wienerNorm ρ 1 f < 1)
    (hreal : ∀ m, f (-m) = star (f m)) (x : 𝕋 × 𝕋)
    (hx : fourier 1 x.1 ≠ fourier 1 x.2) :
    (∀ θ : 𝕋, 0 < 1 + (FourierReconstruction.reconstruct f θ).re) ∧
      Real.log ‖(1 + (FourierReconstruction.reconstruct f x.1).re) • fourier 1 x.1 -
        (1 + (FourierReconstruction.reconstruct f x.2).re) • fourier 1 x.2‖ =
        (CircularLogFourier.kernel 1 (x.1 - x.2)).re + (1 / 2 : ℝ) *
          ((Complex.log (1 + TwoAngleFourierReconstruction.reconstruct (plusCoefficients f) x)).re +
            (Complex.log (1 + TwoAngleFourierReconstruction.reconstruct (minusCoefficients f) x)).re) := by
  have h0 : Summable (fun m => ‖f m‖) := hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => le_mul_of_one_le_left (norm_nonneg _) (WienerProjections.one_le_weight hρ 1 m))
  have hR (θ : 𝕋) : star (FourierReconstruction.reconstruct f θ) = FourierReconstruction.reconstruct f θ :=
    reconstruct_real h0 hreal θ
  have heq (θ : 𝕋) : ((FourierReconstruction.reconstruct f θ).re : ℂ) =
      FourierReconstruction.reconstruct f θ := Complex.conj_eq_iff_re.mp (hR θ)
  have hsum : (∑' m, ‖f m‖) ≤ CircularMultiplier.wienerNorm ρ 1 f :=
    Summable.tsum_le_tsum (fun m => le_mul_of_one_le_left (norm_nonneg _)
      (WienerProjections.one_le_weight hρ 1 m)) h0 hf
  refine ⟨?_, ?_⟩
  · intro θ
    have hn : ‖FourierReconstruction.reconstruct f θ‖ < 1 :=
      ((FourierReconstruction.norm_apply_le h0 θ).trans hsum).trans_lt hsmall
    have hl := (abs_le.mp (Complex.abs_re_le_norm (FourierReconstruction.reconstruct f θ))).1
    linarith
  · have hc : (1 + (FourierReconstruction.reconstruct f x.1).re) • fourier 1 x.1 -
        (1 + (FourierReconstruction.reconstruct f x.2).re) • fourier 1 x.2 = chord f x := by
      simp only [RCLike.real_smul_eq_coe_mul, chord]
      push_cast
      convert! congrArg₂ (fun a b : ℂ => (1 + a) * fourier 1 x.1 - (1 + b) * fourier 1 x.2)
        (heq x.1) (heq x.2) using 1
    rw [hc]
    exact chord_log_factorization hρ hf hsmall hR x hx

end EulerLean.Patch.WienerChordLog

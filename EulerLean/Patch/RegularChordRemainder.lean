import EulerLean.Patch.WienerChordLog
import EulerLean.Patch.WienerLogEvaluation
import EulerLean.Patch.CircularLogSeriesVelocity
import EulerLean.Patch.RadialChordLog
import EulerLean.Patch.RegularLogRemainderVelocity

/-!
# The actual radial chord logarithm and its coefficient remainder

Source PDF p.83, (7.15). Small first-order Wiener norm and actual real
symmetry give the principal-log conjugation identity in the right half
plane. Genuine summability of the coefficient logarithm precedes its
evaluation. The SAME linear/remainder arrays used by the regular-log
velocity are reconstructed. Off-diagonal chord identities are transferred
through the actual null pole set for EVERY observation angle. Genuine
singular row integrability precedes the three-term angular integral split,
also after multiplication by any actual continuous angular weight.

This is a function identity for a fixed radial graph. It does not assert
a contour evolution, a Frechet derivative or the full nonlinear estimate.
-/

noncomputable section
namespace EulerLean.Patch.RegularChordRemainder
open Set Filter MeasureTheory Complex CircularMultiplier WienerConvolution
open WienerDividedDifference WienerLogSeries WienerLogDifference
open scoped Topology Interval
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

theorem log_conjugate_of_small {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.log (1 + star z) = star (Complex.log (1 + z)) := by
  have harg := Complex.slitPlane_arg_ne_pi (Complex.mem_slitPlane_of_norm_lt_one hz)
  simpa only [Complex.star_def, map_add, map_one] using Complex.log_conj (1 + z) harg

theorem half_logs_real {z : ℂ} (hz : ‖z‖ < 1) :
    (1 / 2 : ℂ) * (Complex.log (1 + z) + Complex.log (1 + star z)) =
      (((1 / 2 : ℝ) * ((Complex.log (1 + z)).re +
        (Complex.log (1 + star z)).re) : ℝ) : ℂ) := by
  rw [log_conjugate_of_small hz]
  apply Complex.ext <;> simp

theorem summable_logRemainder_zero {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℤ × ℤ → ℂ}
    (hF : Summable (fun p => pairWeight ρ 0 p * ‖F p‖))
    (hs : pairWienerNorm ρ 0 F ≤ 1 / 2) :
    Summable (fun p => pairWeight ρ 0 p * ‖logRemainder F p‖) := by
  have hl := pair_weight_laws hρ
  have hv (p q : ℤ × ℤ) : pairWeight ρ 0 (p + q) ≤
      pairWeight ρ 0 p * pairWeight ρ 0 q + pairWeight ρ 0 p * pairWeight ρ 0 q :=
    (hl.2.2.1 p q).trans (le_add_of_nonneg_right
      (mul_nonneg (pairWeight_pos ρ 0 p).le (pairWeight_pos ρ 0 q).le))
  obtain ⟨g, hg, _, _, _, he⟩ := exists_log_remainder _ _ hl.1 (fun _ => le_rfl)
    hl.2.2.1 hv F hF hs
  have hgF : g = logRemainder F := funext (fun p => (he p).2)
  rwa [hgF] at hg

theorem logRemainder_evaluation_zero {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℤ × ℤ → ℂ}
    (hF : Summable (fun p => pairWeight ρ 0 p * ‖F p‖))
    (hs : pairWienerNorm ρ 0 F ≤ 1 / 2) (x : 𝕋 × 𝕋) :
    TwoAngleFourierReconstruction.reconstruct (logRemainder F) x =
      Complex.log (1 + TwoAngleFourierReconstruction.reconstruct F x) -
        TwoAngleFourierReconstruction.reconstruct F x := by
  have hl := pair_weight_laws hρ
  have hv (p q : ℤ × ℤ) : pairWeight ρ 0 (p + q) ≤
      pairWeight ρ 0 p * pairWeight ρ 0 q + pairWeight ρ 0 p * pairWeight ρ 0 q :=
    (hl.2.2.1 p q).trans (le_add_of_nonneg_right
      (mul_nonneg (pairWeight_pos ρ 0 p).le (pairWeight_pos ρ 0 q).le))
  exact WienerLogEvaluation.reconstruct_log_remainder _ _ hl.1 (fun _ => le_rfl)
    hl.2.2.1 hv F hF hs x

theorem reconstruct_half_logs {ρ : ℝ} (hρ : 0 ≤ ρ) {F G : ℤ × ℤ → ℂ}
    (hF : Summable (fun p => pairWeight ρ 0 p * ‖F p‖))
    (hG : Summable (fun p => pairWeight ρ 0 p * ‖G p‖))
    (hsF : pairWienerNorm ρ 0 F ≤ 1 / 2) (hsG : pairWienerNorm ρ 0 G ≤ 1 / 2)
    (x : 𝕋 × 𝕋) :
    TwoAngleFourierReconstruction.reconstruct
      ((1 / 2 : ℂ) • (F + G) + (1 / 2 : ℂ) • (logRemainder F + logRemainder G)) x =
      (1 / 2 : ℂ) * (Complex.log (1 + TwoAngleFourierReconstruction.reconstruct F x) +
        Complex.log (1 + TwoAngleFourierReconstruction.reconstruct G x)) := by
  have hf := TwoAngleFourierReconstruction.summable_of_weighted hρ 0 hF
  have hg := TwoAngleFourierReconstruction.summable_of_weighted hρ 0 hG
  have hrF := TwoAngleFourierReconstruction.summable_of_weighted hρ 0
    (summable_logRemainder_zero hρ hF hsF)
  have hrG := TwoAngleFourierReconstruction.summable_of_weighted hρ 0
    (summable_logRemainder_zero hρ hG hsG)
  have hfg := WienerLogDifference.weighted_add (fun _ : ℤ × ℤ => (1 : ℝ))
    (fun _ => by norm_num) F G (by simpa using hf) (by simpa using hg)
  have hrr := WienerLogDifference.weighted_add (fun _ : ℤ × ℤ => (1 : ℝ))
    (fun _ => by norm_num) (logRemainder F) (logRemainder G)
    (by simpa using hrF) (by simpa using hrG)
  have hfg' : Summable (fun p => ‖(F + G) p‖) := by simpa using hfg.1
  have hrr' : Summable (fun p => ‖(logRemainder F + logRemainder G) p‖) := by simpa using hrr.1
  rw [TwoAngleFourierReconstruction.reconstruct_add
    (by simpa only [Pi.smul_apply, norm_smul] using hfg'.mul_left ‖(1 / 2 : ℂ)‖)
    (by simpa only [Pi.smul_apply, norm_smul] using hrr'.mul_left ‖(1 / 2 : ℂ)‖),
    TwoAngleFourierReconstruction.reconstruct_smul hfg',
    TwoAngleFourierReconstruction.reconstruct_smul hrr',
    TwoAngleFourierReconstruction.reconstruct_add hf hg,
    TwoAngleFourierReconstruction.reconstruct_add hrF hrG]
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [logRemainder_evaluation_zero hρ hF hsF x, logRemainder_evaluation_zero hρ hG hsG x]
  ring

theorem complex_chord_log {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖))
    (hs : wienerNorm ρ 1 f ≤ 1 / 2)
    (hreal : ∀ θ, star (FourierReconstruction.reconstruct f θ) = FourierReconstruction.reconstruct f θ)
    (x : 𝕋 × 𝕋) (hx : fourier 1 x.1 ≠ fourier 1 x.2) :
    (Real.log ‖WienerChordLog.chord f x‖ : ℂ) = CircularLogFourier.kernel 1 (x.1 - x.2) +
      (1 / 2 : ℂ) *
        (Complex.log (1 + TwoAngleFourierReconstruction.reconstruct (plusCoefficients f) x) +
          Complex.log (1 + TwoAngleFourierReconstruction.reconstruct (minusCoefficients f) x)) := by
  have hlt : wienerNorm ρ 1 f < 1 := hs.trans_lt (by norm_num)
  have hp : ‖TwoAngleFourierReconstruction.reconstruct (plusCoefficients f) x‖ < 1 :=
    (((TwoAngleFourierReconstruction.reconstruct (plusCoefficients f)).norm_coe_le_norm x).trans
      (WienerDividedDifferenceFunctions.norm_plus_le hρ hf)).trans_lt hlt
  have he := half_logs_real hp
  rw [← WienerChordLog.minus_eq_star_plus hρ hf hreal x hx] at he
  rw [he, WienerChordLog.chord_log_factorization hρ hf hlt hreal x hx]
  simp only [CircularLogFourier.kernel, Complex.ofReal_re, Complex.ofReal_add]

theorem ae_fourier_ne (θ : ℝ) :
    ∀ᵐ β : ℝ ∂(volume : Measure ℝ), fourier 1 (θ : 𝕋) ≠ fourier 1 (β : 𝕋) := by
  filter_upwards [RadialChordLog.ae_unit_chord_ne θ] with β hβ
  rw [CircularLogFourier.fourier_coe_source, CircularLogFourier.fourier_coe_source]
  norm_num only [Int.cast_one, mul_one]
  simpa only [circleMap, zero_add, Complex.ofReal_one, one_mul, mul_one, mul_comm] using sub_ne_zero.mp hβ

theorem real_radial_chord_complex_log {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖))
    (hs : wienerNorm ρ 1 f ≤ 1 / 2) (hreal : ∀ m, f (-m) = star (f m))
    (x : 𝕋 × 𝕋) (hx : fourier 1 x.1 ≠ fourier 1 x.2) :
    (Real.log ‖(1 + (FourierReconstruction.reconstruct f x.1).re) • fourier 1 x.1 -
      (1 + (FourierReconstruction.reconstruct f x.2).re) • fourier 1 x.2‖ : ℂ) =
      CircularLogFourier.kernel 1 (x.1 - x.2) + (1 / 2 : ℂ) *
        (Complex.log (1 + TwoAngleFourierReconstruction.reconstruct (plusCoefficients f) x) +
          Complex.log (1 + TwoAngleFourierReconstruction.reconstruct (minusCoefficients f) x)) := by
  have h0 : Summable (fun m => ‖f m‖) := hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => le_mul_of_one_le_left (norm_nonneg _) (WienerProjections.one_le_weight hρ 1 m))
  have hr := WienerChordLog.reconstruct_real h0 hreal
  have heq (θ : 𝕋) : ((FourierReconstruction.reconstruct f θ).re : ℂ) =
      FourierReconstruction.reconstruct f θ := Complex.conj_eq_iff_re.mp (hr θ)
  have hc : (1 + (FourierReconstruction.reconstruct f x.1).re) • fourier 1 x.1 -
      (1 + (FourierReconstruction.reconstruct f x.2).re) • fourier 1 x.2 = WienerChordLog.chord f x := by
    simp only [RCLike.real_smul_eq_coe_mul, WienerChordLog.chord]
    push_cast
    convert! congrArg₂ (fun a b : ℂ => (1 + a) * fourier 1 x.1 - (1 + b) * fourier 1 x.2)
      (heq x.1) (heq x.2) using 1
  rw [hc]
  exact complex_chord_log hρ hf hs hr x hx

theorem summable_linear_remainder {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1 / 2) :
    Summable (fun p => pairWeight ρ 0 p * ‖RegularLogRemainderVelocity.linear f p‖) ∧
      Summable (fun p => pairWeight ρ 0 p * ‖RegularLogRemainderVelocity.remainder f p‖) ∧
      Summable (fun p => pairWeight ρ 0 p *
        ‖(RegularLogRemainderVelocity.linear f + RegularLogRemainderVelocity.remainder f) p‖) := by
  have hp := plus_bound ρ 0 f hf
  have hm := minus_bound ρ 0 f hf
  have hrp := summable_logRemainder_zero hρ hp.1 (hp.2.trans hs)
  have hrm := summable_logRemainder_zero hρ hm.1 (hm.2.trans hs)
  have hl := (RegularLogRemainderVelocity.linear_bound ρ 0 hf).1
  have hr := (RegularLogRemainderVelocity.pair_smul ρ 0 (1 / 2 : ℂ) _
    (RegularLogRemainderVelocity.pair_add ρ 0 _ _ hrp hrm).1).1
  exact ⟨hl, hr, (RegularLogRemainderVelocity.pair_add ρ 0 _ _ hl hr).1⟩

theorem reconstruct_linear_remainder {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖)) (hs : wienerNorm ρ 1 f ≤ 1 / 2)
    (x : 𝕋 × 𝕋) :
    TwoAngleFourierReconstruction.reconstruct
      (RegularLogRemainderVelocity.linear f + RegularLogRemainderVelocity.remainder f) x =
      (1 / 2 : ℂ) *
        (Complex.log (1 + TwoAngleFourierReconstruction.reconstruct (plusCoefficients f) x) +
          Complex.log (1 + TwoAngleFourierReconstruction.reconstruct (minusCoefficients f) x)) := by
  have hp := plus_bound ρ 0 f hf
  have hm := minus_bound ρ 0 f hf
  exact reconstruct_half_logs hρ hp.1 hm.1 (hp.2.trans hs) (hm.2.trans hs) x

theorem real_chord_eq_reconstruction {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖))
    (hs : wienerNorm ρ 1 f ≤ 1 / 2) (hreal : ∀ m, f (-m) = star (f m))
    (x : 𝕋 × 𝕋) (hx : fourier 1 x.1 ≠ fourier 1 x.2) :
    (Real.log ‖(1 + (FourierReconstruction.reconstruct f x.1).re) • fourier 1 x.1 -
      (1 + (FourierReconstruction.reconstruct f x.2).re) • fourier 1 x.2‖ : ℂ) =
      CircularLogFourier.kernel 1 (x.1 - x.2) +
        TwoAngleFourierReconstruction.reconstruct
          (RegularLogRemainderVelocity.linear f + RegularLogRemainderVelocity.remainder f) x := by
  rw [reconstruct_linear_remainder hρ hf hs x]
  exact real_radial_chord_complex_log hρ hf hs hreal x hx

/-- The literal real radial graph chord on two real angular parameters. -/
def radialChord (f : ℤ → ℂ) (θ β : ℝ) : ℂ :=
  (1 + (FourierReconstruction.reconstruct f (θ : 𝕋)).re) • fourier 1 (θ : 𝕋) -
    (1 + (FourierReconstruction.reconstruct f (β : 𝕋)).re) • fourier 1 (β : 𝕋)

theorem radialChord_eq_exp (f : ℤ → ℂ) (θ β : ℝ) :
    radialChord f θ β =
      (1 + (FourierReconstruction.reconstruct f (θ : 𝕋)).re) • Complex.exp (Complex.I * θ) -
        (1 + (FourierReconstruction.reconstruct f (β : 𝕋)).re) • Complex.exp (Complex.I * β) := by
  simp only [radialChord, CircularLogFourier.fourier_coe_source, Int.cast_one, mul_one]

theorem ae_radialChord_log {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖))
    (hs : wienerNorm ρ 1 f ≤ 1 / 2) (hreal : ∀ m, f (-m) = star (f m)) (θ : ℝ) :
    ∀ᵐ β : ℝ ∂(volume : Measure ℝ), (Real.log ‖radialChord f θ β‖ : ℂ) =
      (CircularLogFourier.L0 (θ - β) : ℂ) +
        TwoAngleFourierReconstruction.reconstruct
          (RegularLogRemainderVelocity.linear f + RegularLogRemainderVelocity.remainder f)
          ((θ : 𝕋), (β : 𝕋)) := by
  filter_upwards [ae_fourier_ne θ] with β hβ
  have hh := real_chord_eq_reconstruction hρ hf hs hreal ((θ : 𝕋), (β : 𝕋)) hβ
  simpa only [radialChord, ← AddCircle.coe_sub, CircularLogFourier.kernel_one_coe] using hh

theorem ae_radialChord_log_split {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖))
    (hs : wienerNorm ρ 1 f ≤ 1 / 2) (hreal : ∀ m, f (-m) = star (f m)) (θ : ℝ) :
    ∀ᵐ β : ℝ ∂(volume : Measure ℝ), (Real.log ‖radialChord f θ β‖ : ℂ) =
      (CircularLogFourier.L0 (θ - β) : ℂ) +
        TwoAngleFourierReconstruction.reconstruct (RegularLogRemainderVelocity.linear f)
          ((θ : 𝕋), (β : 𝕋)) +
        TwoAngleFourierReconstruction.reconstruct (RegularLogRemainderVelocity.remainder f)
          ((θ : 𝕋), (β : 𝕋)) := by
  have hSum := summable_linear_remainder hρ hf hs
  have hl := TwoAngleFourierReconstruction.summable_of_weighted hρ 0 hSum.1
  have hr := TwoAngleFourierReconstruction.summable_of_weighted hρ 0 hSum.2.1
  filter_upwards [ae_radialChord_log hρ hf hs hreal θ] with β hβ
  rw [hβ, TwoAngleFourierReconstruction.reconstruct_add hl hr]
  simp only [ContinuousMap.add_apply]
  exact (add_assoc _ _ _).symm

theorem intervalIntegrable_radialChord_log {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖))
    (hs : wienerNorm ρ 1 f ≤ 1 / 2) (hreal : ∀ m, f (-m) = star (f m)) (θ : ℝ) :
    IntervalIntegrable (fun β => (Real.log ‖radialChord f θ β‖ : ℂ)) volume 0 (2 * Real.pi) := by
  have hSum := summable_linear_remainder hρ hf hs
  have hl : Continuous (fun β : ℝ =>
      TwoAngleFourierReconstruction.reconstruct (RegularLogRemainderVelocity.linear f)
        ((θ : 𝕋), (β : 𝕋))) :=
    ((TwoAngleFourierReconstruction.reconstruct (RegularLogRemainderVelocity.linear f)).continuous.comp
      (continuous_const.prodMk continuous_id)).comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hr : Continuous (fun β : ℝ =>
      TwoAngleFourierReconstruction.reconstruct (RegularLogRemainderVelocity.remainder f)
        ((θ : 𝕋), (β : 𝕋))) :=
    ((TwoAngleFourierReconstruction.reconstruct (RegularLogRemainderVelocity.remainder f)).continuous.comp
      (continuous_const.prodMk continuous_id)).comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hi := ((CircularLogSeriesVelocity.intervalIntegrable_L0 θ).add
    (hl.intervalIntegrable 0 (2 * Real.pi))).add (hr.intervalIntegrable 0 (2 * Real.pi))
  apply hi.congr_ae
  apply ae_restrict_of_ae
  filter_upwards [ae_radialChord_log_split hρ hf hs hreal θ] with β hβ
  exact hβ.symm

theorem integral_radialChord_log_mul {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖))
    (hs : wienerNorm ρ 1 f ≤ 1 / 2) (hreal : ∀ m, f (-m) = star (f m))
    (θ : ℝ) (w : ℝ → ℂ) (hw : Continuous w) :
    IntervalIntegrable (fun β => (Real.log ‖radialChord f θ β‖ : ℂ) * w β)
      volume 0 (2 * Real.pi) ∧
      (∫ β in (0 : ℝ)..2 * Real.pi, (Real.log ‖radialChord f θ β‖ : ℂ) * w β) =
        (∫ β in (0 : ℝ)..2 * Real.pi, (CircularLogFourier.L0 (θ - β) : ℂ) * w β) +
          (∫ β in (0 : ℝ)..2 * Real.pi,
            TwoAngleFourierReconstruction.reconstruct (RegularLogRemainderVelocity.linear f)
              ((θ : 𝕋), (β : 𝕋)) * w β) +
          (∫ β in (0 : ℝ)..2 * Real.pi,
            TwoAngleFourierReconstruction.reconstruct (RegularLogRemainderVelocity.remainder f)
              ((θ : 𝕋), (β : 𝕋)) * w β) := by
  have hSum := summable_linear_remainder hρ hf hs
  have hlc : Continuous (fun β : ℝ =>
      TwoAngleFourierReconstruction.reconstruct (RegularLogRemainderVelocity.linear f)
        ((θ : 𝕋), (β : 𝕋))) :=
    ((TwoAngleFourierReconstruction.reconstruct (RegularLogRemainderVelocity.linear f)).continuous.comp
      (continuous_const.prodMk continuous_id)).comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hrc : Continuous (fun β : ℝ =>
      TwoAngleFourierReconstruction.reconstruct (RegularLogRemainderVelocity.remainder f)
        ((θ : 𝕋), (β : 𝕋))) :=
    ((TwoAngleFourierReconstruction.reconstruct (RegularLogRemainderVelocity.remainder f)).continuous.comp
      (continuous_const.prodMk continuous_id)).comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hbase := (CircularLogSeriesVelocity.intervalIntegrable_L0 θ).mul_continuousOn hw.continuousOn
  have hl : IntervalIntegrable (fun β : ℝ =>
      TwoAngleFourierReconstruction.reconstruct (RegularLogRemainderVelocity.linear f)
        ((θ : 𝕋), (β : 𝕋)) * w β) volume 0 (2 * Real.pi) :=
    (hlc.mul hw).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have hr : IntervalIntegrable (fun β : ℝ =>
      TwoAngleFourierReconstruction.reconstruct (RegularLogRemainderVelocity.remainder f)
        ((θ : 𝕋), (β : 𝕋)) * w β) volume 0 (2 * Real.pi) :=
    (hrc.mul hw).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  refine ⟨(intervalIntegrable_radialChord_log hρ hf hs hreal θ).mul_continuousOn hw.continuousOn, ?_⟩
  calc
    _ = ∫ β in (0 : ℝ)..2 * Real.pi,
        ((CircularLogFourier.L0 (θ - β) : ℂ) * w β +
          TwoAngleFourierReconstruction.reconstruct (RegularLogRemainderVelocity.linear f)
            ((θ : 𝕋), (β : 𝕋)) * w β) +
          TwoAngleFourierReconstruction.reconstruct (RegularLogRemainderVelocity.remainder f)
            ((θ : 𝕋), (β : 𝕋)) * w β := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae_radialChord_log_split hρ hf hs hreal θ] with β hβ
      intro _
      rw [hβ]
      ring
    _ = _ := by rw [intervalIntegral.integral_add (hbase.add hl) hr,
      intervalIntegral.integral_add hbase hl]

end EulerLean.Patch.RegularChordRemainder

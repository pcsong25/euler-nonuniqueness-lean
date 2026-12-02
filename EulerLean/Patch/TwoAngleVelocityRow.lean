import EulerLean.Patch.TwoAngleFourierReconstruction
import EulerLean.Patch.WienerDividedDifferenceFunctions
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Actual two-angle velocity-row integration

Source PDF pp.83--84. Integration in beta against exp(i beta) extracts
the literal coefficient row n=-1, with the factor 2*pi for the manuscript's
unnormalized angular integral. Actual beta-row integrability and a genuine
summable dominating series precede the sum/integral interchange.

The output coefficients are defined from the actual row. Their weighted
summability is proved before the Wiener norm estimate. No supplied row
extraction, contour velocity estimate or PDE identity is used.
-/

noncomputable section
namespace EulerLean.Patch.TwoAngleVelocityRow
open Set Filter MeasureTheory Complex WienerConvolution
open scoped Topology
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "Haar" => (AddCircle.haarAddCircle : Measure 𝕋)

def coefficients (F : ℤ × ℤ → ℂ) (m : ℤ) : ℂ := (2 * Real.pi : ℂ) * F (m, -1)

theorem integrable_row {F : ℤ × ℤ → ℂ} (hF : Summable (fun p => ‖F p‖)) (θ : 𝕋) :
    Integrable (fun β : 𝕋 => TwoAngleFourierReconstruction.reconstruct F (θ, β) * fourier 1 β) Haar := by
  apply (integrable_const (∑' p, ‖F p‖)).mono'
    ((((TwoAngleFourierReconstruction.reconstruct F).continuous.comp
      (continuous_const.prodMk continuous_id)).mul (fourier 1).continuous).aestronglyMeasurable)
  filter_upwards [] with β
  change ‖TwoAngleFourierReconstruction.reconstruct F (θ, β) * fourier 1 β‖ ≤ _
  simpa only [norm_mul, fourier_apply, Circle.norm_coe, mul_one] using
    TwoAngleFourierReconstruction.norm_apply_le hF (θ, β)

theorem intervalIntegrable_row (F : ℤ × ℤ → ℂ) (θ : 𝕋) :
    IntervalIntegrable (fun β : ℝ => TwoAngleFourierReconstruction.reconstruct F (θ, (β : 𝕋)) *
      fourier 1 (β : 𝕋)) volume 0 (2 * Real.pi) := by
  have hc : Continuous (fun β : 𝕋 => TwoAngleFourierReconstruction.reconstruct F (θ, β) *
      fourier 1 β) :=
    ((TwoAngleFourierReconstruction.reconstruct F).continuous.comp
      (continuous_const.prodMk continuous_id)).mul (fourier 1).continuous
  exact (hc.comp (AddCircle.continuous_mk' (2 * Real.pi))).intervalIntegrable _ _

theorem integral_character_product (n : ℤ) :
    (∫ β : 𝕋, fourier 1 β * fourier n β ∂Haar) = if n = -1 then 1 else 0 := by
  classical
  have h := congrFun (fourierCoeff_fourier (T := 2 * Real.pi) n) (-1)
  simpa only [fourierCoeff, neg_neg, smul_eq_mul, Pi.single_apply, eq_comm] using h

theorem integral_term (F : ℤ × ℤ → ℂ) (θ : 𝕋) (p : ℤ × ℤ) :
    (∫ β : 𝕋, fourier 1 β * (F p * (fourier p.1 θ * fourier p.2 β)) ∂Haar) =
      if p.2 = -1 then F p * fourier p.1 θ else 0 := by
  have he : (fun β : 𝕋 => fourier 1 β * (F p * (fourier p.1 θ * fourier p.2 β))) =
      fun β => (F p * fourier p.1 θ) * (fourier 1 β * fourier p.2 β) := by
    funext β
    ring
  rw [he, integral_const_mul, integral_character_product]
  split_ifs <;> simp only [mul_one, mul_zero]

theorem hasSum_row_integrals {F : ℤ × ℤ → ℂ} (hF : Summable (fun p => ‖F p‖)) (θ : 𝕋) :
    HasSum (fun p : ℤ × ℤ => ∫ β : 𝕋,
      fourier 1 β * (F p * (fourier p.1 θ * fourier p.2 β)) ∂Haar)
      (∫ β : 𝕋, fourier 1 β * TwoAngleFourierReconstruction.reconstruct F (θ, β) ∂Haar) := by
  have hm (p : ℤ × ℤ) : AEStronglyMeasurable
      (fun β : 𝕋 => fourier 1 β * (F p * (fourier p.1 θ * fourier p.2 β))) Haar := by
    exact ((fourier 1).continuous.mul
      ((continuous_const.mul (fourier p.2).continuous).const_mul (F p))).aestronglyMeasurable
  have hb (p : ℤ × ℤ) : ∀ᵐ β : 𝕋 ∂Haar,
      ‖fourier 1 β * (F p * (fourier p.1 θ * fourier p.2 β))‖ ≤ ‖F p‖ := by
    filter_upwards [] with β
    simp only [norm_mul, fourier_apply, Circle.norm_coe, one_mul, mul_one, le_refl]
  exact hasSum_integral_of_dominated_convergence (fun p (_ : 𝕋) => ‖F p‖) hm hb
    (Eventually.of_forall (fun _ => hF)) (integrable_const _)
    (Eventually.of_forall (fun β => by
      simpa only [smul_eq_mul] using
        (TwoAngleFourierReconstruction.hasSum_apply hF (θ, β)).const_smul (fourier 1 β)))

theorem haar_row_eq_reconstruct {F : ℤ × ℤ → ℂ} (hF : Summable (fun p => ‖F p‖)) (θ : 𝕋) :
    (∫ β : 𝕋, TwoAngleFourierReconstruction.reconstruct F (θ, β) * fourier 1 β ∂Haar) =
      FourierReconstruction.reconstruct (fun m => F (m, -1)) θ := by
  have hr : Summable (fun m : ℤ => ‖F (m, -1)‖) :=
    hF.comp_injective (fun _ _ h => congrArg Prod.fst h)
  have hs := hasSum_row_integrals hF θ
  simp_rw [integral_term] at hs
  rw [show (fun β : 𝕋 => TwoAngleFourierReconstruction.reconstruct F (θ, β) * fourier 1 β) =
      (fun β : 𝕋 => fourier 1 β * TwoAngleFourierReconstruction.reconstruct F (θ, β)) from
        funext (fun β => mul_comm _ _), ← hs.tsum_eq, hs.summable.tsum_prod,
    FourierReconstruction.apply_eq_tsum hr θ]
  apply tsum_congr
  intro m
  simp

theorem interval_row_eq_reconstruct {F : ℤ × ℤ → ℂ} (hF : Summable (fun p => ‖F p‖)) (θ : 𝕋) :
    (∫ β : ℝ in 0..2 * Real.pi, TwoAngleFourierReconstruction.reconstruct F (θ, (β : 𝕋)) *
      fourier 1 (β : 𝕋)) = FourierReconstruction.reconstruct (coefficients F) θ := by
  have hr : Summable (fun m : ℤ => ‖F (m, -1)‖) :=
    hF.comp_injective (fun _ _ h => congrArg Prod.fst h)
  have hp := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
    (fun β : 𝕋 => TwoAngleFourierReconstruction.reconstruct F (θ, β) * fourier 1 β)
  simp only [zero_add] at hp
  rw [hp, AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, haar_row_eq_reconstruct hF θ]
  have he := congrArg (fun G : C(𝕋, ℂ) => G θ)
    (FourierReconstruction.reconstruct_smul hr (2 * Real.pi : ℂ))
  convert! he.symm using 1
  simp only [ContinuousMap.smul_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
  push_cast
  rfl

theorem weight_row_le {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (m : ℤ) :
    CircularMultiplier.weight ρ k m ≤ pairWeight ρ k (m, -1) := by
  simp only [CircularMultiplier.weight, pairWeight, Int.cast_neg,
    Int.cast_one, abs_neg, abs_one]
  have hp : (1 + |(m : ℝ)|) ^ k ≤ (1 + |(m : ℝ)| + 1) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith) k
  have he : Real.exp (ρ * |(m : ℝ)|) ≤ Real.exp (ρ * (|(m : ℝ)| + 1)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul hp he (Real.exp_pos _).le (by positivity)

theorem coefficients_weighted_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) {F : ℤ × ℤ → ℂ}
    (hF : Summable (fun p => pairWeight ρ k p * ‖F p‖)) :
    Summable (fun m => CircularMultiplier.weight ρ k m * ‖coefficients F m‖) ∧
      CircularMultiplier.wienerNorm ρ k (coefficients F) ≤ 2 * Real.pi * pairWienerNorm ρ k F := by
  have hinj : Function.Injective (fun m : ℤ => (m, (-1 : ℤ))) :=
    fun _ _ h => congrArg Prod.fst h
  have hr : Summable (fun m : ℤ => pairWeight ρ k (m, -1) * ‖F (m, -1)‖) := by
    simpa only [Function.comp_def] using hF.comp_injective hinj
  have hpoint (m : ℤ) : CircularMultiplier.weight ρ k m * ‖coefficients F m‖ ≤
      (2 * Real.pi) * (pairWeight ρ k (m, -1) * ‖F (m, -1)‖) := by
    simp only [coefficients, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hb := mul_le_mul_of_nonneg_right (weight_row_le hρ k m) (norm_nonneg (F (m, -1)))
    nlinarith only [mul_le_mul_of_nonneg_left hb Real.two_pi_pos.le]
  have hs := (hr.mul_left (2 * Real.pi)).of_nonneg_of_le
    (fun m => mul_nonneg (CircularMultiplier.weight_pos ρ k m).le (norm_nonneg _)) hpoint
  have hrow : (∑' m : ℤ, pairWeight ρ k (m, -1) * ‖F (m, -1)‖) ≤ pairWienerNorm ρ k F := by
    exact Summable.tsum_le_tsum_of_inj (fun m : ℤ => (m, (-1 : ℤ))) hinj
      (fun p _ => mul_nonneg (pairWeight_pos ρ k p).le (norm_nonneg _)) (fun _ => le_rfl) hr hF
  refine ⟨hs, ?_⟩
  have hb := Summable.tsum_le_tsum hpoint hs (hr.mul_left (2 * Real.pi))
  rw [hr.tsum_mul_left] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hrow Real.two_pi_pos.le)

theorem fourierCoeff_interval_row {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℤ × ℤ → ℂ}
    (hF : Summable (fun p => pairWeight ρ 0 p * ‖F p‖)) (m : ℤ) :
    fourierCoeff (fun θ : 𝕋 => ∫ β : ℝ in 0..2 * Real.pi,
      TwoAngleFourierReconstruction.reconstruct F (θ, (β : 𝕋)) * fourier 1 (β : 𝕋)) m =
      (2 * Real.pi : ℂ) * F (m, -1) := by
  have h0 := TwoAngleFourierReconstruction.summable_of_weighted hρ 0 hF
  have hc := (coefficients_weighted_bound hρ 0 hF).1
  have hw (n : ℤ) : 1 ≤ CircularMultiplier.weight ρ 0 n := by
    simpa only [CircularMultiplier.weight, pow_zero, one_mul] using
      Real.one_le_exp_iff.mpr (mul_nonneg hρ (abs_nonneg (n : ℝ)))
  have hs : Summable (fun m => ‖coefficients F m‖) := hc.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => le_mul_of_one_le_left (norm_nonneg _) (hw m))
  simp_rw [interval_row_eq_reconstruct h0]
  exact FourierReconstruction.fourierCoeff_reconstruct hs m

theorem row_weighted_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℤ × ℤ → ℂ}
    (hF : Summable (fun p => pairWeight ρ 0 p * ‖F p‖)) :
    let g := fun θ : 𝕋 => ∫ β : ℝ in 0..2 * Real.pi,
      TwoAngleFourierReconstruction.reconstruct F (θ, (β : 𝕋)) * fourier 1 (β : 𝕋)
    Summable (fun m => CircularMultiplier.weight ρ 0 m * ‖fourierCoeff g m‖) ∧
      CircularMultiplier.wienerNorm ρ 0 (fourierCoeff g) ≤ 2 * Real.pi * pairWienerNorm ρ 0 F := by
  dsimp only
  have heq : fourierCoeff (fun θ : 𝕋 => ∫ β : ℝ in 0..2 * Real.pi,
      TwoAngleFourierReconstruction.reconstruct F (θ, (β : 𝕋)) * fourier 1 (β : 𝕋)) =
      coefficients F := funext (fourierCoeff_interval_row hρ hF)
  rw [heq]
  exact coefficients_weighted_bound hρ 0 hF

theorem continuous_interval_row {F : ℤ × ℤ → ℂ} (hF : Summable (fun p => ‖F p‖)) :
    Continuous (fun θ : 𝕋 => ∫ β : ℝ in 0..2 * Real.pi,
      TwoAngleFourierReconstruction.reconstruct F (θ, (β : 𝕋)) * fourier 1 (β : 𝕋)) := by
  have heq : (fun θ : 𝕋 => ∫ β : ℝ in 0..2 * Real.pi,
      TwoAngleFourierReconstruction.reconstruct F (θ, (β : 𝕋)) * fourier 1 (β : 𝕋)) =
      FourierReconstruction.reconstruct (coefficients F) := funext (interval_row_eq_reconstruct hF)
  rw [heq]
  exact (FourierReconstruction.reconstruct (coefficients F)).continuous

/-- A theta-only source factor has exactly the same weighted norm when
embedded into the two-angle coefficient space. -/
theorem firstAxis_weighted (ρ : ℝ) (k : ℕ) {f : ℤ → ℂ}
    (hf : Summable (fun m => CircularMultiplier.weight ρ k m * ‖f m‖)) :
    Summable (fun p => pairWeight ρ k p * ‖WienerDividedDifferenceFunctions.firstAxis f p‖) ∧
      pairWienerNorm ρ k (WienerDividedDifferenceFunctions.firstAxis f) =
        CircularMultiplier.wienerNorm ρ k f := by
  classical
  let δ : ℤ → ℝ := fun m => if m = 0 then 1 else 0
  have hδ : HasSum δ 1 := hasSum_ite_eq (0 : ℤ) (1 : ℝ)
  have heq (p : ℤ × ℤ) : pairWeight ρ k p * ‖WienerDividedDifferenceFunctions.firstAxis f p‖ =
      (CircularMultiplier.weight ρ k p.1 * ‖f p.1‖) * δ p.2 := by
    by_cases hp : p.2 = 0
    · simp [WienerDividedDifferenceFunctions.firstAxis, hp, δ,
        pairWeight, CircularMultiplier.weight]
    · simp [WienerDividedDifferenceFunctions.firstAxis, hp, δ]
  have hpair := hf.mul_of_nonneg hδ.summable
    (fun m => mul_nonneg (CircularMultiplier.weight_pos ρ k m).le (norm_nonneg _))
    (fun m => by simp only [δ]; split_ifs <;> norm_num)
  refine ⟨hpair.congr (fun p => (heq p).symm), ?_⟩
  change (∑' p : ℤ × ℤ, pairWeight ρ k p * ‖WienerDividedDifferenceFunctions.firstAxis f p‖) = _
  simp_rw [heq]
  rw [← hf.tsum_mul_tsum hδ.summable hpair, hδ.tsum_eq, mul_one]
  rfl

end EulerLean.Patch.TwoAngleVelocityRow

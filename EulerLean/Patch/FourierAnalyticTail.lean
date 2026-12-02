import EulerLean.Patch.WienerRadiusRestriction
import EulerLean.Patch.FourierAngularDerivative
import EulerLean.Patch.WeightedWienerLaws
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Actual finite Fourier truncations and analytic-radius tail gain

Source PDF p.86: a larger analytic radius controls uniformly summable
Fourier tails on a smaller radius. The complete coefficient coordinates
are weighted, so the proof first uses the genuine radius restriction map,
which preserves the physical coefficients. Its actual high-frequency
lp1 norm is at most `exp ((rho - sigma) * N) * norm(g)` at every order.

The low-frequency reconstruction is the ACTUAL finite character sum over
`-N,...,N`. Genuine coefficient and frequency-weighted summability give
C1 angular reconstruction before differentiating. The function and its
actual angular derivative have uniform truncation errors with that same
exponential bound. A common cutoff is then chosen before all elements of
a bounded family and before every angular point.

Finally, the exact weight ratio for gaining one derivative is
`(1 + abs(m)) * exp ((rho - sigma) * abs(m))`. Its genuine limit at infinity
is zero. This proves output summability BEFORE its bound, with one cutoff
before ALL input sequences: an order-k bound at radius sigma controls
order-(k+1) tails at every rho<sigma. In particular k=1 is exactly the
weighted tail mechanism stated on p.86. No time equicontinuity, Galerkin
trajectory, contour equation or existence of an analytic patch is assumed
or asserted here.
-/

noncomputable section
namespace EulerLean.Patch.FourierAnalyticTail
open Set Filter Metric CircularMultiplier WeightedWienerSpace WienerRadiusRestriction WienerProjections
open FourierReconstruction FourierAngularDerivative
open scoped Topology

private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "E" => Space ℤ

def frequencySet (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N

def lowCoefficients (N : ℕ) (f : ℤ → ℂ) : ℤ → ℂ :=
  (frequencySet N : Set ℤ).indicator f

def tailCoefficients (N : ℕ) (f : ℤ → ℂ) : ℤ → ℂ :=
  (frequencySet N : Set ℤ)ᶜ.indicator f

theorem abs_le_of_mem_frequencySet {N : ℕ} {m : ℤ} (hm : m ∈ frequencySet N) :
    |(m : ℝ)| ≤ N := by
  have hm' : -(N : ℤ) ≤ m ∧ m ≤ N := Finset.mem_Icc.mp hm
  rw [abs_le]
  constructor <;> exact_mod_cast (by first | exact hm'.1 | exact hm'.2)

theorem abs_lt_of_not_mem_frequencySet {N : ℕ} {m : ℤ} (hm : m ∉ frequencySet N) :
    (N : ℝ) < |(m : ℝ)| := by
  by_contra hn
  have hh := abs_le.mp (le_of_not_gt hn)
  apply hm
  apply Finset.mem_Icc.mpr
  constructor
  · exact_mod_cast hh.1
  · exact_mod_cast hh.2

theorem weight_ratio (ρ σ : ℝ) (k : ℕ) (m : ℤ) :
    weight ρ k m / weight σ k m = Real.exp ((ρ - σ) * |(m : ℝ)|) := by
  unfold weight
  rw [mul_div_mul_left _ _ (by positivity : (1 + |(m : ℝ)|) ^ k ≠ 0)]
  rw [← Real.exp_sub]
  congr 1
  ring

theorem norm_tail_radiusOperator_le {ρ σ : ℝ} (h : ρ ≤ σ) (k N : ℕ) (g : E) :
    ‖mask (frequencySet N : Set ℤ)ᶜ (radiusOperator h k g)‖ ≤
      Real.exp ((ρ - σ) * N) * ‖g‖ := by
  have hp : 0 ≤ Real.exp ((ρ - σ) * N) := (Real.exp_pos _).le
  have hh : ‖mask (frequencySet N : Set ℤ)ᶜ (radiusOperator h k g)‖ ≤
      ‖(Real.exp ((ρ - σ) * N) : ℂ) • g‖ := by
    apply lp.norm_mono (by norm_num)
    intro m
    by_cases hm : m ∈ frequencySet N
    · simp [mask_apply, hm]
    · have habs := abs_lt_of_not_mem_frequencySet hm
      have hratio : weight ρ k m / weight σ k m ≤ Real.exp ((ρ - σ) * N) := by
        rw [weight_ratio]
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left habs.le (sub_nonpos.mpr h)
      change ‖((frequencySet N : Set ℤ)ᶜ.indicator (fun m =>
        ((weight ρ k m / weight σ k m : ℝ) : ℂ) * g m)) m‖ ≤
          ‖(Real.exp ((ρ - σ) * N) : ℂ) * g m‖
      simp only [mem_compl_iff, Finset.mem_coe, hm, not_false_eq_true, indicator_of_mem,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hp]
      rw [Real.norm_of_nonneg (ratio_nonneg (weight_pos ρ k) (weight_pos σ k) m)]
      exact mul_le_mul_of_nonneg_right hratio (norm_nonneg (g m))
  simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hp] using hh

theorem physical_tail_radiusOperator {ρ σ : ℝ} (h : ρ ≤ σ) (k N : ℕ) (g : E) :
    coefficients (weight ρ k) (mask (frequencySet N : Set ℤ)ᶜ (radiusOperator h k g)) =
      tailCoefficients N (coefficients (weight σ k) g) := by
  rw [coefficients_mask, physical_coefficients_radiusOperator]
  rfl

theorem tendsto_tail_factor {ρ σ : ℝ} (h : ρ < σ) :
    Tendsto (fun N : ℕ => Real.exp ((ρ - σ) * N)) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  exact (tendsto_const_mul_atBot_of_neg (sub_neg.mpr h)).mpr tendsto_natCast_atTop_atTop

theorem tendsto_linear_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ => (1 + x) * Real.exp (-δ * x)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => Real.exp (-δ * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hδ)).mpr tendsto_id)
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 δ hδ
  simpa only [Real.rpow_one, zero_add, one_mul, add_mul] using h0.add h1

theorem lowCoefficients_hasFiniteSupport (N : ℕ) (f : ℤ → ℂ) :
    (Function.support (lowCoefficients N f)).Finite := by
  apply (frequencySet N).finite_toSet.subset
  intro m hm
  by_contra hn
  exact hm (by simp [lowCoefficients, hn])

theorem low_add_tail (N : ℕ) (f : ℤ → ℂ) :
    lowCoefficients N f + tailCoefficients N f = f := by
  funext m
  by_cases hm : m ∈ frequencySet N <;> simp [lowCoefficients, tailCoefficients, hm]

theorem reconstruct_lowCoefficients (N : ℕ) (f : ℤ → ℂ) :
    reconstruct (lowCoefficients N f) =
      ∑ m ∈ frequencySet N, f m • (fourier m : C(AddCircle (2 * Real.pi), ℂ)) := by
  classical
  rw [reconstruct]
  rw [tsum_eq_sum (s := frequencySet N) (fun m hm => by simp [lowCoefficients, hm])]
  apply Finset.sum_congr rfl
  intro m hm
  simp [lowCoefficients, hm]

theorem one_add_abs_le_weight_one {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℤ) :
    1 + |(m : ℝ)| ≤ weight ρ 1 m := by
  have he : 1 ≤ Real.exp (ρ * |(m : ℝ)|) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hρ (abs_nonneg _))
  change 1 + |(m : ℝ)| ≤ (1 + |(m : ℝ)|) ^ 1 * Real.exp (ρ * |(m : ℝ)|)
  rw [pow_one]
  exact le_mul_of_one_le_right (by positivity) he

theorem coefficient_C1_summability {ρ : ℝ} (hρ : 0 ≤ ρ) (g : E) :
    Summable (fun m => ‖coefficients (weight ρ 1) g m‖) ∧
      Summable (fun m : ℤ => |(m : ℝ)| * ‖coefficients (weight ρ 1) g m‖) := by
  refine ⟨WeightedWienerLaws.summable_norm_coefficients (weight ρ 1) (one_le_weight hρ 1) g, ?_⟩
  apply (summable_coefficients (weight_pos ρ 1) g).of_nonneg_of_le (fun m => by positivity)
  intro m
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (by linarith only : |(m : ℝ)| ≤ 1 + |(m : ℝ)|).trans (one_add_abs_le_weight_one hρ m)

theorem coefficient_C1_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) (g : E) (θ : ℝ) :
    ContDiff ℝ 1 (angular (coefficients (weight ρ 1) g)) ∧
      ‖angular (coefficients (weight ρ 1) g) θ‖ ≤ ‖g‖ ∧
      ‖deriv (angular (coefficients (weight ρ 1) g)) θ‖ ≤ ‖g‖ := by
  obtain ⟨hf, hdf⟩ := coefficient_C1_summability hρ g
  have hsum := summable_coefficients (weight_pos ρ 1) g
  have hnorm : (∑' m, ‖coefficients (weight ρ 1) g m‖) ≤ ‖g‖ := by
    rw [norm_eq_weighted_sum (weight_pos ρ 1)]
    exact Summable.tsum_le_tsum
      (fun m => le_mul_of_one_le_left (norm_nonneg _) (one_le_weight hρ 1 m)) hf hsum
  have hdnorm : (∑' m : ℤ, |(m : ℝ)| * ‖coefficients (weight ρ 1) g m‖) ≤ ‖g‖ := by
    rw [norm_eq_weighted_sum (weight_pos ρ 1)]
    apply Summable.tsum_le_tsum _ hdf hsum
    intro m
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (by linarith only : |(m : ℝ)| ≤ 1 + |(m : ℝ)|).trans (one_add_abs_le_weight_one hρ m)
  refine ⟨contDiff_one_angular hf hdf, (norm_apply_le hf _).trans hnorm, ?_⟩
  rw [(hasDerivAt_angular hf hdf θ).deriv]
  exact (norm_apply_le (summable_derivativeCoefficients hdf) _).trans
    (by simpa only [norm_derivativeCoefficients] using hdnorm)

theorem uniform_C1_tail {ρ σ : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ σ) (N : ℕ) (g : E) (θ : ℝ) :
    ‖angular (tailCoefficients N (coefficients (weight σ 1) g)) θ‖ ≤
        Real.exp ((ρ - σ) * N) * ‖g‖ ∧
      ‖deriv (angular (tailCoefficients N (coefficients (weight σ 1) g))) θ‖ ≤
        Real.exp ((ρ - σ) * N) * ‖g‖ := by
  let z : E := mask (frequencySet N : Set ℤ)ᶜ (radiusOperator h 1 g)
  have hc : coefficients (weight ρ 1) z =
      tailCoefficients N (coefficients (weight σ 1) g) := physical_tail_radiusOperator h 1 N g
  have hb := coefficient_C1_bounds hρ z θ
  have hn := norm_tail_radiusOperator_le h 1 N g
  rw [hc] at hb
  exact ⟨hb.2.1.trans hn, hb.2.2.trans hn⟩

theorem uniform_C1_truncation {ρ σ : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ σ)
    (N : ℕ) (g : E) (θ : ℝ) :
    ‖angular (coefficients (weight σ 1) g) θ -
        angular (lowCoefficients N (coefficients (weight σ 1) g)) θ‖ ≤
        Real.exp ((ρ - σ) * N) * ‖g‖ ∧
      ‖deriv (angular (coefficients (weight σ 1) g)) θ -
        deriv (angular (lowCoefficients N (coefficients (weight σ 1) g))) θ‖ ≤
        Real.exp ((ρ - σ) * N) * ‖g‖ := by
  let f := coefficients (weight σ 1) g
  let z : E := radiusOperator h 1 g
  have hc : coefficients (weight ρ 1) z = f := physical_coefficients_radiusOperator h 1 g
  have hl : coefficients (weight ρ 1) (mask (frequencySet N : Set ℤ) z) =
      lowCoefficients N f := by rw [coefficients_mask, hc]; rfl
  have ht : coefficients (weight ρ 1) (mask (frequencySet N : Set ℤ)ᶜ z) =
      tailCoefficients N f := physical_tail_radiusOperator h 1 N g
  have hLow := coefficient_C1_summability hρ (mask (frequencySet N : Set ℤ) z)
  have hTail := coefficient_C1_summability hρ (mask (frequencySet N : Set ℤ)ᶜ z)
  rw [hl] at hLow
  rw [ht] at hTail
  have hFun : angular f = fun θ => angular (lowCoefficients N f) θ +
      angular (tailCoefficients N f) θ := by
    funext t
    have heq := reconstruct_add hLow.1 hTail.1
    rw [low_add_tail] at heq
    exact congrArg (fun F : C(AddCircle (2 * Real.pi), ℂ) => F (t : AddCircle (2 * Real.pi))) heq
  have hDer : deriv (angular f) θ = deriv (angular (lowCoefficients N f)) θ +
      deriv (angular (tailCoefficients N f)) θ := by
    rw [hFun]
    exact deriv_add (hasDerivAt_angular hLow.1 hLow.2 θ).differentiableAt
      (hasDerivAt_angular hTail.1 hTail.2 θ).differentiableAt
  have hb := uniform_C1_tail hρ h N g θ
  change ‖angular f θ - angular (lowCoefficients N f) θ‖ ≤ _ ∧
    ‖deriv (angular f) θ - deriv (angular (lowCoefficients N f)) θ‖ ≤ _
  constructor
  · simpa only [hFun, add_sub_cancel_left] using hb.1
  · simpa only [hDer, add_sub_cancel_left] using hb.2

theorem bounded_family_uniform_C1_truncation {ρ σ : ℝ} (hρ : 0 ≤ ρ) (h : ρ < σ)
    {M : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ g : E, ‖g‖ ≤ M → ∀ θ : ℝ,
      ‖angular (coefficients (weight σ 1) g) θ -
          angular (lowCoefficients N (coefficients (weight σ 1) g)) θ‖ < ε ∧
        ‖deriv (angular (coefficients (weight σ 1) g)) θ -
          deriv (angular (lowCoefficients N (coefficients (weight σ 1) g))) θ‖ < ε := by
  have hlim : Tendsto (fun N : ℕ => Real.exp ((ρ - σ) * N) * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_tail_factor h).mul_const M
  have hNear : ∀ᶠ N : ℕ in atTop, Real.exp ((ρ - σ) * N) * M < ε :=
    (tendsto_order.mp hlim).2 ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hNear
  refine ⟨N₀, fun N hN g hg θ => ?_⟩
  have hb := uniform_C1_truncation hρ h.le N g θ
  have hmul := mul_le_mul_of_nonneg_left hg (Real.exp_pos ((ρ - σ) * N)).le
  exact ⟨lt_of_le_of_lt (hb.1.trans hmul) (hN₀ N hN),
    lt_of_le_of_lt (hb.2.trans hmul) (hN₀ N hN)⟩

theorem weight_gain_ratio (ρ σ : ℝ) (k : ℕ) (m : ℤ) :
    weight ρ (k + 1) m / weight σ k m =
      (1 + |(m : ℝ)|) * Real.exp ((ρ - σ) * |(m : ℝ)|) := by
  have heq : weight ρ (k + 1) m = (1 + |(m : ℝ)|) * weight ρ k m := by
    simp only [weight, pow_succ]
    ring
  rw [heq, mul_div_assoc, weight_ratio]

theorem weighted_order_gain_tail {ρ σ ε : ℝ} (h : ρ < σ) (hε : 0 < ε) (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℤ → ℂ,
      Summable (fun m => weight σ k m * ‖f m‖) →
      Summable (fun m => weight ρ (k + 1) m * ‖tailCoefficients N f m‖) ∧
        wienerNorm ρ (k + 1) (tailCoefficients N f) ≤ ε * wienerNorm σ k f := by
  have hlim : Tendsto (fun x : ℝ => (1 + x) * Real.exp ((ρ - σ) * x)) atTop (𝓝 0) := by
    convert tendsto_linear_exp_neg (sub_pos.mpr h) using 1
    funext x
    congr 2
    ring
  obtain ⟨A, hA⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt A
  refine ⟨N₀, fun N hN f hf => ?_⟩
  have hpoint (m : ℤ) : weight ρ (k + 1) m * ‖tailCoefficients N f m‖ ≤
      ε * (weight σ k m * ‖f m‖) := by
    by_cases hm : m ∈ frequencySet N
    · simp [tailCoefficients, hm, mul_nonneg hε.le (mul_nonneg (weight_pos σ k m).le (norm_nonneg _))]
    · have hAbs := abs_lt_of_not_mem_frequencySet hm
      have hAN : A ≤ |(m : ℝ)| := by
        have hcast : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
        exact hN₀.le.trans (hcast.trans hAbs.le)
      have hratio : weight ρ (k + 1) m ≤ ε * weight σ k m := by
        apply (div_le_iff₀ (weight_pos σ k m)).mp
        rw [weight_gain_ratio]
        exact (hA |(m : ℝ)| hAN).le
      simp only [tailCoefficients, mem_compl_iff, Finset.mem_coe, hm, not_false_eq_true, indicator_of_mem]
      exact (mul_le_mul_of_nonneg_right hratio (norm_nonneg (f m))).trans_eq (by ring)
  have hs := (hf.mul_left ε).of_nonneg_of_le
    (fun m => mul_nonneg (weight_pos ρ (k + 1) m).le (norm_nonneg _)) hpoint
  refine ⟨hs, ?_⟩
  have hb := Summable.tsum_le_tsum hpoint hs (hf.mul_left ε)
  simpa only [wienerNorm, hf.tsum_mul_left] using hb

end EulerLean.Patch.FourierAnalyticTail

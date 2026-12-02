import EulerLean.Patch.UpperGradientMaterialMeans
import EulerLean.Patch.WeightedPhysicalGradientTails
import EulerLean.Foundation.FullAgeQuadraticWeightedCost

/-! Integrate the polynomial in the signed material-gradient estimate
(5.4) on the actual effective receiver weight, as on printed page 58. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WeightedUpperGradientEnvelope
open Set Filter MeasureTheory Scales CurrentWeightedDifferenceIntegral
open scoped Topology

/-- Uniform moment of the actual effective weight at any fixed degree.
The constant precedes the rate history and the stopped endpoint. -/
theorem moment {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ∃ W > 0, ∀ {S : ℝ}, 0 ≤ S → ∀ b : ℝ → ℝ, IntegrableOn b (Icc 0 S) →
    (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ b s) →
    ContinuousOn (weight b) (Icc (0:ℝ) S) ∧ IntegrableOn (fun s => weight b s*(1+s)^n) (Icc 0 S) ∧
    (∫ s in 0..S, weight b s*(1+s)^n) ≤ W := by
  let l := lam/2
  let kernel := fun s : ℝ => Real.exp (-l*s)*(1+s^n)
  let J := ∫ s in Ioi (0:ℝ), kernel s
  have hl : 0 < l := half_pos hlam
  have h0 : IntegrableOn (fun s : ℝ => Real.exp (-l*s)) (Ioi 0) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl) 0
  have hn : IntegrableOn (fun s : ℝ => s^n*Real.exp (-l*s)) (Ioi 0) := by
    simpa only [Real.rpow_one,Real.rpow_natCast] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s:=(n:ℝ)) (p:=1) (b:=l) (by linarith only [Nat.cast_nonneg (α:=ℝ) n]) (by norm_num) hl
  have hKernel : IntegrableOn kernel (Ioi 0) := (h0.add hn).congr (Eventually.of_forall (fun s => by
    dsimp only [kernel,Pi.add_apply]; ring))
  refine ⟨(2:ℝ)^n*(|J| + 1),by positivity,?_⟩
  intro S hS b hb hRate
  obtain ⟨_,_,hWeight⟩ := FullAgeQuadraticWeightedCostHelper.bounds hlam
  have hw := hWeight (s0:=0) (r:=0) hS le_rfl le_rfl zero_le_one b hb hRate
  have hI : IntegrableOn (fun s => weight b s*(1+s)^n) (Icc 0 S) :=
    (hw.1.mul ((continuous_const.add continuous_id).pow n).continuousOn).integrableOn_compact isCompact_Icc
  have hMaj (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : weight b s*(1+s)^n ≤ (2:ℝ)^n*kernel s := by
    have hp : (1+s)^n ≤ (2:ℝ)^n*(1+s^n) := by
      rcases le_total s 1 with h | h
      · apply (pow_le_pow_left₀ (by linarith only [hs.1]) (by linarith only [h] : 1+s ≤ 2) n).trans
        exact le_mul_of_one_le_right (by positivity) (by linarith only [pow_nonneg hs.1 n])
      · have hPow := pow_le_pow_left₀ (by linarith only [hs.1]) (by linarith only [h] : 1+s ≤ 2*s) n
        rw [mul_pow] at hPow
        exact hPow.trans (mul_le_mul_of_nonneg_left (by linarith : s^n ≤ 1+s^n) (by positivity))
    calc
      _ ≤ Real.exp (-l*s)*(1+s)^n := mul_le_mul_of_nonneg_right (hw.2.1 s hs) (pow_nonneg (by linarith only [hs.1]) _)
      _ ≤ Real.exp (-l*s)*((2:ℝ)^n*(1+s^n)) := mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
      _ = _ := by dsimp only [kernel]; ring
  have hk : Continuous kernel := by dsimp only [kernel]; fun_prop
  have hInt := intervalIntegral.integral_mono_on hS ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hI)
    ((hk.intervalIntegrable _ _).const_mul ((2:ℝ)^n)) hMaj
  have hJ : (∫ s in 0..S, kernel s) ≤ J := by
    rw [intervalIntegral.integral_of_le hS]
    apply setIntegral_mono_set hKernel _ (Eventually.of_forall (fun _ hs => hs.1))
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (pow_nonneg (le_of_lt hs) n))
  rw [intervalIntegral.integral_const_mul] at hInt
  exact ⟨hw.1,hI,hInt.trans (mul_le_mul_of_nonneg_left (hJ.trans ((le_abs_self J).trans (by linarith))) (by positivity))⟩

/-- The time-independent scale factors paid by the upper field. -/
def cost (q L E : ℝ) (k : ℕ) : ℝ :=
  let G := radialRatio L (k+1)^(2*nu q)
  let H := radialRatio L k^(nu q-3)*G
  E+timeRatio q L k+tau q L k*h L^beta q+(positionRatio q L k)^2+G+(positionRatio q L k)^2*H+3/D q L k

private theorem size_bound {q L E s : ℝ} (k : ℕ) (hq : 3 ≤ q) (hL : 0 < L) (hE : 0 ≤ E) (hs : 0 ≤ s) :
    0 ≤ cost q L E k ∧ UpperGradientMaterialMeans.errorSize q L E s k ≤ cost q L E k*(1+s) := by
  let σ := sigma q L k
  let γ := Gamma q L (k+1)/Gamma q L k
  let G := radialRatio L (k+1)^(2*nu q)
  let H := radialRatio L k^(nu q-3)*G
  let base := E+timeRatio q L k+tau q L k*h L^beta q+(positionRatio q L k)^2+G+(positionRatio q L k)^2*H
  have hσ : 0 < σ := sigma_pos q L k
  have hσ1 : σ ≤ 1 := by
    rw [show σ = radialRatio L k^rho q from sigma_eq_radialRatio_rpow q L k]
    exact Real.rpow_le_one (radialRatio_pos L k).le (radialRatio_lt_one hL k).le (rho_pos hq).le
  have hv : γ/σ ≤ 1 := (div_le_one hσ).mpr (by
    rw [show γ=σ^beta q from Gamma_succ_div_Gamma q L k]
    exact Real.rpow_le_self_of_le_one hσ.le hσ1 (one_lt_beta hq).le)
  have hD := D_pos hL q k
  have hG : 0 ≤ G := Real.rpow_nonneg (radialRatio_pos L _).le _
  have hH : 0 ≤ H := mul_nonneg (Real.rpow_nonneg (radialRatio_pos L _).le _) hG
  have hBase : 0 ≤ base := by
    dsimp only [base]
    have hr := timeRatio_pos q L k
    have hτ := tau_pos q L k
    have hh := Real.rpow_nonneg (h_pos L).le (beta q)
    positivity
  change 0 ≤ base+3/D q L k ∧ base+(1+(σ+γ/σ*s))/D q L k ≤ (base+3/D q L k)*(1+s)
  refine ⟨by positivity,?_⟩
  have hFrac : (1+(σ+γ/σ*s))/D q L k ≤ (3/D q L k)*(1+s) := by
    calc
      _ ≤ (3*(1+s))/D q L k := div_le_div_of_nonneg_right (by
        nlinarith only [mul_le_mul_of_nonneg_right hv hs,hσ1,hs]) hD.le
      _ = _ := by ring
  calc
    _ ≤ base*(1+s)+(3/D q L k)*(1+s) := add_le_add (le_mul_of_one_le_right hBase (by linarith only [hs])) hFrac
    _ = _ := by ring

/-- Every stopped endpoint has the same coefficient for the source
gradient error, including the four-way section discrepancy inside E. -/
theorem bound {lam : ℝ} (hlam : 0 < lam) :
    ∃ W > 0, ∀ {q L E s₀ S C : ℝ} (k : ℕ), 3 ≤ q → 0 < L → 0 ≤ E → 0 ≤ s₀ → 0 ≤ S →
    ∀ b : ℝ → ℝ, IntegrableOn b (Icc 0 S) → (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ b s) →
    let g := fun s => |C| *(1+s₀+s)^6*UpperGradientMaterialMeans.errorSize q L E s k
    WeightedPhysicalGradientTails.Weighted b g S (W* |C| *(1+s₀)^6*cost q L E k) := by
  obtain ⟨W,hW,hMoment⟩ := moment hlam 7
  refine ⟨W,hW,?_⟩
  intro q L E s₀ S C k hq hL hE hs₀ hS b hb hRate
  dsimp only
  let g := fun s => |C| *(1+s₀+s)^6*UpperGradientMaterialMeans.errorSize q L E s k
  have hC : Continuous g := by dsimp only [g,UpperGradientMaterialMeans.errorSize]; fun_prop
  obtain ⟨hw,hI,hB⟩ := hMoment hS b hb hRate
  have hgI := hC.continuousOn.integrableOn_compact (μ:=(volume : Measure ℝ)) (isCompact_Icc (a:=(0:ℝ)) (b:=S))
  have hwgI : IntegrableOn (fun s => weight b s*g s) (Icc 0 S) := (hw.mul hC.continuousOn).integrableOn_compact isCompact_Icc
  let c := |C| *(1+s₀)^6*cost q L E k
  have hCost := (size_bound k hq hL hE (s:=0) le_rfl).1
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hMaj (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : weight b s*g s ≤ c*(weight b s*(1+s)^7) := by
    have h1 : 1+s₀+s ≤ (1+s₀)*(1+s) := by nlinarith only [mul_nonneg hs₀ hs.1]
    have h2 := pow_le_pow_left₀ (by linarith only [hs₀,hs.1]) h1 6
    have hPol := (size_bound k hq hL hE hs.1).2
    have hPos : 0 ≤ weight b s := (Real.exp_pos _).le
    have he : g s ≤ c*(1+s)^7 := by
      apply (mul_le_mul_of_nonneg_left hPol (mul_nonneg (abs_nonneg C) (by positivity))).trans
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))
        (mul_nonneg hCost (by linarith only [hs.1]))).trans_eq
      dsimp only [c]; ring
    exact (mul_le_mul_of_nonneg_left he hPos).trans_eq (by ring)
  have hInt := intervalIntegral.integral_mono_on hS ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hwgI)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hI).const_mul c) hMaj
  rw [intervalIntegral.integral_const_mul] at hInt
  refine ⟨hC.continuousOn,hgI,hwgI,(hInt.trans (mul_le_mul_of_nonneg_left hB hc)).trans_eq ?_⟩
  dsimp only [c]; ring

end EulerLean.Patch.WeightedUpperGradientEnvelope

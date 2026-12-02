import EulerLean.Scales.ExteriorClockCosts
import EulerLean.Scales.OutgoingPairMacroMarginSmall

/-! The two spatial powers in the separated-pair impulse inequality on
page 37. All constants are chosen before the hierarchy cutoff, including
at index zero where the coarse exterior Hessian uses its own radius. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.BootstrapPairImpulse
open Filter
open scoped Topology

def compactSize (q L : ℝ) (n : ℕ) : ℝ := h L^(beta q+1)*R L n^(5*alpha q)
def pairSize (q L : ℝ) (n : ℕ) : ℝ := h L^(2*beta q-1)*R L n^(4*alpha q)
def forcing (q L K C : ℝ) (n : ℕ) : ℝ :=
  256*(h L^beta q*R L n^(nu q-3))*Gamma q L n*
    (2*C*d q L n*(K*d q L n+Gamma q L n/d q L n)+12*(d q L n)^2)

theorem speeds {q : ℝ} (hq : 3 ≤ q) (L : ℝ) (n : ℕ) :
    (h L^beta q*R L n^(nu q-3))*d q L n = compactSize q L n ∧
    (h L^beta q*R L n^(nu q-3))*(Gamma q L n/d q L n) = pairSize q L n := by
  refine ⟨(mul_comm _ _).trans (ExteriorClockCosts.hessian_clock_eq hq L n),?_⟩
  rw [Gamma_eq_exp,d_eq_exp]
  simp only [pairSize,h,R,div_eq_mul_inv,←Real.exp_neg]
  simp_rw [←Real.exp_mul,←Real.exp_add]
  congr 1
  rw [nu_eq_two_add_three_alpha hq,rho_eq_one_add_two_alpha hq]
  ring

theorem compact_le {q L : ℝ} (hq : 3 ≤ q) (hL : 0 ≤ L) (n : ℕ) :
    compactSize q L n ≤ h L^(delta q)*pairSize q L n := by
  have he : compactSize q L n = R L n^alpha q*(h L^(delta q)*pairSize q L n) := by
    dsimp only [compactSize,pairSize]
    rw [show beta q+1 = delta q+(2*beta q-1) by unfold beta; ring,
      show 5*alpha q = alpha q+4*alpha q by ring,Real.rpow_add (h_pos L),Real.rpow_add (R_pos L n)]
    ring
  rw [he]
  exact mul_le_of_le_one_left (by unfold pairSize; positivity [h_pos L,R_pos L n])
    (ExteriorHierarchySums.radius_power_le_one hL (alpha_pos hq).le n)

theorem normalized_forcing {q : ℝ} (hq : 3 ≤ q) (L K C : ℝ) (n : ℕ) :
    forcing q L K C n/(2*Gamma q L n*d q L n) =
      128*((2*C*K+12)*compactSize q L n+2*C*pairSize q L n) := by
  obtain ⟨hd,hv⟩ := speeds hq L n
  rw [←hd,←hv]
  unfold forcing
  field_simp [(Gamma_pos q L n).ne',(d_pos q L n).ne']
  ring

/-- The entry contribution retains the compact impulse constant. Its
extra power h^delta leaves room for the inhomogeneous pair forcing. -/
theorem eventually_paid {q : ℝ} (hq : 3 ≤ q) {K C A : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hA : 512*(2*C*K+12+2*C) ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ,
      (2*A*compactSize q L n + forcing q L K C n/(2*Gamma q L n*d q L n))*
        Real.exp (64*(h L)^beta q) ≤ A*pairSize q L n := by
  have hhp : ∀ p : ℝ, 0 < p → Tendsto (fun L : ℝ => h L^p) atTop (𝓝 (0:ℝ)) := by
    intro p hp
    simpa only [h,Real.zero_rpow hp.ne',Function.comp_def] using
      (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero
  have hExp : Tendsto (fun L : ℝ => Real.exp (64*(h L)^beta q)) atTop (𝓝 1) := by
    simpa only [mul_zero,Real.exp_zero] using ((hhp _ (beta_pos hq)).const_mul 64).rexp
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (hhp _ (delta_pos hq)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    hExp.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with L hL hSmall hExpSmall
  intro n
  have hsize : 0 ≤ pairSize q L n := by unfold pairSize; positivity [h_pos L,R_pos L n]
  have hs := (compact_le hq hL n).trans (mul_le_mul_of_nonneg_right hSmall.le hsize)
  have hp : compactSize q L n ≤ pairSize q L n := hs.trans (by linarith)
  have hc : 0 ≤ 2*C*K+12 := by positivity
  have hA0 : 0 ≤ A := (show 0 ≤ 512*(2*C*K+12+2*C) by positivity).trans hA
  rw [normalized_forcing hq]
  have hx : 0 ≤ 2*A*compactSize q L n+128*((2*C*K+12)*compactSize q L n+2*C*pairSize q L n) := by
    have : 0 ≤ compactSize q L n := by unfold compactSize; positivity [h_pos L,R_pos L n]
    positivity
  apply (mul_le_mul_of_nonneg_left hExpSmall.le hx).trans
  nlinarith only [mul_le_mul_of_nonneg_left hs hA0,mul_le_mul_of_nonneg_left hp hc,
    mul_le_mul_of_nonneg_right hA hsize]

end EulerLean.Scales.BootstrapPairImpulse

import EulerLean.Scales.ConcentricMarginParameters
import EulerLean.Scales.ExteriorHierarchySums

/-!
# Uniform decay of the actual source error costs

Frozen source PDF pp.21--23,33--35,(3.9),(4.6)--(4.9). The literal
h^beta, eta_n^2/tau_n and h^(2beta-1)*Rn^(4alpha) remainders have ONE
index-independent exponential majorant. Fixed coefficients are chosen
BEFORE L, and one L works for ALL indices and every finite cutoff while
retaining the original scale/time/distance/reference/receiver margins.
No PDE trajectory, source allowance, crossing or stopped geometry is
supplied or constructed by this scalar hierarchy fact.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.SourceErrorSmall
open Filter
open scoped Topology

def cost (q L : ℝ) (n : ℕ) : ℝ :=
  h L^beta q+(eta q L n)^2/tau q L n+h L^(2*beta q-1)*R L n^(4*alpha q)

def majorant (q L : ℝ) : ℝ :=
  Real.exp (-beta q*L)+Real.exp (-(2*M q+9*delta q)*L)+Real.exp (-(2*beta q-1)*L)

theorem variance_clock_le {q L : ℝ} (hq : 3 ≤ q) (hL : 0 ≤ L) (n : ℕ) :
    (eta q L n)^2/tau q L n ≤ (etaStar q L)^2*h L^(9*delta q) := by
  rw [eta_sq_div_tau_eq]
  have hd : d q L n ≤ h L := by
    rw [d]
    exact mul_le_of_le_one_right (h_pos L).le
      (ExteriorHierarchySums.radius_power_le_one hL (rho_pos hq).le n)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (d_pos q L n).le hd (mul_nonneg (by norm_num) (delta_pos hq).le)) (sq_nonneg _)

theorem cost_le {q L : ℝ} (hq : 3 ≤ q) (hL : 0 ≤ L) (n : ℕ) :
    cost q L n ≤ majorant q L := by
  have hfirst : h L^beta q=Real.exp (-beta q*L) := by
    rw [h,←Real.exp_mul]
    congr 1
    ring
  have hvar : (etaStar q L)^2*h L^(9*delta q)=Real.exp (-(2*M q+9*delta q)*L) := by
    rw [etaStar,h,←Real.exp_nat_mul,←Real.exp_mul,←Real.exp_add]
    congr 1
    ring
  have hoff : h L^(2*beta q-1)*R L n^(4*alpha q) ≤ Real.exp (-(2*beta q-1)*L) := by
    have hh : h L^(2*beta q-1)=Real.exp (-(2*beta q-1)*L) := by
      rw [h,←Real.exp_mul]
      congr 1
      ring
    rw [←hh]
    exact mul_le_of_le_one_right (Real.rpow_pos_of_pos (h_pos L) _).le
      (ExteriorHierarchySums.radius_power_le_one hL (mul_nonneg (by norm_num) (alpha_pos hq).le) n)
  dsimp only [cost,majorant]
  exact add_le_add (add_le_add (le_of_eq hfirst) ((variance_clock_le hq hL n).trans_eq hvar)) hoff

theorem majorant_tendsto {q : ℝ} (hq : 3 ≤ q) (C : ℝ) :
    Tendsto (fun L : ℝ => C*majorant q L) atTop (𝓝 0) := by
  have exp_decay (a : ℝ) (ha : 0 < a) :
      Tendsto (fun L : ℝ => Real.exp (-a*L)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos ha)).mpr tendsto_id)
  have h1 := exp_decay (beta q) (beta_pos hq)
  have h2 := exp_decay (2*M q+9*delta q) (by
    have := ten_lt_M hq
    have := delta_pos hq
    positivity)
  have h3 := exp_decay (2*beta q-1) (by have := one_lt_beta hq;linarith)
  simpa only [majorant,zero_add,mul_zero] using ((h1.add h2).add h3).const_mul C

theorem eventually_all_small {q C ε : ℝ} (hq : 3 ≤ q) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ ∀ n : ℕ, C*cost q L n < ε := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(majorant_tendsto hq C).eventually (gt_mem_nhds hε)]
    with L hL hSmall
  exact ⟨hL,fun n => (mul_le_mul_of_nonneg_left (cost_le hq hL.le n) hC).trans_lt hSmall⟩

theorem exists_one_large_L {q B C ε δ : ℝ} (hq : 3 ≤ q) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hε : 0 < ε) (hδ : 0 < δ) (cstar : ℝ) (degrees : Finset ℕ) (L₀ : ℝ) :
    ∃ L : ℝ, L₀ ≤ L ∧ Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*alpha q*L ∧
      h L*cstar/2 ≤ δ ∧ ScaleMarginsAt q L ∧
      (∀ m∈degrees,varianceMarginSup q L m < ε) ∧ distanceMarginSup q L < ε ∧
      (∑' n : ℕ,tau q L n*(1+ell q L n)) < ε ∧
      (∀ n : ℕ,B*ReferenceBox.width q L n < 1/16) ∧
      (∀ n : ℕ,C*cost q L n < ε) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (eventually_all_small hq hC hε)
  obtain ⟨L,hLower,hL8,hL2,hMargin,hMargins,hVariance,hDistance,hTime,hBox⟩ :=
    ConcentricMarginParameters.exists_one_large_L hq hB hε hδ cstar degrees (max L₀ A)
  exact ⟨L,(le_max_left _ _).trans hLower,hL8,hL2,hMargin,hMargins,hVariance,hDistance,hTime,hBox,
    (hA L ((le_max_right _ _).trans hLower)).2⟩

end EulerLean.Scales.SourceErrorSmall

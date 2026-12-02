import EulerLean.Scales.ExteriorHierarchySums
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Uniform outgoing macro margins on the original contained physical stage

PDF21--23,34,41--42. The literal speed-to-radius ratio retains the observed
tau_n and has positive residual radial exponent alpha. A contained physical
stage therefore controls the linear outgoing extent without a logarithmic
duration premise. ONE late threshold after fixed K controls the complete
numerical macro envelope before all indices, cutoffs and histories.
No actual entry mean margin, matching, trajectory or macrocarrier is proved.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.OutgoingPairMacroMarginSmall
open Set Filter
open scoped Topology

theorem speed_ratio {q L:ℝ} (hq:3≤q) (hL:0≤L) (n:ℕ):
    (d q L n/tau q L n)/R L n=h L^(beta q-1)*R L n^alpha q ∧
      (d q L n/tau q L n)/R L n≤h L^(beta q-1) :=by
  have hEq:(d q L n/tau q L n)/R L n=h L^(beta q-1)*R L n^alpha q:=by
    rw [d_eq_exp,tau_eq_exp]
    simp only [h,R,div_eq_mul_inv,←Real.exp_neg]
    simp_rw [←Real.exp_mul,←Real.exp_add]
    congr 1
    rw [rho_eq_one_add_two_alpha hq]
    unfold beta
    ring
  refine ⟨hEq,?_⟩
  rw [hEq]
  exact mul_le_of_le_one_right (Real.rpow_pos_of_pos (h_pos L) _).le
    (ExteriorHierarchySums.radius_power_le_one hL (alpha_pos hq).le n)

theorem stage_extent_ratio {q L tin S T:ℝ} (hq:3≤q) (hL:0≤L) (n:ℕ)
    (htin:0≤tin) (hEnd:tin+tau q L n*S≤T) (hT:T≤1):
    ∀s∈Icc (0:ℝ) S,d q L n*s/R L n≤h L^(beta q-1) :=by
  have hτ:0<tau q L n:=tau_pos q L n
  have hLen:tau q L n*S≤1:=(le_add_of_nonneg_left htin).trans (hEnd.trans hT)
  intro s hs
  have hTime:tau q L n*s≤1:=(mul_le_mul_of_nonneg_left hs.2 hτ.le).trans hLen
  have hSpeed:0≤(d q L n/tau q L n)/R L n:=
    div_nonneg (div_nonneg (d_pos q L n).le hτ.le) (R_pos L n).le
  calc
    _=((d q L n/tau q L n)/R L n)*(tau q L n*s):=by
      field_simp [hτ.ne',(R_pos L n).ne']
    _≤((d q L n/tau q L n)/R L n)*1:=mul_le_mul_of_nonneg_left hTime hSpeed
    _≤h L^(beta q-1):=by simpa only [mul_one] using (speed_ratio hq hL n).2

theorem exists_threshold {q K δ:ℝ} (hq:3≤q) (hK:16≤K) (hδ:0<δ) (Lbase:ℝ):
    ∃Llate:ℝ,Lbase≤Llate ∧ 0≤Llate ∧ ∀L:ℝ,Llate≤L→
      (136*h L^beta q+((25/8:ℝ)*K+2)*h L+(25/8:ℝ)*h L^(beta q-1)≤δ/2) ∧
      ∀n:ℕ,136*h L^beta q+((25/8:ℝ)*K+2)*(d q L n/R L n)+
        (25/8:ℝ)*((d q L n/tau q L n)/R L n)≤δ/2 :=by
  have hh:Tendsto h atTop (𝓝 (0:ℝ)):=Real.tendsto_exp_neg_atTop_nhds_zero
  have hPow (p:ℝ) (hp:0<p):Tendsto (fun L:ℝ=>h L^p) atTop (𝓝 (0:ℝ)):=by
    simpa only [Real.zero_rpow hp.ne',Function.comp_def] using
      (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp hh
  have hLimit:Tendsto (fun L:ℝ=>136*h L^beta q+((25/8:ℝ)*K+2)*h L+
      (25/8:ℝ)*h L^(beta q-1)) atTop (𝓝 (0:ℝ)):=by
    simpa only [mul_zero,zero_add] using
      (((hPow (beta q) (beta_pos hq)).const_mul 136).add
        (hh.const_mul ((25/8:ℝ)*K+2))).add
        ((hPow (beta q-1) (sub_pos.mpr (one_lt_beta hq))).const_mul (25/8:ℝ))
  obtain ⟨A,hA⟩:=eventually_atTop.mp (hLimit.eventually (gt_mem_nhds (half_pos hδ)))
  refine ⟨max (max Lbase A) 0,(le_max_left _ _).trans (le_max_left _ _),le_max_right _ _,?_⟩
  intro L hL
  have hL0:0≤L:=(le_max_right (max Lbase A) 0).trans hL
  have hBound:136*h L^beta q+((25/8:ℝ)*K+2)*h L+
      (25/8:ℝ)*h L^(beta q-1)≤δ/2:=
    (hA L ((le_max_right Lbase A).trans ((le_max_left _ _).trans hL))).le
  refine ⟨hBound,?_⟩
  intro n
  have hPosition:d q L n/R L n≤h L:=by
    change positionRatio q L n≤h L
    rw [positionRatio_eq_rpow hq]
    exact mul_le_of_le_one_right (h_pos L).le
      (ExteriorHierarchySums.radius_power_le_one hL0
        (mul_nonneg (by norm_num) (alpha_pos hq).le) n)
  have hCoefficient:0≤(25/8:ℝ)*K+2:=by linarith only [hK]
  exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPosition hCoefficient))
    (mul_le_mul_of_nonneg_left (speed_ratio hq hL0 n).2 (by norm_num))).trans hBound

end EulerLean.Scales.OutgoingPairMacroMarginSmall

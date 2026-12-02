import EulerLean.Scales.ChooseL

/-!
# One fixed large L also makes the reference box small at every index

Source PDF68–69 (6.11) and PDF72 initial-chart smallness. The actual width
is tau_n*h^beta+eta_n^2, with the frozen hierarchy. A true uniform bound
by exp(-2L)+exp(-2ML) tends to zero after q and B_ref are fixed. Combining
this with the existing scale-margin theorem selects ONE L before ALL
indices and any physical cutoff, while retaining all original requested
variance/distance/time margins. No reference trajectory or exit condition
is supplied or constructed. The final implication only transfers the
literal source box bound to the initial small-U chart requirement.
-/
noncomputable section
namespace EulerLean.Scales.ReferenceBox
open Filter
open scoped Topology

def width (q L:ℝ) (n:ℕ):ℝ:=tau q L n*(h L)^beta q+(eta q L n)^2

theorem width_le {q L:ℝ} (hq:3≤q) (hL:0≤L) (n:ℕ):
    width q L n≤Real.exp (-2*L)+Real.exp (-(2*M q)*L):=by
  have ht:tau q L n*(h L)^beta q=Real.exp (-L*(2+alpha q*(n:ℝ)^2)):=by
    rw [tau_eq_exp,h,←Real.exp_mul,←Real.exp_add]
    congr 1
    unfold beta delta
    ring
  have hη:(eta q L n)^2=Real.exp (-2*L*(M q+E q+5*alpha q*(n:ℝ)^2)):=by
    rw [eta_eq_exp,←Real.exp_nat_mul]
    congr 1
    ring
  rw [width,ht,hη]
  have ha:=alpha_pos hq
  have hE:=E_pos hq
  apply add_le_add <;> apply Real.exp_le_exp.mpr
  · nlinarith [mul_nonneg hL (mul_nonneg ha.le (sq_nonneg (n:ℝ)))]
  · nlinarith [mul_nonneg hL (show 0≤E q+5*alpha q*(n:ℝ)^2 by positivity)]

theorem majorant_tendsto {q:ℝ} (hq:3≤q) (B:ℝ):
    Tendsto (fun L:ℝ=>B*(Real.exp (-2*L)+Real.exp (-(2*M q)*L))) atTop (𝓝 0):=by
  have hM:=ten_lt_M hq
  have h1:Tendsto (fun L:ℝ=>Real.exp (-2*L)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by norm_num : (-2:ℝ)<0)).mpr tendsto_id)
  have h2:Tendsto (fun L:ℝ=>Real.exp (-(2*M q)*L)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by linarith : -(2*M q)<0)).mpr tendsto_id)
  simpa only [zero_add,mul_zero] using (h1.add h2).const_mul B

theorem eventually_all_small {q B ε:ℝ} (hq:3≤q) (hB:0≤B) (hε:0<ε):
    ∀ᶠL:ℝ in atTop,0<L∧∀n:ℕ,B*width q L n<ε:=by
  filter_upwards [eventually_gt_atTop (0:ℝ),(majorant_tendsto hq B).eventually (gt_mem_nhds hε)] with L hL hs
  refine ⟨hL,fun n=>?_⟩
  exact (mul_le_mul_of_nonneg_left (width_le hq hL.le n) hB).trans_lt hs


theorem exists_one_large_L {q B ε:ℝ} (hq:3≤q) (hB:0≤B) (hε:0<ε)
    (degrees:Finset ℕ) (L₀:ℝ):
    ∃L:ℝ,L₀≤L∧Real.log 8≤L∧Real.log 2≤3*alpha q*L∧ScaleMarginsAt q L∧
      (∀m∈degrees,varianceMarginSup q L m<ε)∧distanceMarginSup q L<ε∧
      (∑'n:ℕ,tau q L n*(1+ell q L n))<ε∧
      (∀n:ℕ,B*width q L n<1/16):=by
  obtain ⟨A,hA⟩:=eventually_atTop.mp (eventually_all_small (ε:=1/16) hq hB (by norm_num))
  obtain ⟨L,hL₀,hL8,hL2,hm,hv,hd,ht⟩:=Scales.exists_one_large_L hq hε degrees (max L₀ A)
  exact ⟨L,(le_max_left _ _).trans hL₀,hL8,hL2,hm,hv,hd,ht,
    (hA L ((le_max_right _ _).trans hL₀)).2⟩

theorem initial_unstable_small {q L B:ℝ}
    (hb:∀n:ℕ,B*width q L n<1/16) {U:ℕ→ℝ}
    (hU:∀n:ℕ,|U n|≤B*(tau q L n*(h L)^beta q+(eta q L n)^2)):
    ∀n:ℕ,|U n|≤1/16:=fun n=>(hU n).trans (hb n).le

end EulerLean.Scales.ReferenceBox

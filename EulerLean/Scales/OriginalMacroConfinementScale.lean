import EulerLean.Scales.OutgoingPairMacroMarginSmall
import EulerLean.Scales.TriggeredInitialCarrierParameters
import EulerLean.Scales.ChooseL

/-! Pay the relative physical centroid speed, initial support and
component core in the enclosing disk of Proposition 4.5. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.OriginalMacroConfinementScale
open Filter Vortex
open scoped Topology

def speed (q L σ : ℝ) (n : ℕ) : ℝ :=
  136*h L^beta q*R L n+(256/σ^2+8/σ)*(Gamma q L n/d q L n)

theorem speed_nonneg {q L σ : ℝ} (hσ : 0<σ) (n : ℕ) : 0≤speed q L σ n := by
  unfold speed
  positivity [h_pos L,R_pos L n,Gamma_pos q L n,d_pos q L n]

/-- All indices, including the initial large outgoing state, satisfy
the same strict physical budget before the finite cutoff is chosen. -/
theorem eventually_paid {q σ δ : ℝ} (hq : 3≤q) (hσ : 0<σ) (hσ₁ : σ≤1) (hδ : 0<δ) (v : VortexState) :
    ∀ᶠ L : ℝ in atTop,Real.log 8≤L ∧ Real.log 2≤3*alpha q*L ∧
      h L*σ/4≤δ ∧
      (∀ n : ℕ,a q L n+max 2 ‖ConfigurationField.centralState v.1 v.2‖*d q L n≤(δ/4)*R L n/2) ∧
      ∀ n : ℕ,σ*d q L n/32+speed q L σ n+3*(δ/4)*R L n/4<δ*R L n/2 := by
  let C := 256/σ^2+8/σ
  have hC : 0≤C := by dsimp only [C];positivity
  have hh : Tendsto h atTop (𝓝 (0:ℝ)) := Real.tendsto_exp_neg_atTop_nhds_zero
  have hp (p : ℝ) (hp : 0<p) : Tendsto (fun L:ℝ=>h L^p) atTop (𝓝 (0:ℝ)) := by
    simpa only [Real.zero_rpow hp.ne',Function.comp_def] using (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp hh
  have hBudget : Tendsto (fun L : ℝ => h L+136*h L^beta q+C*h L^(beta q-1)) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero,zero_add] using (hh.add ((hp (beta q) (beta_pos hq)).const_mul 136)).add
      ((hp (beta q-1) (sub_pos.mpr (one_lt_beta hq))).const_mul C)
  obtain ⟨Li,_,_,hInit⟩ := TriggeredInitialCarrierParameters.exists_threshold hq (by positivity : 0<δ/4) v 0
  filter_upwards [eventually_scale_admissible hq,eventually_ge_atTop Li,hh.eventually (gt_mem_nhds hδ),
    hBudget.eventually (gt_mem_nhds (by positivity : 0<δ/4))] with L hAdm hLi hSmall hPay
  have hL : 0≤L := (L_pos_of_log_eight_le hAdm.1).le
  have hs : h L*σ≤h L := mul_le_of_le_one_right (h_pos L).le hσ₁
  refine ⟨hAdm.1,hAdm.2,by linarith only [hSmall,hs,hδ],hInit L hLi,?_⟩
  intro n
  have hd := Patch.NonselfCentroidBallSpatial.d_le_h_mul_radius hq hL n
  have hSpeed := (div_le_iff₀ (R_pos L n)).mp (OutgoingPairMacroMarginSmall.speed_ratio hq hL n).2
  have hClock : Gamma q L n/d q L n=d q L n/tau q L n := by
    rw [tau]
    field_simp [(d_pos q L n).ne',(Gamma_pos q L n).ne']
  have hSpeed' := mul_le_mul_of_nonneg_left hSpeed hC
  have hCore : σ*d q L n/32≤h L*R L n := by
    have hσd := mul_le_of_le_one_left (d_pos q L n).le hσ₁
    linarith only [hd,hσd,d_pos q L n]
  have hAll := mul_lt_mul_of_pos_right hPay (R_pos L n)
  unfold speed
  rw [hClock]
  change _+(136*h L^beta q*R L n+C*(d q L n/tau q L n))+_ < _
  nlinarith only [hAll,hCore,hSpeed',mul_pos hδ (R_pos L n)]

end EulerLean.Scales.OriginalMacroConfinementScale

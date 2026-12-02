import EulerLean.Scales.ExteriorClockCosts
import EulerLean.Scales.ChooseL

/-! Fixed-K companion payment and one original scale, without selected-family imports. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.NativeCompanionCostMargins
open Set Filter MeasureTheory
open scoped Topology

def base (c K:ℝ):ℝ:=160/(c^3*K^2)+512/(c^4*K^3)+4096/(c^3*K^2)+
  1280/(c^4*K^3)+29491200/(7*c^8*K^7)

def price (q L c K:ℝ) (n:ℕ) (D:ℝ):ℝ:=
  let τ:=tau q L n
  let dₙ:=d q L n
  let m:=h L^beta q
  let AR:=64*m
  let BR:=2097152*h L^(2*beta q-1)
  let HR:=256*m*R L n^(nu q-3)
  base c K+16384*(τ*m)/(c^2*K)+(AR+τ*BR+dₙ*HR+2*τ*dₙ^2*HR^2)*D

theorem price_le {q L c K:ℝ} (hq:3≤q) (hL:0≤L) (hc:0<c) (hK:0<K)
    (n:ℕ) {D:ℝ} (_hD:0≤D) (hD1:D≤1):
    price q L c K n D≤base c K+(4326016+16384/(c^2*K))*h L^beta q:=by
  let τ:=tau q L n
  let dₙ:=d q L n
  let m:=h L^beta q
  let AR:=64*m
  let BR:=2097152*h L^(2*beta q-1)
  let HR:=256*m*R L n^(nu q-3)
  have ht:0<τ:=tau_pos q L n
  have hd:0<dₙ:=d_pos q L n
  have hm:0<m:=Real.rpow_pos_of_pos (h_pos L) _
  have hBR:0<BR:=mul_pos (by norm_num) (Real.rpow_pos_of_pos (h_pos L) _)
  have hHR:0<HR:=mul_pos (mul_pos (by norm_num) hm) (Real.rpow_pos_of_pos (R_pos L n) _)
  have hRemote:AR+τ*BR+dₙ*HR+2*τ*dₙ^2*HR^2≤4326016*m:=by
    have hh:=ExteriorClockCosts.cost_bound (q:=q) (L:=L) (CA:=64) (CB:=2097152) (CH:=256)
      (A:=AR) (B:=BR) (H:=HR) hq hL n (by norm_num) (by norm_num) hHR.le le_rfl le_rfl (by dsimp only [HR,m];ring_nf;exact le_rfl)
    have h0:0≤AR+τ*BR+dₙ*HR:=by dsimp only [AR];positivity
    dsimp only [ExteriorClockCosts.physicalCost] at hh
    norm_num only [show (64+2097152+256+256^2:ℝ)=2163008 by norm_num] at hh
    change AR+τ*BR+dₙ*HR+τ*dₙ^2*HR^2≤2163008*m at hh
    nlinarith only [hh,h0]
  have hDpay:(AR+τ*BR+dₙ*HR+2*τ*dₙ^2*HR^2)*D≤4326016*m:=
    (mul_le_of_le_one_right (by positivity) hD1).trans hRemote
  have hClock:τ*m≤m:=by
    rw [ExteriorClockCosts.gradient_instantaneous_clock_eq]
    have hh:=ExteriorClockCosts.h_power_radius_le (q:=q) hL (s:=2-beta q) (r:=alpha q)
      (sub_nonneg.mpr (beta_lt_two hq).le) (alpha_pos hq).le n
    simpa only [show beta q+(2-beta q)=2 by ring] using hh
  have hPaid:16384*(τ*m)/(c^2*K)≤(16384/(c^2*K))*m:=by
    calc
      _=(16384/(c^2*K))*(τ*m):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hClock (by positivity:0≤16384/(c^2*K))
  dsimp only [price]
  change base c K+16384*(τ*m)/(c^2*K)+(AR+τ*BR+dₙ*HR+2*τ*dₙ^2*HR^2)*D≤_
  nlinarith only [hDpay,hPaid]

theorem eventually_price {q c K ε:ℝ} (hq:3≤q) (hc:0<c) (hK:0<K) (hBase:base c K<ε):
    ∀ᶠL:ℝ in atTop,0≤L ∧ ∀n:ℕ,∀D∈Icc (0:ℝ) 1,price q L c K n D<ε:=by
  let C:=4326016+16384/(c^2*K)
  have hDecay:Tendsto (fun L:ℝ=>C*h L^beta q) atTop (𝓝 0):=by
    have he:Tendsto (fun L:ℝ=>Real.exp (-beta q*L)) atTop (𝓝 0):=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos (beta_pos hq))).mpr tendsto_id)
    have hExp (L:ℝ):h L^beta q=Real.exp (-beta q*L):=by
      rw [h,←Real.exp_mul]
      congr 1
      ring
    simpa only [hExp,mul_zero] using he.const_mul C
  filter_upwards [eventually_ge_atTop (0:ℝ),hDecay.eventually (gt_mem_nhds (sub_pos.mpr hBase))] with L hL hSmall
  refine ⟨hL,?_⟩
  intro n D hD
  have hh:=price_le hq hL hc hK n hD.1 hD.2
  dsimp only [C] at hSmall
  linarith only [hh,hSmall]

/-- This numerical K choice is made before any orbit, concentration
constant, technical source family or finite cutoff. -/
theorem eventually_K {c ε:ℝ} (_hc:0<c) (hε:0<ε):
    ∀ᶠK:ℝ in atTop,0<K ∧ base c K<ε:=by
  have hInv:Tendsto (fun K:ℝ=>K⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have h2:=hInv.pow 2
  have h3:=hInv.pow 3
  have h7:=hInv.pow 7
  have hSum:=((((h2.const_mul (160/c^3)).add (h3.const_mul (512/c^4))).add
    (h2.const_mul (4096/c^3))).add (h3.const_mul (1280/c^4))).add (h7.const_mul (29491200/(7*c^8)))
  have heq (K:ℝ):base c K=(160/c^3)*(K⁻¹)^2+(512/c^4)*(K⁻¹)^3+
      (4096/c^3)*(K⁻¹)^2+(1280/c^4)*(K⁻¹)^3+(29491200/(7*c^8))*(K⁻¹)^7:=by
    simp only [base,div_eq_mul_inv,mul_inv_rev,inv_pow]
    ring
  have hBase:Tendsto (fun K:ℝ=>base c K) atTop (𝓝 0):=by
    simpa only [heq,zero_pow (by decide:2≠0),zero_pow (by decide:3≠0),zero_pow (by decide:7≠0),
      mul_zero,zero_add] using hSum
  filter_upwards [eventually_gt_atTop (0:ℝ),hBase.eventually (gt_mem_nhds hε)] with K hK hSmall
  exact ⟨hK,hSmall⟩

end EulerLean.Scales.NativeCompanionCostMargins

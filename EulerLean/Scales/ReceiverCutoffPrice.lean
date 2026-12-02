import EulerLean.Scales.ReceiverRemainderLedger

/-! Pay the two logarithmic projection losses in (5.23) by one fixed positive
power of the actual distance. This works before every cutoff and level. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.ReceiverCutoffPrice
open Filter Set
open scoped Topology

theorem absorb {q c d a:ℝ} (hq:3≤q) (hc:0≤c) (hd:0<d) (ha:2*d≤a) (m:ℕ) :
    ∀ᶠL:ℝ in atTop,∀n:ℕ,let X:=Real.log (D q L n)
      (1+c*X)^m*Real.exp (-a*X)≤(D q L n)^(-d) := by
  have hlim:Tendsto (fun x:ℝ=>(1+c)^m*(x^m*Real.exp (-d*x))) atTop (𝓝 0):=by
    simpa only [Real.rpow_natCast,mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m:ℝ) d hd).const_mul ((1+c)^m)
  obtain ⟨V,hV⟩:=eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  filter_upwards [EarlyReceiverClock.eventually_log_distance hq (max 1 V),
    eventually_ge_atTop (Real.log 8)] with L hLog hL
  intro n
  let X:=Real.log (D q L n)
  have hx:1≤X:=(le_max_left ..).trans (hLog n)
  have hX:0≤X:=zero_le_one.trans hx
  have hP:1+c*X≤(1+c)*X:=by linarith only [hx]
  have hbase:0≤1+c*X:=by positivity
  have hPow:=pow_le_pow_left₀ hbase hP m
  rw [mul_pow] at hPow
  have hone:(1+c*X)^m*Real.exp (-d*X)≤1:=
    (mul_le_mul_of_nonneg_right hPow (Real.exp_pos _).le).trans
      ((mul_assoc ..).le.trans (hV X ((le_max_right ..).trans (hLog n))).le)
  have he:Real.exp (-a*X)≤Real.exp (-d*X)*Real.exp (-d*X):=by
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right ha hX]
  change (1+c*X)^m*Real.exp (-a*X)≤_
  calc
    _≤(1+c*X)^m*(Real.exp (-d*X)*Real.exp (-d*X)):=mul_le_mul_of_nonneg_left he (pow_nonneg hbase m)
    _≤Real.exp (-d*X):=by rw [←mul_assoc];exact mul_le_of_le_one_left (Real.exp_pos _).le hone
    _=(D q L n)^(-d):=by rw [Real.rpow_def_of_pos (D_pos (L_pos_of_log_eight_le hL) q n)];congr 1;ring

theorem both {q c lam:ℝ} (hq:3≤q) (hc:0<c) (hl:0<lam) :
    ∃d>(0:ℝ),d≤1 ∧ ∀ᶠL:ℝ in atTop,∀n:ℕ,let X:=Real.log (D q L n)
      (1+c*X)^2*Real.exp (-X/4)≤(D q L n)^(-d) ∧
      Real.exp (-(lam/2*c)*X)*(1+c*X)≤(D q L n)^(-d) := by
  let b:=min (1/4:ℝ) (lam/2*c)
  have hb:0<b:=lt_min (by norm_num) (mul_pos (half_pos hl) hc)
  have h₁:b≤1/4:=min_le_left _ _
  have h₂:b≤lam/2*c:=min_le_right _ _
  refine ⟨b/2,half_pos hb,by linarith only [h₁],?_⟩
  filter_upwards [absorb (a:=1/4) hq hc.le (half_pos hb) (by linarith only [h₁]) 2,
    absorb (a:=lam/2*c) hq hc.le (half_pos hb) (by linarith only [h₂]) 1] with L early late
  intro n
  refine ⟨?_,?_⟩
  · simpa only [show ∀X:ℝ,-(1/4:ℝ)*X= -X/4 by intro X;ring] using early n
  · simpa only [pow_one,mul_comm (1+c*Real.log (D q L n))] using late n

end EulerLean.Scales.ReceiverCutoffPrice

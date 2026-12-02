import EulerLean.Patch.BootstrapCoupledPrice

/-! Integration of the actual neutral rows with unit weight. The shifted
quartic source costs the fifth power of the current clock. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapUnitIntegralPrice
open Set MeasureTheory

theorem from_majorant {f P:ℝ→ℝ} {S B:ℝ} (hB:0≤B) (hP:ContinuousOn P (Icc 0 S))
    (integral:∀s∈Icc (0:ℝ) S,f s≤f 0+∫u in 0..s,P u)
    (bound:∀s∈Icc (0:ℝ) S,P s≤B) : ∀v∈Icc (0:ℝ) S,f v≤f 0+S*B := by
  intro v hv
  have hi:=hP.mono (Icc_subset_Icc le_rfl hv.2)
  have hle:=intervalIntegral.integral_mono_on (μ:=volume) hv.1 (hi.intervalIntegrable_of_Icc hv.1)
    (intervalIntegrable_const (c:=B)) (fun s hs=>bound s ⟨hs.1,hs.2.trans hv.2⟩)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hle
  exact (integral v hv).trans (add_le_add le_rfl (hle.trans (mul_le_mul_of_nonneg_right hv.2 hB)))

theorem polynomial {s s₀ S ε V:ℝ} (hs:s∈Icc (0:ℝ) S) (h₀:s₀∈Icc (0:ℝ) 1)
    (hε:0≤ε) (hV:0≤V) : ε*(1+s₀+s)^4+V≤16*(ε+V)*(1+S)^4 := by
  have hT:1≤1+S:=by linarith only [hs.1,hs.2]
  have hpow:(1+s₀+s)^4≤16*(1+S)^4:=by
    calc (1+s₀+s)^4≤(2*(1+S))^4:=pow_le_pow_left₀ (by linarith only [h₀.1,hs.1]) (by linarith only [h₀.2,hs.1,hs.2]) 4
         _=16*(1+S)^4:=by ring
  have hV':V≤V*(1+S)^4:=le_mul_of_one_le_right hV (one_le_pow₀ hT)
  nlinarith only [mul_le_mul_of_nonneg_left hpow hε,hV',hV,mul_nonneg hV (pow_nonneg (zero_le_one.trans hT) 4)]

theorem integrate {M S e c Z F Y₀:ℝ} (hM:0≤M) (hS:0≤S) (he:0≤e) (hc:0≤c) (hZ:0≤Z)
    (hF:0≤F) (h₀:Y₀≤e) :
    Y₀+S*(M*(c*Z+F+16*e*(1+S)^4))≤(1+16*M)*e*(1+S)^5+(M*(1+S))*(c*Z+F) := by
  let T:=1+S
  have hT:1≤T:=by dsimp only [T];linarith only [hS]
  have hsrc:e≤e*T^5:=le_mul_of_one_le_right he (one_le_pow₀ hT)
  have hθ:S≤T:=by dsimp only [T];linarith
  have hPay:=mul_le_mul_of_nonneg_right hθ (mul_nonneg hM (add_nonneg (mul_nonneg hc hZ) hF))
  have hPoly:=mul_le_mul_of_nonneg_right hθ (mul_nonneg (mul_nonneg (mul_nonneg hM (by norm_num:0≤(16:ℝ))) he)
    (pow_nonneg (zero_le_one.trans hT) 4))
  change Y₀+S*(M*(c*Z+F+16*e*T^4))≤(1+16*M)*e*T^5+(M*T)*(c*Z+F)
  nlinarith only [h₀,hsrc,hPay,hPoly]

end EulerLean.Patch.BootstrapUnitIntegralPrice

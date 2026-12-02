import EulerLean.Foundation.OutgoingMidpointIntegratingFactor
import EulerLean.Foundation.OutgoingFeedbackDecayIntegrals

/-!
# Uniformly bounded integrating factor for the outgoing midpoint row

Source PDF42, the second row of(5.6) in the proof of(5.7). The actual
integrating-factor theorem supplies BOTH forcing and coefficient L1
before its true primitive formula is used. The genuine finite inverse
cube integral and M*T<=1 bound the exponential uniformly on every prefix.

For K,C>=1 and actual0<=y(0)<=E, the fixed factor
C*K*exp(C*(1/(2*K^2)+1)) depends on K,C only. The arbitrary nonnegative
L1 x appears through its actual integral, with no pointwise FTC assigned.
This is a scalar consequence, not a patch/reference estimate or a proof
of the coupled outgoing comparison. T=0 is included.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.OutgoingMidpointBound
open Set Filter MeasureTheory
open scoped Topology

theorem bound {x y:ℝ→ℝ} {K C E M T:ℝ}
    (hK:1≤K) (hC:1≤C) (hE:0≤E) (hM:0≤M) (hT:0≤T) (hSmall:M*T≤1)
    (hx:IntervalIntegrable x volume 0 T)
    (hpos:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤x t)
    (hy:AbsolutelyContinuousOnInterval y 0 T) (hY₀:0≤y 0 ∧ y 0≤E)
    (hd:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      deriv y t≤C*(x t+E+M*(K+t))+C*(((K+t)^3)⁻¹+M)*y t) :
    let C₁:=C*K*Real.exp (C*(1/(2*K^2)+1))
    IntervalIntegrable (fun t=>C*(x t+E+M*(K+t))) volume 0 T ∧
    IntervalIntegrable (fun t=>C*(((K+t)^3)⁻¹+M)) volume 0 T ∧
    ∀t∈Icc (0:ℝ) T,
      y t≤C₁*(E*(1+t)+(∫s in 0..t,x s)+M*(t+t^2)) :=by
  dsimp only
  have hK0:0<K:=lt_of_lt_of_le (by norm_num) hK
  have hC0:0≤C:=zero_le_one.trans hC
  have hData:=OutgoingMidpointIntegratingFactor.bound hK0 hC0 hE hM hT hx hpos hy hd
  refine ⟨hData.1,hData.2.1,?_⟩
  intro t ht
  let I:ℝ:=∫s in 0..t,x s
  have hI:0≤I:=intervalIntegral.integral_nonneg_of_ae_restrict ht.1
    (hpos.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)))
  have hMt:M*t≤1:=(mul_le_mul_of_nonneg_left ht.2 hM).trans hSmall
  have hDecay:=(OutgoingFeedbackDecayIntegrals.inverse_cube hK0 ht.1).2.2
  have hCost:C*((∫s in 0..t,((K+s)^3)⁻¹)+M*t)≤C*(1/(2*K^2)+1):=
    mul_le_mul_of_nonneg_left (add_le_add hDecay hMt) hC0
  have hCK:1≤C*K:=one_le_mul_of_one_le_of_one_le hC hK
  have hCKC:C≤C*K:=le_mul_of_one_le_right hC0 hK
  have hPoly:K*t+t^2/2≤K*(t+t^2):=by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg t),sq_nonneg t]
  have hFirst:y 0≤C*K*E:=hY₀.2.trans (le_mul_of_one_le_left hE hCK)
  have hSecond:C*I≤C*K*I:=mul_le_mul_of_nonneg_right hCKC hI
  have hThird:C*(E*t)≤C*K*(E*t):=
    mul_le_mul_of_nonneg_right hCKC (mul_nonneg hE ht.1)
  have hFourth:C*(M*(K*t+t^2/2))≤C*K*(M*(t+t^2)):=by
    have hh:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPoly hM) hC0
    exact hh.trans_eq (by ring)
  have hBracket:y 0+C*(I+E*t+M*(K*t+t^2/2))≤
      C*K*(E*(1+t)+I+M*(t+t^2)):=by
    calc
      _=y 0+C*I+C*(E*t)+C*(M*(K*t+t^2/2)):=by ring
      _≤C*K*E+C*K*I+C*K*(E*t)+C*K*(M*(t+t^2)):=
        add_le_add (add_le_add (add_le_add hFirst hSecond) hThird) hFourth
      _=C*K*(E*(1+t)+I+M*(t+t^2)):=by ring
  have hBracket0:0≤y 0+C*(I+E*t+M*(K*t+t^2/2)):=
    add_nonneg hY₀.1 (mul_nonneg hC0 (add_nonneg (add_nonneg hI (mul_nonneg hE ht.1))
      (mul_nonneg hM (add_nonneg (mul_nonneg hK0.le ht.1) (div_nonneg (sq_nonneg t) (by norm_num))))))
  calc
    y t≤(y 0+C*(I+E*t+M*(K*t+t^2/2)))*
        Real.exp (C*((∫s in 0..t,((K+s)^3)⁻¹)+M*t)):=hData.2.2 t ht
    _≤(y 0+C*(I+E*t+M*(K*t+t^2/2)))*Real.exp (C*(1/(2*K^2)+1)):=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hCost) hBracket0
    _≤(C*K*(E*(1+t)+I+M*(t+t^2)))*Real.exp (C*(1/(2*K^2)+1)):=
      mul_le_mul_of_nonneg_right hBracket (Real.exp_pos _).le
    _=(C*K*Real.exp (C*(1/(2*K^2)+1)))*(E*(1+t)+I+M*(t+t^2)):=by ring

end EulerLean.OutgoingMidpointBound

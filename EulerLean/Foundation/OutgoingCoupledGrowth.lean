import EulerLean.Foundation.OutgoingVectorFeedback
import EulerLean.Foundation.OutgoingVectorIntegralComparison

/-!
# The outgoing two-row scalar growth bound

Source PDF42, the calculus conclusion(5.7) from the genuine AE rows(5.6).
The proof uses the bounded second-row integrating factor, triangular
feedback, the remaining finite decay integrals and variable-cost Gronwall
in the manuscript's order. The literal constant depends on fixed K,C
only. Actual patch/reference maximum rows and stopped geometry remain
separate PDE obligations; no such row is claimed to be derived here.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.OutgoingCoupledGrowth
open Set Filter MeasureTheory
open scoped Topology

theorem bound {x y:ℝ→ℝ} {K C E M T:ℝ}
    (hK:1≤K) (hC:1≤C) (hE:0≤E) (hM:0≤M) (hT:0≤T) (hSmall:M*T≤1)
    (hx:AbsolutelyContinuousOnInterval x 0 T) (hy:AbsolutelyContinuousOnInterval y 0 T)
    (hpos:∀t∈Icc (0:ℝ) T,0≤x t) (hX₀:x 0≤E) (hY₀:0≤y 0 ∧ y 0≤E)
    (hDX:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      deriv x t≤C*(((K+t)^3)⁻¹*x t+((K+t)^4)⁻¹*y t+E*((K+t)^4)⁻¹+M*(1+x t)))
    (hDY:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      deriv y t≤C*(x t+E+M*(K+t))+C*(((K+t)^3)⁻¹+M)*y t) :
    let C₁:=C*K*Real.exp (C*(1/(2*K^2)+1))
    let C₂:=1+C*(2+C₁)
    let Cx:=C₂*Real.exp (C₂*(1/(2*K^2)+1))
    let Cy:=C₁*(1+Cx)
    let Cstar:=Cx+Cy
    1≤Cstar ∧ ∀t∈Icc (0:ℝ) T,
      x t≤Cstar*(E+M*t) ∧ y t≤Cstar*(E*(1+t)+M*(t+t^2)) :=by
  dsimp only
  let C₁:=C*K*Real.exp (C*(1/(2*K^2)+1))
  let C₂:=1+C*(2+C₁)
  let Cx:=C₂*Real.exp (C₂*(1/(2*K^2)+1))
  let Cy:=C₁*(1+Cx)
  have hK0:0<K:=lt_of_lt_of_le (by norm_num) hK
  have hC0:0≤C:=zero_le_one.trans hC
  have hC₁:0≤C₁:=mul_nonneg (mul_nonneg hC0 hK0.le) (Real.exp_pos _).le
  have hC₂:1≤C₂:=le_add_of_nonneg_right (mul_nonneg hC0 (add_nonneg (by norm_num) hC₁))
  have hC₂0:0≤C₂:=zero_le_one.trans hC₂
  have hExp:1≤Real.exp (C₂*(1/(2*K^2)+1)):=Real.one_le_exp_iff.mpr (by positivity)
  have hCx:1≤Cx:=one_le_mul_of_one_le_of_one_le hC₂ hExp
  have hCx0:0≤Cx:=zero_le_one.trans hCx
  have hCy:0≤Cy:=mul_nonneg hC₁ (add_nonneg zero_le_one hCx0)
  have hXC:ContinuousOn x (Icc (0:ℝ) T):=hx.continuousOn.mono Icc_subset_uIcc
  have hxI:IntervalIntegrable x volume 0 T:=hXC.intervalIntegrable_of_Icc hT
  have hPos:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤x t:=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hpos t ht
  have hFeedback:=OutgoingVectorFeedback.bound hK hC hE hM hT hSmall hx hy hpos hX₀ hY₀ hDX hDY
  have hIntegral:∀t∈Icc (0:ℝ) T,
      x t≤C₂*E+(C₂*M)*t+C₂*(∫s in 0..t,(((K+s)^3)⁻¹+M)*x s):=by
    intro t ht
    convert! hFeedback.2 t ht using 1
    ring
  have hFirst:=OutgoingVectorIntegralComparison.bound hK0 hC₂0
    (mul_nonneg hC₂0 hE) (mul_nonneg hC₂0 hM) hM hT hXC hIntegral
  have hVector:∀t∈Icc (0:ℝ) T,x t≤Cx*(E+M*t):=by
    intro t ht
    have hMt:M*t≤1:=(mul_le_mul_of_nonneg_left ht.2 hM).trans hSmall
    calc
      x t≤(C₂*E+(C₂*M)*t)*Real.exp (C₂*(1/(2*K^2)+M*t)):=hFirst t ht
      _≤(C₂*E+(C₂*M)*t)*Real.exp (C₂*(1/(2*K^2)+1)):=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl hMt) hC₂0))
          (add_nonneg (mul_nonneg hC₂0 hE) (mul_nonneg (mul_nonneg hC₂0 hM) ht.1))
      _=Cx*(E+M*t):=by dsimp only [Cx];ring
  have hSecond:=OutgoingMidpointBound.bound hK hC hE hM hT hSmall hxI hPos hy hY₀ hDY
  have hMidpoint:∀t∈Icc (0:ℝ) T,y t≤Cy*(E*(1+t)+M*(t+t^2)):=by
    intro t ht
    have hsub:uIcc 0 t⊆uIcc (0:ℝ) T:=by
      simpa only [uIcc_of_le ht.1,uIcc_of_le hT] using Icc_subset_Icc le_rfl ht.2
    have hEI:IntervalIntegrable (fun _:ℝ=>E) volume 0 t:=intervalIntegrable_const
    have hID:IntervalIntegrable (fun s:ℝ=>s) volume 0 t:=continuous_id.intervalIntegrable 0 t
    have hMI:IntervalIntegrable (fun s:ℝ=>M*s) volume 0 t:=hID.const_mul M
    have hPolyI:IntervalIntegrable (fun s:ℝ=>Cx*(E+M*s)) volume 0 t:=
      (hEI.add hMI).const_mul Cx
    have hPrimitive:(∫s in 0..t,x s)≤Cx*(E*t+M*t^2/2):=by
      have hh:=intervalIntegral.integral_mono_on ht.1 (hxI.mono_set hsub) hPolyI
        (fun s hs=>hVector s ⟨hs.1,hs.2.trans ht.2⟩)
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hEI hMI,
        intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id] at hh
      exact hh.trans_eq (by ring)
    have hPoly:E*t+M*t^2/2≤E*(1+t)+M*(t+t^2):=by
      nlinarith only [hE,mul_nonneg hM ht.1,mul_nonneg hM (sq_nonneg t)]
    calc
      y t≤C₁*(E*(1+t)+(∫s in 0..t,x s)+M*(t+t^2)):=hSecond.2.2 t ht
      _≤C₁*(E*(1+t)+Cx*(E*t+M*t^2/2)+M*(t+t^2)):=by gcongr
      _≤C₁*(E*(1+t)+Cx*(E*(1+t)+M*(t+t^2))+M*(t+t^2)):=by gcongr
      _=Cy*(E*(1+t)+M*(t+t^2)):=by dsimp only [Cy];ring
  refine ⟨hCx.trans (le_add_of_nonneg_right hCy),?_⟩
  intro t ht
  constructor
  · exact (hVector t ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCy)
      (add_nonneg hE (mul_nonneg hM ht.1)))
  · exact (hMidpoint t ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCx0)
      (add_nonneg (mul_nonneg hE (by linarith only [ht.1]))
        (mul_nonneg hM (add_nonneg ht.1 (sq_nonneg t)))))

end EulerLean.OutgoingCoupledGrowth

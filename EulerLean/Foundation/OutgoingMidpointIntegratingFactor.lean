import EulerLean.Foundation.SublinearMomentGronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating factor for the outgoing midpoint comparison

Source PDF42, the second row of(5.6) in the proof of(5.7). Actual AC
and actual AE derivative control suffice; no pointwise derivative of an
arbitrary L1 forcing is used. Genuine L1 of BOTH forcing and cost is
established before the existing kernel-verified integrating factor is
applied. The forcing primitive remains outside the exponential.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.OutgoingMidpointIntegratingFactor
open Set Filter MeasureTheory
open scoped Topology

theorem bound {x y:ℝ→ℝ} {K C E M T:ℝ}
    (hK:0<K) (hC:0≤C) (hE:0≤E) (hM:0≤M) (hT:0≤T)
    (hx:IntervalIntegrable x volume 0 T)
    (hpos:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤x t)
    (hy:AbsolutelyContinuousOnInterval y 0 T)
    (hd:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      deriv y t≤C*(x t+E+M*(K+t))+C*(((K+t)^3)⁻¹+M)*y t) :
    IntervalIntegrable (fun t=>C*(x t+E+M*(K+t))) volume 0 T ∧
    IntervalIntegrable (fun t=>C*(((K+t)^3)⁻¹+M)) volume 0 T ∧
    ∀t∈Icc (0:ℝ) T,
      y t≤(y 0+C*((∫s in 0..t,x s)+E*t+M*(K*t+t^2/2)))*
        Real.exp (C*((∫s in 0..t,((K+s)^3)⁻¹)+M*t)) := by
  let f:ℝ→ℝ:=fun t=>C*(x t+E+M*(K+t))
  let g:ℝ→ℝ:=fun t=>C*(((K+t)^3)⁻¹+M)
  have hPositive (t:ℝ) (ht:t∈Icc (0:ℝ) T):0<K+t:=by linarith only [hK,ht.1]
  have hWC:ContinuousOn (fun t:ℝ=>((K+t)^3)⁻¹) (Icc (0:ℝ) T):=
    ((continuousOn_const.add continuousOn_id).pow 3).inv₀
      (fun t ht=>pow_ne_zero 3 (hPositive t ht).ne')
  have hfI:IntervalIntegrable f volume 0 T:=
    ((hx.add intervalIntegrable_const).add
      (((continuous_const.add continuous_id).const_mul M).intervalIntegrable 0 T)).const_mul C
  have hgI:IntervalIntegrable g volume 0 T:=
    ((hWC.add continuousOn_const).const_mul C).intervalIntegrable_of_Icc hT
  have hf0:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤f t:=by
    filter_upwards [hpos,ae_restrict_mem measurableSet_Icc] with t hxt ht
    exact mul_nonneg hC (add_nonneg (add_nonneg hxt hE) (mul_nonneg hM (hPositive t ht).le))
  have hg0:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤g t:=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg hC (add_nonneg (inv_nonneg.mpr (pow_nonneg (hPositive t ht).le 3)) hM)
  have hyD:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),HasDerivAt y (deriv y t) t:=by
    filter_upwards [hy.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t hyt ht
    exact (hyt (by simpa only [uIcc_of_le hT] using Ioo_subset_Icc_self ht)).hasDerivAt
  have hlin:=SublinearMomentGronwall.linear_bound hT hy hyD
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hfI)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hgI) hf0 hg0 hd
  refine ⟨hfI,hgI,?_⟩
  intro t ht
  have hsub:uIcc 0 t⊆uIcc (0:ℝ) T:=by
    simpa only [uIcc_of_le ht.1,uIcc_of_le hT] using Icc_subset_Icc le_rfl ht.2
  have hxt:=hx.mono_set hsub
  have hwt:IntervalIntegrable (fun s:ℝ=>((K+s)^3)⁻¹) volume 0 t:=
    (hWC.intervalIntegrable_of_Icc hT).mono_set hsub
  have hEI:IntervalIntegrable (fun _:ℝ=>E) volume 0 t:=intervalIntegrable_const
  have hKI:IntervalIntegrable (fun _:ℝ=>K) volume 0 t:=intervalIntegrable_const
  have hID:IntervalIntegrable (fun s:ℝ=>s) volume 0 t:=continuous_id.intervalIntegrable 0 t
  have hMI:IntervalIntegrable (fun s:ℝ=>M*(K+s)) volume 0 t:=
    (show Continuous (fun s:ℝ=>M*(K+s)) from by fun_prop).intervalIntegrable 0 t
  have hfEq:(∫s in 0..t,f s)=C*((∫s in 0..t,x s)+E*t+M*(K*t+t^2/2)):=by
    dsimp only [f]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hxt.add hEI) hMI,
      intervalIntegral.integral_add hxt hEI,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hKI hID,
      intervalIntegral.integral_const,intervalIntegral.integral_const,integral_id]
    ring
  have hgEq:(∫s in 0..t,g s)=C*((∫s in 0..t,((K+s)^3)⁻¹)+M*t):=by
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hwt intervalIntegrable_const,
      intervalIntegral.integral_const]
    ring
  simpa only [hfEq,hgEq] using hlin t ht

end EulerLean.OutgoingMidpointIntegratingFactor

import EulerLean.Foundation.IntegratedGronwall
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The outgoing coupled comparison's triangular feedback estimate

Source PDF42, the nested integral in the proof of(5.7). For any genuinely
interval-integrable nonnegative x, the actual primitive X(u)=integral0^u x
is AC. BOTH weighted finite integrals are proved integrable before primary
AC integration by parts with phi(u)=1/[3(K+u)^3]. Its genuine derivative
is -(K+u)^-4, and the nonnegative terminal term yields exactly
integral D^-4 X <=(1/3)*integral D^-3 x.

This is the same finite triangular feedback estimate; integration by
parts proves the Fubini inequality directly from primary AC FTC. No
nested-integral law, pointwise primitive derivative, Gronwall estimate,
trajectory or PDE is assumed. T=0 is included. The full forced outgoing
comparison and its actual PDE application remain separate obligations.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.OutgoingTriangularFeedback
open Set Filter MeasureTheory
open scoped Topology

theorem bound {x:ℝ→ℝ} {K T:ℝ} (hK:0<K) (hT:0≤T)
    (hx:IntervalIntegrable x volume 0 T)
    (hpos:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤x t) :
    IntervalIntegrable (fun u=>((K+u)^4)⁻¹*(∫v in 0..u,x v)) volume 0 T ∧
      IntervalIntegrable (fun v=>((K+v)^3)⁻¹*x v) volume 0 T ∧
      (∫u in 0..T,((K+u)^4)⁻¹*(∫v in 0..u,x v))≤
        (1/3:ℝ)*(∫v in 0..T,((K+v)^3)⁻¹*x v) := by
  let X:ℝ→ℝ:=fun t=>∫v in 0..t,x v
  let φ:ℝ→ℝ:=fun t=>(1/3:ℝ)/(K+t)^3
  let w:ℕ→ℝ→ℝ:=fun n t=>((K+t)^n)⁻¹
  have hPositive (t:ℝ) (ht:t∈Icc (0:ℝ) T):0<K+t:=by linarith only [hK,ht.1]
  have hWC (n:ℕ):ContinuousOn (w n) (Icc (0:ℝ) T):=
    (continuousOn_const.add continuousOn_id).pow n |>.inv₀ (fun t ht=>pow_ne_zero n (hPositive t ht).ne')
  have hφC1:ContDiffOn ℝ 1 φ (Icc (0:ℝ) T):=
    contDiffOn_const.div ((contDiffOn_const.add contDiffOn_id).pow 3)
      (fun t ht=>pow_ne_zero 3 (hPositive t ht).ne')
  have hφAC:AbsolutelyContinuousOnInterval φ 0 T:=
    (show ContDiffOn ℝ 1 φ (uIcc 0 T) by simpa only [uIcc_of_le hT] using hφC1).absolutelyContinuousOnInterval
  have hXAC:AbsolutelyContinuousOnInterval X 0 T:=
    hx.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hXC:ContinuousOn X (Icc 0 T):=by simpa only [uIcc_of_le hT] using hXAC.continuousOn
  have hWI:IntervalIntegrable (fun t=>w 4 t*X t) volume 0 T:=
    ((hWC 4).mul hXC).intervalIntegrable_of_Icc hT
  have hXI:IntervalIntegrable (fun t=>w 3 t*x t) volume 0 T:=
    hx.continuousOn_mul (by simpa only [uIcc_of_le hT] using hWC 3)
  have hφD (t:ℝ) (ht:t∈Icc (0:ℝ) T):HasDerivAt φ (-w 4 t) t := by
    have hd:=((((hasDerivAt_id t).const_add K).pow 3).inv
      (pow_ne_zero 3 (hPositive t ht).ne')).const_mul (1/3:ℝ)
    convert! hd using 1
    dsimp only [w,Pi.pow_apply,id_eq]
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,mul_one]
    field_simp [(hPositive t ht).ne']
  have hXderiv:deriv X=ᵐ[(volume:Measure ℝ).restrict (Icc 0 T)] x := by
    have hh:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),deriv X t=x t:=
      (IntegratedGronwall.ae_hasDerivAt_primitive hT hx).mono (fun t ht=>ht.deriv)
    have hMeasure:(volume:Measure ℝ).restrict (Ioo 0 T)=volume.restrict (Icc 0 T):=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    rwa [hMeasure] at hh
  have hLeft:(∫t in 0..T,φ t*deriv X t)=(1/3:ℝ)*(∫t in 0..T,w 3 t*x t) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hT]
    filter_upwards [hXderiv.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))] with t ht
    rw [ht]
    dsimp only [φ,w]
    ring
  have hRight:(∫t in 0..T,deriv φ t*X t)=-(∫t in 0..T,w 4 t*X t) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht':t∈Icc (0:ℝ) T:=by simpa only [uIcc_of_le hT] using ht
    change deriv φ t*X t= -(w 4 t*X t)
    rw [(hφD t ht').deriv]
    ring
  have hParts:=hφAC.integral_mul_deriv_eq_deriv_mul hXAC
  rw [hLeft,hRight,show X 0=0 by simp only [X,intervalIntegral.integral_same],mul_zero,sub_zero,
    sub_neg_eq_add] at hParts
  have hXT:0≤X T:=intervalIntegral.integral_nonneg_of_ae_restrict hT hpos
  have hφT:0≤φ T:=div_nonneg (by norm_num) (pow_nonneg (hPositive T ⟨hT,le_rfl⟩).le 3)
  refine ⟨hWI,hXI,?_⟩
  change (∫u in 0..T,w 4 u*X u)≤(1/3:ℝ)*(∫v in 0..T,w 3 v*x v)
  linarith only [hParts,mul_nonneg hφT hXT]

end EulerLean.OutgoingTriangularFeedback

import EulerLean.Foundation.SublinearMomentGronwall

/-!
# Continuous integral Gronwall with integrable forcing

A genuine continuous integral subsolution is bounded without assuming its
absolute continuity or a derivative of a norm. The integrable right-hand
side constructs an actual AC primitive; the primary FTC and the proved
integrating-factor estimate then give the bound. This is generic scalar
calculus, not an asserted material difference-energy law.
-/

noncomputable section
namespace EulerLean.ContinuousIntegratedGronwall
open Set Filter MeasureTheory
open scoped Topology

/-- An integral inequality with separately integrable nonnegative forcing
gives the conservative Gronwall bound, including both endpoints and T=0. -/
theorem bound {D f:ℝ→ℝ} {T c:ℝ} (hT:0≤T) (hc:0≤c)
    (hD:ContinuousOn D (Icc 0 T)) (hf:IntervalIntegrable f volume 0 T)
    (hf0:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤f t)
    (hIntegral:∀t∈Icc (0:ℝ) T,D t≤D 0+∫s in 0..t,c*D s+f s):
    ∀t∈Icc (0:ℝ) T,D t≤(D 0+∫s in 0..t,f s)*Real.exp (c*t) := by
  have hDI:IntervalIntegrable D volume 0 T:=hD.intervalIntegrable_of_Icc hT
  have hPI:IntervalIntegrable (fun t=>c*D t+f t) volume 0 T:=
    (hDI.const_mul c).add hf
  let P:ℝ→ℝ:=fun t=>D 0+∫s in 0..t,c*D s+f s
  have hPrim:AbsolutelyContinuousOnInterval (fun t=>∫s in 0..t,c*D s+f s) 0 T:=
    hPI.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hConst:AbsolutelyContinuousOnInterval (fun _:ℝ=>D 0) 0 T:=
    (contDiff_const:ContDiff ℝ 1 (fun _:ℝ=>D 0)).contDiffOn.absolutelyContinuousOnInterval
  have hPAC:AbsolutelyContinuousOnInterval P 0 T:=hConst.fun_add hPrim
  have hJets:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),HasDerivAt P (c*D t+f t) t:=by
    filter_upwards [IntegratedGronwall.ae_hasDerivAt_primitive hT hPI] with t ht
    simpa only [P] using ht.const_add (D 0)
  have hBound:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      c*D t+f t≤f t+c*P t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hle:D t≤P t:=hIntegral t (Ioo_subset_Icc_self ht)
    have hh:=mul_le_mul_of_nonneg_left hle hc
    linarith only [hh]
  have hfI:Integrable f ((volume:Measure ℝ).restrict (Icc 0 T)):=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hf
  have hcI:Integrable (fun _:ℝ=>c) ((volume:Measure ℝ).restrict (Icc 0 T)):=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp intervalIntegrable_const
  have hResult:=SublinearMomentGronwall.linear_bound hT hPAC hJets hfI hcI hf0
    (Eventually.of_forall (fun _=>hc)) hBound
  have hP0:P 0=D 0:=by simp only [P,intervalIntegral.integral_same,add_zero]
  intro t ht
  have hh:=hResult t ht
  rw [hP0,intervalIntegral.integral_const] at hh
  simp only [sub_zero,smul_eq_mul] at hh
  exact (hIntegral t ht).trans (hh.trans_eq (by rw [mul_comm t c]))

end EulerLean.ContinuousIntegratedGronwall

import EulerLean.Foundation.CurrentWeightedDifferenceIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Original exponential weight and the full-age quadratic impulse cost

Printed58, weighted impulse part of (5.22). ONE constant precedes all
stopped intervals, effective rates, clock ratios and inherited ages.
The actual weight is exp(-integral0s a). Its exponential bound follows
from the honest effective-rate lower stop, not a new weight premise.
This scalar cost does not discharge the physical impulse/pole/phase
or same-selected-stage guards of the Euler application.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.FullAgeQuadraticWeightedCostHelper
open Set Filter MeasureTheory
open scoped Topology
open CurrentWeightedDifferenceIntegral

private theorem kernel_integrable {l:ℝ} (hl:0<l) :
    IntegrableOn (fun s:ℝ=>Real.exp (-l*s)*(1+s)^2) (Ioi 0) := by
  have h0:IntegrableOn (fun s:ℝ=>Real.exp (-l*s)) (Ioi 0):=
    integrableOn_exp_mul_Ioi (by linarith : -l<0) 0
  have h1:IntegrableOn (fun s:ℝ=>s*Real.exp (-l*s)) (Ioi 0):=by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s:=1) (p:=1) (b:=l) (by norm_num) (by norm_num) hl
  have h2:IntegrableOn (fun s:ℝ=>s^2*Real.exp (-l*s)) (Ioi 0):=by
    simpa only [Real.rpow_one,Real.rpow_two] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s:=2) (p:=1) (b:=l) (by norm_num) (by norm_num) hl
  apply ((h0.add (h1.const_mul 2)).add h2).congr
  filter_upwards [] with s
  simp only [Pi.add_apply]
  ring

theorem bounds {lambda:ℝ} (hlambda:0<lambda) :
    ∃C>0,∀ {S s0 r:ℝ} (_hS:0≤S) (_hs0:0≤s0) (_hr:0≤r) (_hr1:r≤1)
      (a:ℝ→ℝ)
      (_hA:Integrable a ((volume:Measure ℝ).restrict (Icc 0 S)))
      (_hLower:∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lambda/2≤a t),
      ContinuousOn (weight a) (Icc (0:ℝ) S) ∧
      (∀t∈Icc (0:ℝ) S,weight a t≤Real.exp (-(lambda/2)*t)) ∧
      Integrable (fun t=>weight a t*(r*(s0+t)+(s0+t)^2))
        ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      (∫t in 0..S,weight a t*(r*(s0+t)+(s0+t)^2))≤C*(1+s0)^2 := by
  let l:=lambda/2
  let kernel:=fun t:ℝ=>Real.exp (-l*t)*(1+t)^2
  let J:=∫t in Ioi (0:ℝ),kernel t
  let C:=2*|J|+1
  have hl:0<l:=half_pos hlambda
  have hKernel:IntegrableOn kernel (Ioi 0):=kernel_integrable hl
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro S s0 r hS hs0 hr hr1 a hA hLower
  have hAI:IntervalIntegrable a volume 0 S:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hA
  have hAC:AbsolutelyContinuousOnInterval (fun t=>∫v in 0..t,a v) 0 S:=
    hAI.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hwC:ContinuousOn (weight a) (Icc (0:ℝ) S):=
    (hAC.continuousOn.mono Icc_subset_uIcc).neg.rexp
  have hLowerC:∀ᵐ t ∂((volume:Measure ℝ).restrict (Icc 0 S)),l≤a t:=by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hLower
  have hw (t:ℝ) (ht:t∈Icc (0:ℝ) S):weight a t≤Real.exp (-l*t):=by
    have hIt:IntervalIntegrable a volume 0 t:=hAI.mono_set (by
      rw [uIcc_of_le ht.1,uIcc_of_le hS]
      exact Icc_subset_Icc le_rfl ht.2)
    have hLow:∀ᵐ v ∂((volume:Measure ℝ).restrict (Icc 0 t)),l≤a v:=
      hLowerC.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))
    have hh:=intervalIntegral.integral_mono_ae_restrict ht.1 intervalIntegrable_const hIt hLow
    simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hh
    exact Real.exp_le_exp.mpr (by
      change -(∫v in 0..t,a v)≤-(lambda/2)*t
      nlinarith only [hh])
  have hp (t:ℝ) (ht:0≤t):r*(s0+t)+(s0+t)^2≤2*(1+s0)^2*(1+t)^2:=by
    let x:ℝ:=(1+s0)*(1+t)
    have hx:1≤x:=by dsimp only [x];nlinarith [mul_nonneg hs0 ht]
    have hxt:s0+t≤x:=by dsimp only [x];nlinarith [mul_nonneg hs0 ht]
    have hfirst:r*(s0+t)≤x:=
      (mul_le_mul_of_nonneg_right hr1 (add_nonneg hs0 ht)).trans (by simpa only [one_mul] using hxt)
    have hsquare:(s0+t)^2≤x^2:=sq_le_sq₀ (add_nonneg hs0 ht) (by linarith) |>.mpr hxt
    calc
      _≤x+x^2:=add_le_add hfirst hsquare
      _≤2*x^2:=by nlinarith
      _=2*(1+s0)^2*(1+t)^2:=by dsimp only [x];ring
  have hPoly:Continuous (fun t:ℝ=>r*(s0+t)+(s0+t)^2):=by fun_prop
  have hFI:Integrable (fun t=>weight a t*(r*(s0+t)+(s0+t)^2))
      ((volume:Measure ℝ).restrict (Icc 0 S)):=
    (hwC.mul hPoly.continuousOn).integrableOn_compact isCompact_Icc
  have hKI:IntervalIntegrable kernel volume 0 S:=
    (by fun_prop : Continuous kernel).intervalIntegrable _ _
  have hMajor (t:ℝ) (ht:t∈Icc (0:ℝ) S):
      weight a t*(r*(s0+t)+(s0+t)^2)≤(2*(1+s0)^2)*kernel t:=by
    calc
      _≤Real.exp (-l*t)*(r*(s0+t)+(s0+t)^2):=
        mul_le_mul_of_nonneg_right (hw t ht)
          (add_nonneg (mul_nonneg hr (add_nonneg hs0 ht.1)) (sq_nonneg _))
      _≤Real.exp (-l*t)*(2*(1+s0)^2*(1+t)^2):=
        mul_le_mul_of_nonneg_left (hp t ht.1) (Real.exp_pos _).le
      _=_:=by dsimp only [kernel];ring
  have hInterval:=intervalIntegral.integral_mono_on hS
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hFI)
    (hKI.const_mul (2*(1+s0)^2)) hMajor
  have hSubset:Ioc (0:ℝ) S⊆Ioi 0:=fun _ ht=>ht.1
  have hJ:(∫t in 0..S,kernel t)≤J:=by
    rw [intervalIntegral.integral_of_le hS]
    exact setIntegral_mono_set hKernel (by filter_upwards [] with t;dsimp only [kernel];positivity)
      (Eventually.of_forall hSubset)
  refine ⟨hwC,hw,hFI,?_⟩
  calc
    _≤∫t in 0..S,(2*(1+s0)^2)*kernel t:=hInterval
    _=(2*(1+s0)^2)*(∫t in 0..S,kernel t):=intervalIntegral.integral_const_mul _ _
    _≤(2*(1+s0)^2)*J:=mul_le_mul_of_nonneg_left hJ (by positivity)
    _≤C*(1+s0)^2:=by
      have hj:J≤|J|:=le_abs_self J
      dsimp only [C]
      nlinarith [sq_nonneg (1+s0),mul_nonneg (sq_nonneg (1+s0)) (sub_nonneg.mpr hj)]

end EulerLean.FullAgeQuadraticWeightedCostHelper

import EulerLean.Foundation.IntegratedGronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Current weighted difference cost after entrance

Source PDF pp.34--35,(4.9). The ORIGINAL weight is exp(-integral0s a).
Actual a L1 precedes prefix additivity and the genuine backward exponential
bound with lambdaMinus=lambda/2. CURRENT provisional weighted lower/upper
constants cw/2 and2*CW give exactly4*CW/cw. Actual Delta continuity gives
genuine temporal L1 BEFORE integration against the terminal exponential.

Only the CURRENT terminal Delta(S)<=hStar is used. No future crossing,
weighted improvement, source/PDE law or leading forcing is proved here.
The entrance2*hStar*sEnt and preactivation costs remain separate.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.CurrentWeightedDifferenceIntegral
open Set Filter MeasureTheory
open scoped Topology

def weight (a:ℝ→ℝ) (s:ℝ) : ℝ := Real.exp (-(∫ t in 0..s,a t))

private theorem exponential_integral_le {l ent S:ℝ} (hl:0<l) :
    (∫ v in ent..S,Real.exp (-l*(S-v)))≤1/l := by
  have hI : IntervalIntegrable (fun v=>Real.exp (-l*(S-v))) volume ent S:=
    (by fun_prop : Continuous (fun v:ℝ=>Real.exp (-l*(S-v)))).intervalIntegrable _ _
  have hD (v:ℝ) : HasDerivAt (fun z=>Real.exp (-l*(S-z))/l) (Real.exp (-l*(S-v))) v:=by
    have hg : HasDerivAt (fun z:ℝ=>-l*(S-z)) l v:=by
      simpa only [neg_mul,mul_neg,mul_one,neg_neg,id_eq] using! ((hasDerivAt_id v).const_sub S).const_mul (-l)
    simpa only [mul_div_cancel_right₀ _ hl.ne'] using hg.exp.div_const l
  have hh:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _=>hD v) hI
  rw [hh]
  simp only [sub_self,mul_zero,Real.exp_zero]
  exact sub_le_self _ (div_nonneg (Real.exp_pos _).le hl.le)

/-- Genuine current weighted bounds imply the exact after-entrance source cost. -/
theorem bounds {a Δ:ℝ→ℝ} {ent S lambda cw CW ε hStar:ℝ}
    (hEnt:0≤ent) (hEnd:ent≤S) (hlambda:0<lambda) (hcw:0<cw) (hCW:0<CW) (hε:0<ε)
    (hA:Integrable a ((volume:Measure ℝ).restrict (Icc 0 S)))
    (hLower:∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo ent S)), lambda/2≤a t)
    (hΔ:ContinuousOn Δ (Icc ent S))
    (hWeighted:∀ t∈Icc ent S,(cw/2)*ε≤weight a t*Δ t ∧ weight a t*Δ t≤2*CW*ε)
    (hTerminal:Δ S≤hStar) :
    let lambdaminus:=lambda/2
    ContinuousOn (weight a) (Icc (0:ℝ) S) ∧
      (∀ t∈Icc ent S,0<Δ t) ∧
      (∀ v∈Icc ent S,∀ s∈Icc ent S,v≤s →
        Δ v≤(4*CW/cw)*Real.exp (-lambdaminus*(s-v))*Δ s) ∧
      Integrable (fun t=>|Δ t|) ((volume:Measure ℝ).restrict (Icc ent S)) ∧
      (∫ t in ent..S,|Δ t|)≤4*CW*hStar/(cw*lambdaminus) := by
  dsimp only
  have hS : 0≤S:=hEnt.trans hEnd
  have hl : 0<lambda/2:=half_pos hlambda
  have hAI : IntervalIntegrable a volume 0 S:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hA
  have hAC : AbsolutelyContinuousOnInterval (fun s=>∫ t in 0..s,a t) 0 S:=
    hAI.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hwC : ContinuousOn (weight a) (Icc (0:ℝ) S):=
    (hAC.continuousOn.mono Icc_subset_uIcc).neg.rexp
  have hw (t:ℝ) : 0<weight a t:=Real.exp_pos _
  have hPos (t:ℝ) (ht:t∈Icc ent S) : 0<Δ t:=by
    have hh : 0<weight a t*Δ t:=(mul_pos (half_pos hcw) hε).trans_le (hWeighted t ht).1
    exact (mul_pos_iff_of_pos_left (hw t)).mp hh
  have hRatio : 0≤4*CW/cw:=div_nonneg (mul_nonneg (by norm_num) hCW.le) hcw.le
  have hLowerC : ∀ᵐ t ∂((volume:Measure ℝ).restrict (Icc ent S)),lambda/2≤a t:=by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hLower
  have hBack (v:ℝ) (hv:v∈Icc ent S) (s:ℝ) (hs:s∈Icc ent S) (hvs:v≤s) :
      Δ v≤(4*CW/cw)*Real.exp (-(lambda/2)*(s-v))*Δ s:=by
    have hv0 : 0≤v:=hEnt.trans hv.1
    have hs0 : 0≤s:=hEnt.trans hs.1
    have h0v : IntervalIntegrable a volume 0 v:=hAI.mono_set (by
      rw [uIcc_of_le hv0,uIcc_of_le hS]
      exact Icc_subset_Icc le_rfl hv.2)
    have hvsI : IntervalIntegrable a volume v s:=hAI.mono_set (by
      rw [uIcc_of_le hvs,uIcc_of_le hS]
      exact Icc_subset_Icc hv0 hs.2)
    have hAdd:=intervalIntegral.integral_add_adjacent_intervals h0v hvsI
    have hWeightRatio : weight a s/weight a v=Real.exp (-(∫ t in v..s,a t)):=by
      dsimp only [weight]
      rw [←Real.exp_sub]
      congr 1
      linarith only [hAdd]
    have hIntLower : (lambda/2)*(s-v)≤∫ t in v..s,a t:=by
      have hSub : Icc v s⊆Icc ent S:=Icc_subset_Icc hv.1 hs.2
      have hh:=intervalIntegral.integral_mono_ae_restrict hvs intervalIntegrable_const hvsI
        (hLowerC.filter_mono (ae_mono (Measure.restrict_mono hSub le_rfl)))
      simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hh
    have hExp : weight a s/weight a v≤Real.exp (-(lambda/2)*(s-v)):=by
      rw [hWeightRatio]
      apply Real.exp_le_exp.mpr
      linarith only [hIntLower]
    have hMul : weight a v*Δ v≤(4*CW/cw)*(weight a s*Δ s):=by
      calc
        _ ≤ 2*CW*ε:=(hWeighted v hv).2
        _ = (4*CW/cw)*((cw/2)*ε):=by field_simp;ring
        _ ≤ _:=mul_le_mul_of_nonneg_left (hWeighted s hs).1 hRatio
    calc
      Δ v=(weight a v*Δ v)/weight a v:=by field_simp [(hw v).ne']
      _ ≤ ((4*CW/cw)*(weight a s*Δ s))/weight a v:=div_le_div_of_nonneg_right hMul (hw v).le
      _ = (4*CW/cw)*(weight a s/weight a v)*Δ s:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hRatio) (hPos s hs).le
  have hΔI : Integrable (fun t=>|Δ t|) ((volume:Measure ℝ).restrict (Icc ent S)):=
    hΔ.abs.integrableOn_compact isCompact_Icc
  have hStar0 : 0≤hStar:=(hPos S ⟨hEnd,le_rfl⟩).le.trans hTerminal
  have hKernelI : IntervalIntegrable (fun t=>Real.exp (-(lambda/2)*(S-t))) volume ent S:=
    (by fun_prop : Continuous (fun t:ℝ=>Real.exp (-(lambda/2)*(S-t)))).intervalIntegrable _ _
  have hMajor (t:ℝ) (ht:t∈Icc ent S) : |Δ t|≤(4*CW/cw)*hStar*Real.exp (-(lambda/2)*(S-t)):=by
    rw [abs_of_pos (hPos t ht)]
    calc
      _ ≤ (4*CW/cw)*Real.exp (-(lambda/2)*(S-t))*Δ S:=hBack t ht S ⟨hEnd,le_rfl⟩ ht.2
      _ ≤ (4*CW/cw)*Real.exp (-(lambda/2)*(S-t))*hStar:=
        mul_le_mul_of_nonneg_left hTerminal (mul_nonneg hRatio (Real.exp_pos _).le)
      _ = _:=by ring
  have hCompare:=intervalIntegral.integral_mono_on hEnd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hEnd).mpr hΔI)
    (hKernelI.const_mul ((4*CW/cw)*hStar)) hMajor
  refine ⟨hwC,hPos,hBack,hΔI,?_⟩
  calc
    _ ≤ ∫ t in ent..S,(4*CW/cw)*hStar*Real.exp (-(lambda/2)*(S-t)):=hCompare
    _ = ((4*CW/cw)*hStar)*(∫ t in ent..S,Real.exp (-(lambda/2)*(S-t))):=
      intervalIntegral.integral_const_mul _ _
    _ ≤ ((4*CW/cw)*hStar)*(1/(lambda/2)):=mul_le_mul_of_nonneg_left
      (exponential_integral_le hl) (mul_nonneg hRatio hStar0)
    _ = _:=by ring

end EulerLean.CurrentWeightedDifferenceIntegral

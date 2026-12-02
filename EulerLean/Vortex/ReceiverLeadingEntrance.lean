import EulerLean.Vortex.ReceiverPositiveBand

/-!
# A leading entrance fixed before all outgoing orbits and concentration data

Printed18--20,34--35,38,59. The literal signed leading strain has a genuine
finite weighted primitive. Its COMMON exponential-polynomial envelope
fixes one positive entrance and one phase band before K, any orbit or
technical concentration constant. This is the isolated leading term;
actual variable-weight comparison and Euler crossings remain separate.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.ReceiverLeadingEntrance
open Set Filter MeasureTheory SignedCoefficient
open scoped Topology

/-- Exact finite FTC with the manuscript's phase and rotation signs. -/
theorem finite_integral (ψ s:ℝ):
    (∫t in 0..s,Real.exp (-lambda*t)*leadingForcing ψ t)=H ψ+weightedPrimitive ψ s:=by
  have hc:Continuous (fun t:ℝ=>Real.exp (-lambda*t)*leadingForcing ψ t):=by
    unfold leadingForcing
    fun_prop
  have hh:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_:t∈uIcc (0:ℝ) s)=>hasDerivAt_weightedPrimitive ψ t) (hc.intervalIntegrable 0 s)
  simpa only [weightedPrimitive_zero,sub_neg_eq_add,add_comm] using hh

/-- The exact trigonometric coefficient has a phase-independent upper bound. -/
theorem abs_H_le (ψ:ℝ):|H ψ|≤2*(Real.sqrt 2+1):=by
  unfold H
  rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num:(0:ℝ)≤2)
  calc
    _≤|Real.sqrt 2*Real.cos (2*ψ)|+|Real.sin (2*ψ)|:=abs_add_le _ _
    _=Real.sqrt 2*|Real.cos (2*ψ)|+|Real.sin (2*ψ)|:=by
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    _≤Real.sqrt 2+1:=by
      simpa only [mul_one] using add_le_add
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2*ψ)) (Real.sqrt_nonneg 2))
        (Real.abs_sin_le_one (2*ψ))

/-- One leading entrance and positive phase band, with no orbit/scale input. -/
theorem exists_universal_entrance:
    ∃δ>0,∃sEnt>0,
      (∀ψ∈Icc (-δ) δ,1≤H ψ) ∧
      ∀ψ∈Icc (-δ) δ,∀s:ℝ,sEnt≤s→
        IntervalIntegrable (fun t=>Real.exp (-lambda*t)*leadingForcing ψ t) volume 0 s ∧
        |(∫t in 0..s,Real.exp (-lambda*t)*leadingForcing ψ t)-H ψ|≤1/32 ∧
        (31/32:ℝ)≤(∫t in 0..s,Real.exp (-lambda*t)*leadingForcing ψ t) ∧
        (∫t in 0..s,Real.exp (-lambda*t)*leadingForcing ψ t)≤2*(Real.sqrt 2+1)+1/32:=by
  have ht:Tendsto (fun s:ℝ=>s*Real.exp (-lambda*s)) atTop (𝓝 0):=by
    simpa only [Real.rpow_one] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 lambda lambda_pos
  have he:Tendsto (fun s:ℝ=>Real.exp (-lambda*s)) atTop (𝓝 0):=by
    simpa only [Real.rpow_zero,one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 lambda lambda_pos
  have hmajor:Tendsto (fun s:ℝ=>Real.exp (-lambda*s)*(12*s+2*Real.sqrt 2+2))
      atTop (𝓝 0):=by
    have hh:=(ht.const_mul 12).add (he.const_mul (2*Real.sqrt 2+2))
    simp only [mul_zero,add_zero] at hh
    apply hh.congr'
    filter_upwards [] with s
    ring
  obtain ⟨S,hS⟩:=eventually_atTop.mp
    (hmajor.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/32)))
  obtain ⟨δ,hδ,hBand⟩:=ReceiverPositiveBand.exists_closed_phase_band
  refine ⟨δ,hδ,max 1 S,lt_of_lt_of_le (by norm_num) (le_max_left _ _),hBand,?_⟩
  intro ψ hψ s hs
  have hs0:0≤s:=(by norm_num:(0:ℝ)≤1).trans ((le_max_left _ _).trans hs)
  have hTail:|weightedPrimitive ψ s|≤1/32:=by
    exact (norm_weightedPrimitive_le ψ s hs0).trans
      (hS s ((le_max_right _ _).trans hs)).le
  have hc:Continuous (fun t:ℝ=>Real.exp (-lambda*t)*leadingForcing ψ t):=by
    unfold leadingForcing
    fun_prop
  refine ⟨(hc.intervalIntegrable 0 s),?_,?_,?_⟩
  · simpa only [finite_integral,add_sub_cancel_left] using hTail
  · rw [finite_integral]
    linarith only [hBand ψ hψ,(abs_le.mp hTail).1]
  · rw [finite_integral]
    linarith only [(le_abs_self (H ψ)).trans (abs_H_le ψ),(abs_le.mp hTail).2]

end EulerLean.Vortex.ReceiverLeadingEntrance

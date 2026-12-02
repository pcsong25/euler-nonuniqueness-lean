import EulerLean.Patch.SourceCompanionNormWindow

/-! Domination of actual total coefficients by companion and remote rows. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourcePairTotalCostBounds
open Set Filter MeasureTheory Euler SourceExteriorNormRegularity
open scoped ENNReal Topology

private theorem integrable_dominated {a z:ℝ} {f g:ℝ→ℝ}
    (hc:ContinuousOn f (Ioo a z)) (hg:IntegrableOn g (Icc a z))
    (h0:∀t,0≤f t) (hfg:∀t∈Ioo a z,f t≤g t):IntegrableOn f (Icc a z):=by
  have hm:AEStronglyMeasurable f ((volume:Measure ℝ).restrict (Icc a z)):=by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hc.aestronglyMeasurable measurableSet_Ioo
  apply hg.mono' hm
  have hh:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo a z)),‖f t‖≤g t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [Real.norm_of_nonneg (h0 t)] using hfg t ht
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh

/-- No integral bound is a premise. The true local C1 field, original
curves and pointwise companion/remote bounds give closed-time L1 first,
including the squared-Hessian cross term. The first coefficient includes
the supplied actual cross quotient c, rather than just the gradient norm. -/
theorem physical_costs {Γ d τ a S K c ap m R AR BR HR:ℝ}
    (hΓ:0<Γ) (hd:0<d) (hτ:τ=d^2/Γ) (hS:0≤S) (hK:0<K) (hc:0<c) (hap:0<ap) (hm:0≤m)
    (hAR:0≤AR) (hBR:0≤BR) (hHR:0≤HR)
    (ell:ℝ→ℝ) (hEll:ContinuousOn ell (Icc a (a+τ*S)))
    (hCone:∀t∈Icc a (a+τ*S),c*(K*d+(Γ/d)*(t-a))≤ell t)
    (b v:Fin 2→ℝ→Plane) (hb:∀i,ContinuousOn (b i) (Ioo a (a+τ*S)))
    (hv:∀i,ContinuousOn (v i) (Ioo a (a+τ*S)))
    (G:ℝ×Plane→Plane→L[ℝ]Plane) {D:Set (ℝ×Plane)} (hD:IsOpen D) (hG:ContDiffOn ℝ 1 G D)
    (hTube:∀t∈Ioo a (a+τ*S),∀j x,x∈Metric.closedBall (b j t) R→(t,x)∈D)
    (cross:ℝ→ℝ) (hcross:ContinuousOn cross (Ioo a (a+τ*S)))
    (hcrossCap:∀t∈Ioo a (a+τ*S),cross t≤320*Γ*d/(ell t)^3+AR)
    (hPoint:∀t∈Ioo a (a+τ*S),∀i j x,x∈Metric.closedBall (b j t) R→
      ‖G (t,x)‖≤320*Γ*d/(ell t)^3+AR ∧
      ‖fderiv ℝ G (t,x) (1,v i t)‖≤1536*Γ^2/(ell t)^4+(6144/ap)*Γ*(Γ/d)/(ell t)^3+16384*m*Γ/(ell t)^2+BR ∧
      ‖fderiv ℝ (fun y=>G (t,y)) x‖≤3840*Γ*d/(ell t)^4+HR):
    let A:=fun t=>max (SourceCompanionNormWindow.spatial R b G t) (cross t)
    let M:=SourceCompanionNormWindow.material R b v G
    let J:=SourceCompanionNormWindow.hessian R b G
    IntervalIntegrable A volume a (a+τ*S) ∧ IntervalIntegrable M volume a (a+τ*S) ∧
    IntervalIntegrable J volume a (a+τ*S) ∧ IntervalIntegrable (fun t=>(J t)^2) volume a (a+τ*S) ∧
    (∫t in a..a+τ*S,A t)≤160/(c^3*K^2)+AR*(τ*S) ∧
    τ*(∫t in a..a+τ*S,M t)≤512/(c^4*K^3)+3072/(ap*c^3*K^2)+16384*(τ*m)/(c^2*K)+τ*BR*(τ*S) ∧
    d*(∫t in a..a+τ*S,J t)≤1280/(c^4*K^3)+d*HR*(τ*S) ∧
    τ*d^2*(∫t in a..a+τ*S,(J t)^2)≤2*(14745600/(7*c^8*K^7))+2*τ*d^2*HR^2*(τ*S):=by
  have htau:0<τ:=by rw [hτ];positivity
  have he:a≤a+τ*S:=by linarith only [mul_nonneg htau.le hS]
  have hEnv:=SourceSharpCompanionCosts.physical_costs hΓ hd hτ hS hK hc hap hm ell hEll hCone
  dsimp only at hEnv ⊢
  let eA:=fun t=>320*Γ*d/(ell t)^3
  let eM:=fun t=>1536*Γ^2/(ell t)^4+(6144/ap)*Γ*(Γ/d)/(ell t)^3+16384*m*Γ/(ell t)^2
  let eJ:=fun t=>3840*Γ*d/(ell t)^4
  let A:=fun t=>max (SourceCompanionNormWindow.spatial R b G t) (cross t)
  let M:=SourceCompanionNormWindow.material R b v G
  let J:=SourceCompanionNormWindow.hessian R b G
  have hPos (t:ℝ) (ht:t∈Ioo a (a+τ*S)):0<ell t:=by
    apply lt_of_lt_of_le _ (hCone t (Ioo_subset_Icc_self ht))
    exact mul_pos hc (add_pos_of_pos_of_nonneg (mul_pos hK hd)
      (mul_nonneg (div_nonneg hΓ.le hd.le) (sub_nonneg.mpr ht.1.le)))
  have hBounds (t:ℝ) (ht:t∈Ioo a (a+τ*S)):
      A t≤eA t+AR ∧ M t≤eM t+BR ∧ J t≤eJ t+HR:=by
    have hx (j:Fin 2) (y:Plane) (hy:y∈Metric.closedBall (0:Plane) R):b j t+y∈Metric.closedBall (b j t) R:=by
      simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hy
    have hAp:0≤eA t+AR:=by have hh:=hPos t ht;dsimp only [eA];positivity
    have hMp:0≤eM t+BR:=by have hh:=hPos t ht;dsimp only [eM];positivity
    have hJp:0≤eJ t+HR:=by dsimp only [eJ];positivity
    exact ⟨max_le (SourceExteriorSourceNorms.coefficient_le hAp (fun j y hy=>(hPoint t ht 0 j _ (hx j y hy)).1)) (hcrossCap t ht),
      SourceExteriorSourceNorms.coefficient_le hMp (fun ij y hy=>(hPoint t ht ij.1 ij.2 _ (hx ij.2 y hy)).2.1),
      SourceExteriorSourceNorms.coefficient_le hJp (fun j y hy=>(hPoint t ht 0 j _ (hx j y hy)).2.2)⟩
  have hCont:=SourceCompanionNormWindow.continuous_norms hb hv hD hG hTube
  have hA0 (t:ℝ):0≤A t:=(SourceExteriorNormRegularity.coefficient_nonneg _ _ _ _).trans (le_max_left _ _)
  have hM0 (t:ℝ):0≤M t:=SourceExteriorNormRegularity.coefficient_nonneg _ _ _ _
  have hJ0 (t:ℝ):0≤J t:=SourceExteriorNormRegularity.coefficient_nonneg _ _ _ _
  have hAiE:IntervalIntegrable (fun t=>eA t+AR) volume a (a+τ*S):=hEnv.1.add intervalIntegrable_const
  have hMiE:IntervalIntegrable (fun t=>eM t+BR) volume a (a+τ*S):=hEnv.2.1.add intervalIntegrable_const
  have hJiE:IntervalIntegrable (fun t=>eJ t+HR) volume a (a+τ*S):=hEnv.2.2.1.add intervalIntegrable_const
  have hSqE:IntervalIntegrable (fun t=>2*(eJ t)^2+2*HR^2) volume a (a+τ*S):=
    (hEnv.2.2.2.1.const_mul 2).add intervalIntegrable_const
  have hSq (t:ℝ) (ht:t∈Ioo a (a+τ*S)):(J t)^2≤2*(eJ t)^2+2*HR^2:=by
    have hh:=hBounds t ht
    have hj:0≤eJ t:=by dsimp only [eJ];positivity
    nlinarith only [sq_nonneg (eJ t-HR),pow_le_pow_left₀ (hJ0 t) hh.2.2 2]
  have hAi:IntervalIntegrable A volume a (a+τ*S):=
    (intervalIntegrable_iff_integrableOn_Icc_of_le he).mpr (integrable_dominated (fun t ht=>(hCont.1 t ht).max (hcross t ht))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le he).mp hAiE) hA0 (fun t ht=>(hBounds t ht).1))
  have hMi:IntervalIntegrable M volume a (a+τ*S):=
    (intervalIntegrable_iff_integrableOn_Icc_of_le he).mpr (integrable_dominated hCont.2.1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le he).mp hMiE) hM0 (fun t ht=>(hBounds t ht).2.1))
  have hJi:IntervalIntegrable J volume a (a+τ*S):=
    (intervalIntegrable_iff_integrableOn_Icc_of_le he).mpr (integrable_dominated hCont.2.2
      ((intervalIntegrable_iff_integrableOn_Icc_of_le he).mp hJiE) hJ0 (fun t ht=>(hBounds t ht).2.2))
  have hSqi:IntervalIntegrable (fun t=>(J t)^2) volume a (a+τ*S):=
    (intervalIntegrable_iff_integrableOn_Icc_of_le he).mpr (integrable_dominated (hCont.2.2.pow 2)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le he).mp hSqE) (fun t=>sq_nonneg _) hSq)
  have hIntA:=intervalIntegral.integral_mono_on_of_le_Ioo he hAi hAiE (fun t ht=>(hBounds t ht).1)
  have hIntM:=intervalIntegral.integral_mono_on_of_le_Ioo he hMi hMiE (fun t ht=>(hBounds t ht).2.1)
  have hIntJ:=intervalIntegral.integral_mono_on_of_le_Ioo he hJi hJiE (fun t ht=>(hBounds t ht).2.2)
  have hIntSq:=intervalIntegral.integral_mono_on_of_le_Ioo he hSqi hSqE hSq
  rw [intervalIntegral.integral_add hEnv.1 intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul] at hIntA
  rw [intervalIntegral.integral_add hEnv.2.1 intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul] at hIntM
  rw [intervalIntegral.integral_add hEnv.2.2.1 intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul] at hIntJ
  rw [intervalIntegral.integral_add (hEnv.2.2.2.1.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at hIntSq
  have ha:a+τ*S-a=τ*S:=by ring
  rw [ha] at hIntA hIntM hIntJ hIntSq
  refine ⟨hAi,hMi,hJi,hSqi,?_,?_,?_,?_⟩
  · have henv:=hEnv.2.2.2.2.1
    nlinarith only [hIntA,henv]
  · have hh:=mul_le_mul_of_nonneg_left hIntM htau.le
    have henv:=hEnv.2.2.2.2.2.1
    nlinarith only [hh,henv]
  · have hh:=mul_le_mul_of_nonneg_left hIntJ hd.le
    have henv:=hEnv.2.2.2.2.2.2.1
    nlinarith only [hh,henv]
  · have hh:=mul_le_mul_of_nonneg_left hIntSq (mul_nonneg htau.le (sq_nonneg d))
    have henv:=hEnv.2.2.2.2.2.2.2
    nlinarith only [hh,henv]

end EulerLean.Patch.SourcePairTotalCostBounds

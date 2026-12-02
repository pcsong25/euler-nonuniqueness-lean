import EulerLean.Patch.SourceExteriorSourceNorms
import EulerLean.Foundation.CompactBallEssentialNorm
import EulerLean.Patch.SourceSharpCompanionCosts

/-! Actual compact companion norms on the original open physical window. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceCompanionNormWindow
open Set Filter MeasureTheory Euler MaterialStreamHessian SourceExteriorNormRegularity
open scoped ENNReal NNReal Topology

def spatial (R:ℝ) (b:Fin 2→ℝ→Plane) (G:ℝ×Plane→Plane→L[ℝ]Plane):ℝ→ℝ:=
  coefficient R b (fun _ t x=>G (t,x))
def hessian (R:ℝ) (b:Fin 2→ℝ→Plane) (G:ℝ×Plane→Plane→L[ℝ]Plane):ℝ→ℝ:=
  coefficient R b (fun _ t x=>fderiv ℝ (fun z=>G (t,z)) x)
def material (R:ℝ) (b v:Fin 2→ℝ→Plane) (G:ℝ×Plane→Plane→L[ℝ]Plane):ℝ→ℝ:=
  coefficient R (fun ij:Fin 2×Fin 2=>b ij.2) (fun ij t x=>fderiv ℝ G (t,x) (1,v ij.1 t))

private theorem coefficient_continuous {ι E:Type*} [Fintype ι] [NormedAddCommGroup E]
    {I:Set ℝ} {R:ℝ} {b:ι→ℝ→Plane} {F:ι→ℝ→Plane→E}
    (hF:∀i,Continuous (fun p:I×Metric.closedBall (0:Plane) R=>F i p.1 (b i p.1+p.2))):
    ContinuousOn (coefficient R b F) I:=by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hc:Continuous (fun t:I=>(Finset.univ.sup (fun i=>sSup (Set.range
      (fun z:Metric.closedBall (0:Plane) R=>‖F i t (b i t+z)‖₊))):ℝ≥0)):=by
    apply Continuous.finset_sup_apply
    intro i _
    simpa only [image_univ] using (isCompact_univ:IsCompact (Set.univ:Set (Metric.closedBall (0:Plane) R))).continuous_sSup (hF i).nnnorm
  exact NNReal.continuous_coe.comp hc

theorem continuous_norms {a z R:ℝ} {b v:Fin 2→ℝ→Plane}
    (hb:∀i,ContinuousOn (b i) (Ioo a z)) (hv:∀i,ContinuousOn (v i) (Ioo a z))
    {G:ℝ×Plane→Plane→L[ℝ]Plane} {D:Set (ℝ×Plane)} (hD:IsOpen D)
    (hG:ContDiffOn ℝ 1 G D)
    (hTube:∀t∈Ioo a z,∀j x,x∈Metric.closedBall (b j t) R→(t,x)∈D):
    ContinuousOn (spatial R b G) (Ioo a z) ∧ ContinuousOn (material R b v G) (Ioo a z) ∧
    ContinuousOn (hessian R b G) (Ioo a z):=by
  have hbc (j:Fin 2):Continuous (fun t:Ioo a z=>b j t):=continuousOn_iff_continuous_domRestrict.mp (hb j)
  have hvc (i:Fin 2):Continuous (fun t:Ioo a z=>v i t):=continuousOn_iff_continuous_domRestrict.mp (hv i)
  have hp (j:Fin 2):Continuous (fun p:Ioo a z×Metric.closedBall (0:Plane) R=>((p.1:ℝ),b j p.1+p.2)):=
    (continuous_subtype_val.comp continuous_fst).prodMk (((hbc j).comp continuous_fst).add (continuous_subtype_val.comp continuous_snd))
  have hm (j:Fin 2) (p:Ioo a z×Metric.closedBall (0:Plane) R):((p.1:ℝ),b j p.1+p.2)∈D:=by
    apply hTube p.1 p.1.property j
    simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using p.2.property
  have hDG:=hG.continuousOn_fderiv_of_isOpen hD le_rfl
  have hHs (p:ℝ×Plane) (hpd:p∈D):fderiv ℝ (fun x=>G (p.1,x)) p.2=
      (fderiv ℝ G p).comp AdaptedTimeDerivative.spatialInjection:=
    (((hG.contDiffAt (hD.mem_nhds hpd)).differentiableAt (by norm_num)).hasFDerivAt.comp p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv
  refine ⟨coefficient_continuous (fun j=>hG.continuousOn.comp_continuous (hp j) (hm j)),
    coefficient_continuous (fun ij=>(hDG.comp_continuous (hp ij.2) (hm ij.2)).clm_apply
      (continuous_const.prodMk ((hvc ij.1).comp continuous_fst))),coefficient_continuous (fun j=>?_)⟩
  exact ((hDG.comp_continuous (hp j) (hm j)).clm_comp continuous_const).congr (fun p=>(hHs _ (hm j p)).symm)

/-- Genuine essential norms equal the finite compact maxima. Frozen and
receiving labels are independently maximized, including ball boundaries. -/
theorem literal_norms {R t:ℝ} (hR:0<R) (b v:Fin 2→ℝ→Plane)
    (G:ℝ×Plane→Plane→L[ℝ]Plane) {D:Set (ℝ×Plane)} (hD:IsOpen D) (hG:ContDiffOn ℝ 1 G D)
    (hTube:∀j x,x∈Metric.closedBall (b j t) R→(t,x)∈D):
    let N:=⋃j,Metric.ball (b j t) R
    eLpNorm (fun x=>G (t,x)) ⊤ ((volume:Measure Plane).restrict N)=ENNReal.ofReal (spatial R b G t) ∧
    Finset.univ.sup (fun i:Fin 2=>eLpNorm (fun x=>fderiv ℝ G (t,x) (1,v i t)) ⊤
      ((volume:Measure Plane).restrict N))=ENNReal.ofReal (material R b v G t) ∧
    eLpNorm (fun x=>fderiv ℝ (fun y=>G (t,y)) x) ⊤ ((volume:Measure Plane).restrict N)=ENNReal.ofReal (hessian R b G t):=by
  have hp (j:Fin 2):Continuous (fun x:Metric.closedBall (b j t) R=>(t,(x:Plane))):=continuous_const.prodMk continuous_subtype_val
  have hA (j:Fin 2):ContinuousOn (fun x=>G (t,x)) (Metric.closedBall (b j t) R):=
    continuousOn_iff_continuous_domRestrict.mpr (hG.continuousOn.comp_continuous (hp j) (fun x=>hTube j x x.property))
  have hDG:=hG.continuousOn_fderiv_of_isOpen hD le_rfl
  have hB (i j:Fin 2):ContinuousOn (fun x=>fderiv ℝ G (t,x) (1,v i t)) (Metric.closedBall (b j t) R):=
    continuousOn_iff_continuous_domRestrict.mpr ((hDG.comp_continuous (hp j) (fun x=>hTube j x x.property)).clm_apply continuous_const)
  have hH (j:Fin 2):ContinuousOn (fun x=>fderiv ℝ (fun y=>G (t,y)) x) (Metric.closedBall (b j t) R):=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply ((hDG.comp_continuous (hp j) (fun x=>hTube j x x.property)).clm_comp continuous_const).congr
    intro x
    exact (((hG.contDiffAt (hD.mem_nhds (hTube j x x.property))).differentiableAt (by norm_num)).hasFDerivAt.comp (x:Plane)
      ((hasFDerivAt_const t (x:Plane)).prodMk (hasFDerivAt_id (x:Plane)))).fderiv.symm
  let : ContinuousENorm (Plane→L[ℝ](Plane→L[ℝ]Plane)):=
    @SeminormedAddGroup.toContinuousENorm (Plane→L[ℝ](Plane→L[ℝ]Plane)) inferInstance
  have hEqA:=CompactBallEssentialNorm.eLpNorm_top_iUnion_balls_eq hR hA
  have hEqB:=CompactBallEssentialNorm.max_eLpNorm_top_iUnion_balls_eq hR hB
  have hEqH:=CompactBallEssentialNorm.eLpNorm_top_iUnion_balls_eq (E:=Plane→L[ℝ](Plane→L[ℝ]Plane)) hR hH
  simp only [CompactBallEssentialNorm.closedBallsNorm] at hEqA hEqH
  simp_rw [CompactBallEssentialNorm.closedBallNorm_eq_offset] at hEqA hEqB hEqH
  exact ⟨by simpa only [spatial,coefficient,ENNReal.ofReal_coe_nnreal] using hEqA,
    by simpa only [material,coefficient,ENNReal.ofReal_coe_nnreal] using hEqB,
    by simpa only [hessian,coefficient,ENNReal.ofReal_coe_nnreal] using hEqH⟩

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

/-- Actual coefficient L1 is proved before integral comparison. Only genuine
local C1, continuous original curves and pointwise field bounds enter. -/
theorem physical_costs {Γ d τ a S K c ap m R:ℝ}
    (hΓ:0<Γ) (hd:0<d) (hτ:τ=d^2/Γ) (hS:0≤S) (hK:0<K) (hc:0<c) (hap:0<ap) (hm:0≤m)
    (ell:ℝ→ℝ) (hEll:ContinuousOn ell (Icc a (a+τ*S)))
    (hCone:∀t∈Icc a (a+τ*S),c*(K*d+(Γ/d)*(t-a))≤ell t)
    (b v:Fin 2→ℝ→Plane) (hb:∀i,ContinuousOn (b i) (Ioo a (a+τ*S)))
    (hv:∀i,ContinuousOn (v i) (Ioo a (a+τ*S)))
    (G:ℝ×Plane→Plane→L[ℝ]Plane) {D:Set (ℝ×Plane)} (hD:IsOpen D) (hG:ContDiffOn ℝ 1 G D)
    (hTube:∀t∈Ioo a (a+τ*S),∀j x,x∈Metric.closedBall (b j t) R→(t,x)∈D)
    (hPoint:∀t∈Ioo a (a+τ*S),∀i j x,x∈Metric.closedBall (b j t) R→
      ‖G (t,x)‖≤320*Γ*d/(ell t)^3 ∧
      ‖fderiv ℝ G (t,x) (1,v i t)‖≤1536*Γ^2/(ell t)^4+(6144/ap)*Γ*(Γ/d)/(ell t)^3+16384*m*Γ/(ell t)^2 ∧
      ‖fderiv ℝ (fun y=>G (t,y)) x‖≤3840*Γ*d/(ell t)^4):
    let A:=spatial R b G
    let B:=material R b v G
    let H:=hessian R b G
    IntervalIntegrable A volume a (a+τ*S) ∧ IntervalIntegrable B volume a (a+τ*S) ∧
    IntervalIntegrable H volume a (a+τ*S) ∧ IntervalIntegrable (fun t=>(H t)^2) volume a (a+τ*S) ∧
    (∫t in a..a+τ*S,A t)≤160/(c^3*K^2) ∧
    τ*(∫t in a..a+τ*S,B t)≤512/(c^4*K^3)+3072/(ap*c^3*K^2)+16384*(τ*m)/(c^2*K) ∧
    d*(∫t in a..a+τ*S,H t)≤1280/(c^4*K^3) ∧
    τ*d^2*(∫t in a..a+τ*S,(H t)^2)≤14745600/(7*c^8*K^7):=by
  have htau:0<τ:=by rw [hτ];positivity
  have he:a≤a+τ*S:=by linarith only [mul_nonneg htau.le hS]
  have hEnv:=SourceSharpCompanionCosts.physical_costs hΓ hd hτ hS hK hc hap hm ell hEll hCone
  dsimp only at hEnv ⊢
  let eA:=fun t=>320*Γ*d/(ell t)^3
  let eB:=fun t=>1536*Γ^2/(ell t)^4+(6144/ap)*Γ*(Γ/d)/(ell t)^3+16384*m*Γ/(ell t)^2
  let eH:=fun t=>3840*Γ*d/(ell t)^4
  have hPos (t:ℝ) (ht:t∈Ioo a (a+τ*S)):0<ell t:=by
    apply lt_of_lt_of_le _ (hCone t (Ioo_subset_Icc_self ht))
    exact mul_pos hc (add_pos_of_pos_of_nonneg (mul_pos hK hd) (mul_nonneg (div_nonneg hΓ.le hd.le) (sub_nonneg.mpr ht.1.le)))
  have hAe (t:ℝ) (ht:t∈Ioo a (a+τ*S)):0≤eA t:=by have hh:=hPos t ht;dsimp only [eA];positivity
  have hBe (t:ℝ) (ht:t∈Ioo a (a+τ*S)):0≤eB t:=by have hh:=hPos t ht;dsimp only [eB];positivity
  have hHe (t:ℝ) (ht:t∈Ioo a (a+τ*S)):0≤eH t:=by dsimp only [eH];positivity
  have hBounds (t:ℝ) (ht:t∈Ioo a (a+τ*S)):
      spatial R b G t≤eA t ∧ material R b v G t≤eB t ∧ hessian R b G t≤eH t:=by
    have hx (j:Fin 2) (y:Plane) (hy:y∈Metric.closedBall (0:Plane) R):b j t+y∈Metric.closedBall (b j t) R:=by
      simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hy
    exact ⟨SourceExteriorSourceNorms.coefficient_le (hAe t ht) (fun j y hy=>(hPoint t ht 0 j _ (hx j y hy)).1),
      SourceExteriorSourceNorms.coefficient_le (hBe t ht) (fun ij y hy=>(hPoint t ht ij.1 ij.2 _ (hx ij.2 y hy)).2.1),
      SourceExteriorSourceNorms.coefficient_le (hHe t ht) (fun j y hy=>(hPoint t ht 0 j _ (hx j y hy)).2.2)⟩
  have hC:=continuous_norms hb hv hD hG hTube
  have hA:=integrable_dominated hC.1 ((intervalIntegrable_iff_integrableOn_Icc_of_le he).mp hEnv.1)
    (coefficient_nonneg _ _ _) (fun t ht=>(hBounds t ht).1)
  have hB:=integrable_dominated hC.2.1 ((intervalIntegrable_iff_integrableOn_Icc_of_le he).mp hEnv.2.1)
    (coefficient_nonneg _ _ _) (fun t ht=>(hBounds t ht).2.1)
  have hH:=integrable_dominated hC.2.2 ((intervalIntegrable_iff_integrableOn_Icc_of_le he).mp hEnv.2.2.1)
    (coefficient_nonneg _ _ _) (fun t ht=>(hBounds t ht).2.2)
  have hSq (t:ℝ) (ht:t∈Ioo a (a+τ*S)):(hessian R b G t)^2≤(eH t)^2:=
    pow_le_pow_left₀ (coefficient_nonneg _ _ _ _) (hBounds t ht).2.2 2
  have hHH:=integrable_dominated (hC.2.2.pow 2) ((intervalIntegrable_iff_integrableOn_Icc_of_le he).mp hEnv.2.2.2.1)
    (fun t=>sq_nonneg _) hSq
  have hAi:IntervalIntegrable (spatial R b G) volume a (a+τ*S):=(intervalIntegrable_iff_integrableOn_Icc_of_le he).mpr hA
  have hBi:IntervalIntegrable (material R b v G) volume a (a+τ*S):=(intervalIntegrable_iff_integrableOn_Icc_of_le he).mpr hB
  have hHi:IntervalIntegrable (hessian R b G) volume a (a+τ*S):=(intervalIntegrable_iff_integrableOn_Icc_of_le he).mpr hH
  have hHHi:IntervalIntegrable (fun t=>(hessian R b G t)^2) volume a (a+τ*S):=(intervalIntegrable_iff_integrableOn_Icc_of_le he).mpr hHH
  refine ⟨hAi,hBi,hHi,hHHi,?_,?_,?_,?_⟩
  · exact (intervalIntegral.integral_mono_on_of_le_Ioo he hAi hEnv.1
      (fun t ht=>(hBounds t ht).1)).trans hEnv.2.2.2.2.1
  · exact (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo he hBi hEnv.2.1
      (fun t ht=>(hBounds t ht).2.1)) htau.le).trans hEnv.2.2.2.2.2.1
  · exact (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo he hHi hEnv.2.2.1
      (fun t ht=>(hBounds t ht).2.2)) hd.le).trans hEnv.2.2.2.2.2.2.1
  · exact (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo he hHHi hEnv.2.2.2.1 hSq)
      (mul_nonneg htau.le (sq_nonneg d))).trans hEnv.2.2.2.2.2.2.2

end EulerLean.Patch.SourceCompanionNormWindow

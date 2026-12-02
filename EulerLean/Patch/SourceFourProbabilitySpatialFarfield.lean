import EulerLean.Patch.SourceFourProbabilityCoefficientFarfield
import EulerLean.Euler.OffSourceKernelSecondDerivative

/-!
# Actual canonical gradient and Hessian of a neutral four-source far field

Source printed43--44,48, the orders one and two in (5.14). Genuine signed
L1 and whole-ball clearance give original kernel/operator rows and true
ambient canonical FD/HFD BEFORE the grouped coefficient bounds are used.
Real bounded linear maps commute with the integral only after all original
weighted coefficient rows are integrable. Both pair products, ALL actual
variances and the actual nonzero-allowed impulse remain literal.

This is static. No field derivative, Hessian cap, phase/chart, flow,
stage growth, current-zero impulse or tail envelope is an input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceFourProbabilitySpatialFarfield
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex ConfigurationField
open KernelGradient KernelSecondOperator RadialKernelJetDifference
open scoped Topology ENNReal

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

private def gradientMap : Plane→L[ℝ](Plane→L[ℝ]Plane) :=
  antiLinearMap.comp (ContinuousLinearMap.lsmul ℝ ℂ (-Complex.I))

private def secondMap : Plane→L[ℝ](Plane→L[ℝ](Plane→L[ℝ]Plane)) :=
  ((ContinuousLinearMap.compL ℝ Plane Plane (Plane→L[ℝ]Plane)) antiLinearMap).comp
    (antiLinearMap.comp (ContinuousLinearMap.lsmul ℝ ℂ (2*Complex.I)))

private theorem gradientMap_inversePower (z:Plane) : gradientMap (inversePower 1 z)=gradient z := by
  simp only [gradientMap,ContinuousLinearMap.comp_apply,ContinuousLinearMap.lsmul_apply,
    smul_eq_mul,antiLinearMap_apply,inversePower,KernelGradient.gradient,Nat.reduceAdd,mul_one_div]

private theorem secondMap_inversePower (z:Plane) : secondMap (inversePower 2 z)=secondOperator z := by
  simp only [secondMap,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.lsmul_apply,smul_eq_mul,antiLinearMap_apply,inversePower,
    secondOperator,Nat.reduceAdd,mul_one_div]

private theorem norm_gradientMap (c:Plane) : ‖gradientMap c‖=‖c‖ := by
  simp only [gradientMap,ContinuousLinearMap.comp_apply,ContinuousLinearMap.lsmul_apply,
    smul_eq_mul,antiLinearMap_apply,norm_antiLinear,norm_mul,norm_neg,Complex.norm_I,one_mul]

private theorem norm_secondMap (c:Plane) : ‖secondMap c‖≤2*‖c‖ := by
  change ‖antiLinearMap.comp (antiLinear (2*Complex.I*c))‖≤2*‖c‖
  calc
    _≤‖antiLinearMap‖*‖antiLinear (2*Complex.I*c)‖:=ContinuousLinearMap.opNorm_comp_le _ _
    _≤1*‖antiLinear (2*Complex.I*c)‖:=
      mul_le_mul_of_nonneg_right norm_antiLinearMap_le_one (norm_nonneg _)
    _=_:=by norm_num only [norm_antiLinear,norm_mul,Complex.norm_two,Complex.norm_I,mul_one,one_mul]

private theorem hessian_at {ω:Plane→ℝ} (hω:Integrable ω volume) {x:Plane} {ell:ℝ} (hell:0<ell)
    (hgap:∀ᵐy∂(volume:Measure Plane),ω y≠0→ell≤‖x-y‖) :
    Integrable (fun y:Plane=>ω y • secondOperator (x-y)) volume ∧
    HasFDerivAt (fderiv ℝ (canonicalVelocity ω)) (∫y:Plane,ω y • secondOperator (x-y)) x := by
  have hh:=OffSourceKernelSecondDerivative.hasFDerivAt_fderiv hω aemeasurable_id hell hgap
  simp only [id_eq] at hh
  let L:(Plane→L[ℝ]Plane)→L[ℝ](Plane→L[ℝ](Plane→L[ℝ]Plane)):=
    (ContinuousLinearMap.compL ℝ Plane Plane (Plane→L[ℝ]Plane)) antiLinearMap
  have hI:Integrable (fun y:Plane=>ω y • secondOperator (x-y)) volume:=by
    simpa only [L,map_smul,secondOperator,ContinuousLinearMap.compL_apply] using L.integrable_comp hh.1
  have hEq:(∫y:Plane,ω y • secondOperator (x-y))=
      antiLinearMap.comp (∫y:Plane,ω y • antiLinear (2*Complex.I/(star (x-y))^3)):=by
    simpa only [L,map_smul,secondOperator,ContinuousLinearMap.compL_apply] using L.integral_comp_comm hh.1
  exact ⟨hI,hEq.symm ▸ hh.2⟩

/-- Actual canonical spatial derivatives retain the genuine signed impulse
and both grouped neutral-pair costs, without a derivative certificate. -/
theorem bounds {μ : Fin 4→Plane→ℝ} (hTop : ∀i,MemLp (μ i) ⊤ volume)
    (hpos : ∀i,∀ᵐy∂(volume:Measure Plane),0≤μ i y)
    (hmass : ∀i,(∫y:Plane,μ i y)=1) {b0 x : Plane} {R ell : ℝ}
    (hR : 0≤R) (hell : 0<ell)
    (hcarrier : ∀i,∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall b0 R→μ i y=0)
    (hgap : ∀y∈Metric.closedBall b0 R,ell≤‖x-y‖) (Γ : ℝ) :
    let w:=fun i:Fin 4=>Γ*strength i
    let ω:=ClusterEnergy.vorticity w μ
    let b:=fun i=>center (μ i)
    let c:=Vortex.centroid (b 0) (b 1) (b 2) (b 3)
    let I:=∫y:Plane,ω y • y
    let B:=‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c‖+‖GeneralPairs.d₁ b‖)+
      ‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c‖+‖GeneralPairs.d₂ b‖)+∑i:Fin 4,variance (μ i)
    (∀i,Integrable (μ i) volume ∧ Integrable (fun y:Plane=>μ i y • y) volume ∧
      Integrable (fun y:Plane=>μ i y*‖y-b i‖^2) volume ∧
      Integrable (fun y:Plane=>μ i y • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>μ i y • gradient (x-y)) volume ∧
      Integrable (fun y:Plane=>μ i y • secondOperator (x-y)) volume ∧ b i∈Metric.closedBall b0 R) ∧
    c∈Metric.closedBall b0 R ∧ Integrable ω volume ∧
    (∀ᵐy∂(volume:Measure Plane),ω y≠0→ell≤‖x-y‖) ∧
    Integrable (fun y:Plane=>ω y • y) volume ∧
    Integrable (fun y:Plane=>ω y • kernel (x-y)) volume ∧
    Integrable (fun y:Plane=>ω y • gradient (x-y)) volume ∧
    Integrable (fun y:Plane=>ω y • secondOperator (x-y)) volume ∧
    (∫y:Plane,ω y)=0 ∧ I=∑i:Fin 4,w i • b i ∧
    HasFDerivAt (canonicalVelocity ω) (∫y:Plane,ω y • gradient (x-y)) x ∧
    HasFDerivAt (fderiv ℝ (canonicalVelocity ω)) (∫y:Plane,ω y • secondOperator (x-y)) x ∧
    ‖fderiv ℝ (canonicalVelocity ω) x‖≤2*‖I‖/ell^3+6 * |Γ| * B/ell^4 ∧
    ‖fderiv ℝ (fderiv ℝ (canonicalVelocity ω)) x‖≤6*‖I‖/ell^4+24 * |Γ| * B/ell^5 := by
  dsimp only
  let ω:=ClusterEnergy.vorticity (fun i=>Γ*strength i) μ
  let b:=fun i=>center (μ i)
  let c:=Vortex.centroid (b 0) (b 1) (b 2) (b 3)
  let I:=∫y:Plane,ω y • y
  let B:=‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c‖+‖GeneralPairs.d₁ b‖)+
    ‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c‖+‖GeneralPairs.d₂ b‖)+∑i:Fin 4,variance (μ i)
  have h₁:=SourceFourProbabilityCoefficientFarfield.bound hTop hpos hmass hR hell hcarrier hgap Γ 1 (Or.inl rfl)
  have h₂:=SourceFourProbabilityCoefficientFarfield.bound hTop hpos hmass hR hell hcarrier hgap Γ 2 (Or.inr rfl)
  have hω:Integrable ω volume:=memLp_one_iff_integrable.mp
    (ClusterEnergy.memLp_vorticity (fun i=>Γ*strength i) μ
      (fun i=>memLp_one_iff_integrable.mpr (h₁.1 i).1))
  have hs:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall b0 R→ω y=0:=by
    filter_upwards [ae_all_iff.mpr hcarrier] with y hy
    intro hout
    exact Finset.sum_eq_zero fun i _=>by rw [hy i hout,mul_zero]
  have hωgap:∀ᵐy∂(volume:Measure Plane),ω y≠0→ell≤‖x-y‖:=by
    filter_upwards [hs] with y hy
    intro hn
    exact hgap y (by_contra fun hout=>hn (hy hout))
  have hD:=OffSourceKernelIntegral.hasFDerivAt hω aemeasurable_id hell hωgap
  simp only [id_eq] at hD
  have hFD:HasFDerivAt (canonicalVelocity ω) (∫y:Plane,ω y • gradient (x-y)) x:=hD.2.2
  have hH:=hessian_at hω hell hωgap
  have hPartK (i:Fin 4):Integrable (fun y:Plane=>μ i y • kernel (x-y)) volume:=
    CenteredDensityEstimate.integrable_weighted (hTop i) (hcarrier i)
      (fun y hy=>((Vortex.kernel_contDiffAt (norm_pos_iff.mp (hell.trans_le (hgap y hy)))).continuousAt.comp
        (continuousAt_const.sub continuousAt_id)).continuousWithinAt)
  have hPartG (i:Fin 4):Integrable (fun y:Plane=>μ i y • gradient (x-y)) volume:=by
    simpa only [map_smul,gradientMap_inversePower] using gradientMap.integrable_comp (h₁.1 i).2.2.1
  have hPartH (i:Fin 4):Integrable (fun y:Plane=>μ i y • secondOperator (x-y)) volume:=by
    simpa only [map_smul,secondMap_inversePower] using secondMap.integrable_comp (h₂.1 i).2.2.1
  have hEqG:(∫y:Plane,ω y • gradient (x-y))=
      gradientMap (∫y:Plane,ω y • inversePower 1 (x-y)):=by
    simpa only [map_smul,gradientMap_inversePower] using gradientMap.integral_comp_comm h₁.2.2.2.1
  have hEqH:(∫y:Plane,ω y • secondOperator (x-y))=
      secondMap (∫y:Plane,ω y • inversePower 2 (x-y)):=by
    simpa only [map_smul,secondMap_inversePower] using secondMap.integral_comp_comm h₂.2.2.2.1
  refine ⟨fun i=>⟨(h₁.1 i).1,(h₁.1 i).2.1,(h₁.1 i).2.2.2.1,hPartK i,hPartG i,hPartH i,(h₁.1 i).2.2.2.2⟩,
    h₁.2.1,hω,hωgap,h₁.2.2.1,hD.1,hD.2.1,hH.1,h₁.2.2.2.2.1,h₁.2.2.2.2.2.1,hFD,hH.2,?_,?_⟩
  · change ‖fderiv ℝ (canonicalVelocity ω) x‖≤2*‖I‖/ell^3+6 * |Γ| * B/ell^4
    rw [hFD.fderiv,hEqG,norm_gradientMap]
    have hh:=h₁.2.2.2.2.2.2
    norm_num only [Nat.cast_ofNat,Nat.reduceAdd] at hh
    exact hh
  · change ‖fderiv ℝ (fderiv ℝ (canonicalVelocity ω)) x‖≤6*‖I‖/ell^4+24 * |Γ| * B/ell^5
    rw [hH.2.fderiv,hEqH]
    have hh:‖∫y:Plane,ω y • inversePower 2 (x-y)‖≤
        3*‖I‖/ell^4+12 * |Γ| * B/ell^5:=by
      have hh:=h₂.2.2.2.2.2.2
      norm_num only [Nat.cast_ofNat,Nat.reduceAdd] at hh
      exact hh
    exact (norm_secondMap _).trans ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

end EulerLean.Patch.SourceFourProbabilitySpatialFarfield

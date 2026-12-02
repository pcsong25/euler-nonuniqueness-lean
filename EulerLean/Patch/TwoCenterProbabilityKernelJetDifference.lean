import EulerLean.Patch.ProbabilityInversePowerAverage
import EulerLean.Patch.TwoCenterMaterialVelocityHessianDifference

/-!
# Actual DK and D2K comparisons for arbitrary probability sources

Source PDF pp.47--48, second row of (5.12). Genuine bounded compact
probabilities need no Wiener profile. The actual centroid moments and
original reciprocal coefficient rows are proved integrable before their
averages pass through existing bounded real-linear operator maps.

Original signed K/DK/D2K rows are integrable, and primary off-source
calculus identifies BOTH actual canonical derivatives before any norm
comparison. In particular, the Hessian is transferred from the genuine
whole-neighborhood gradient identity of the original kernel integral.
Endpoint kernel-operator algebra retains the exact relative displacement;
separate actual variances replace a proportional graph difference.

All operator norms are the standard nested continuous-linear-map norms.
No canonical jet, covariance/point-field error, radial profile, relative
hierarchy bound, intervening-segment gap, clock, phase or PDE law is an
input. The frozen probability velocity comparison supplies order zero
separately; these are the actual orders one and two.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TwoCenterProbabilityKernelJetDifference
open Set Filter MeasureTheory Euler CorrectedEnergyStatic KernelGradient KernelSecondOperator
open RadialKernelJetDifference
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
    _≤‖antiLinearMap‖*‖antiLinear (2*Complex.I*c)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _≤1*‖antiLinear (2*Complex.I*c)‖ :=
      mul_le_mul_of_nonneg_right norm_antiLinearMap_le_one (norm_nonneg _)
    _=_ := by norm_num only [norm_antiLinear,norm_mul,Complex.norm_two,Complex.norm_I,mul_one,one_mul]

private theorem averages {μ:Plane→ℝ} (hTop:MemLp μ ⊤ volume)
    (hpos:∀ᵐy∂(volume:Measure Plane),0≤μ y) (hmass:(∫y:Plane,μ y)=1)
    {r ell:ℝ} (hr:0<r) (hell:0<ell) (hfar:4*r≤ell)
    (hcarrier:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center μ) r→μ y=0)
    (x:Plane) (hx:ell≤‖x-center μ‖) :
    Integrable μ volume ∧ Integrable (fun y:Plane=>μ y • y) volume ∧
    Integrable (fun y:Plane=>μ y*‖y-center μ‖^2) volume ∧
    (∀ᵐy∂(volume:Measure Plane),μ y≠0→ell/2≤‖x-y‖) ∧
    Integrable (fun y:Plane=>μ y • gradient (x-y)) volume ∧
    Integrable (fun y:Plane=>μ y • secondOperator (x-y)) volume ∧
    ‖(∫y:Plane,μ y • gradient (x-y))-gradient (x-center μ)‖≤(88/ell^4)*variance μ ∧
    ‖(∫y:Plane,μ y • secondOperator (x-y))-secondOperator (x-center μ)‖≤(176/ell^5)*variance μ := by
  have h₁:=ProbabilityInversePowerAverage.bound hTop hpos hmass hr hell hfar hcarrier x hx 1 (by decide)
  have h₂:=ProbabilityInversePowerAverage.bound hTop hpos hmass hr hell hfar hcarrier x hx 2 (by decide)
  have hI₁ : Integrable (fun y:Plane=>μ y • gradient (x-y)) volume := by
    simpa only [map_smul,gradientMap_inversePower] using gradientMap.integrable_comp h₁.2.2.2.2.1
  have hI₂ : Integrable (fun y:Plane=>μ y • secondOperator (x-y)) volume := by
    simpa only [map_smul,secondMap_inversePower] using secondMap.integrable_comp h₂.2.2.2.2.1
  have hEq₁ : (∫y:Plane,μ y • gradient (x-y))=
      gradientMap (∫y:Plane,μ y • inversePower 1 (x-y)) := by
    simpa only [map_smul,gradientMap_inversePower] using gradientMap.integral_comp_comm h₁.2.2.2.2.1
  have hEq₂ : (∫y:Plane,μ y • secondOperator (x-y))=
      secondMap (∫y:Plane,μ y • inversePower 2 (x-y)) := by
    simpa only [map_smul,secondMap_inversePower] using secondMap.integral_comp_comm h₂.2.2.2.2.1
  refine ⟨h₁.1,h₁.2.1,h₁.2.2.1,h₁.2.2.2.1,hI₁,hI₂,?_,?_⟩
  · rw [hEq₁,←gradientMap_inversePower,←map_sub,norm_gradientMap]
    exact h₁.2.2.2.2.2
  · rw [hEq₂,←secondMap_inversePower,←map_sub]
    exact (norm_secondMap _).trans
      ((mul_le_mul_of_nonneg_left h₂.2.2.2.2.2 (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

private theorem hessian_at {ω:Plane→ℝ} (hω:Integrable ω volume) {x:Plane} {d:ℝ} (hd:0<d)
    (hgap:∀ᵐy∂(volume:Measure Plane),ω y≠0→d≤‖x-y‖) :
    Integrable (fun y:Plane=>ω y • secondOperator (x-y)) volume ∧
    HasFDerivAt (fderiv ℝ (canonicalVelocity ω)) (∫y:Plane,ω y • secondOperator (x-y)) x := by
  have hh:=OffSourceKernelSecondDerivative.hasFDerivAt_fderiv hω aemeasurable_id hd hgap
  simp only [id_eq] at hh
  let L:(Plane→L[ℝ]Plane)→L[ℝ](Plane→L[ℝ](Plane→L[ℝ]Plane)):=
    (ContinuousLinearMap.compL ℝ Plane Plane (Plane→L[ℝ]Plane)) antiLinearMap
  have hI : Integrable (fun y:Plane=>ω y • secondOperator (x-y)) volume := by
    simpa only [L,map_smul,secondOperator,ContinuousLinearMap.compL_apply] using L.integrable_comp hh.1
  have hEq : (∫y:Plane,ω y • secondOperator (x-y))=
      antiLinearMap.comp (∫y:Plane,ω y • antiLinear (2*Complex.I/(star (x-y))^3)) := by
    simpa only [L,map_smul,secondOperator,ContinuousLinearMap.compL_apply] using L.integral_comp_comm hh.1
  exact ⟨hI,hEq.symm ▸ hh.2⟩

private theorem three_errors {F:Type*} [NormedAddCommGroup F]
    (u v p q:F) {a b c:ℝ} (ha:‖u-p‖≤a) (hb:‖p-q‖≤b) (hc:‖v-q‖≤c) :
    ‖u-v‖≤b+(a+c) := by
  calc
    _=‖(u-p)+(p-q)+(q-v)‖ := by congr 1;simp only [sub_add_sub_cancel]
    _≤‖u-p‖+‖p-q‖+‖q-v‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _≤a+b+c := by rw [norm_sub_rev q v];exact add_le_add (add_le_add ha hb) hc
    _=_ := by ring

theorem bounds {μ ν:Plane→ℝ}
    (hμTop:MemLp μ ⊤ volume) (hνTop:MemLp ν ⊤ volume)
    (hμpos:∀ᵐy∂(volume:Measure Plane),0≤μ y) (hνpos:∀ᵐy∂(volume:Measure Plane),0≤ν y)
    (hμmass:(∫y:Plane,μ y)=1) (hνmass:(∫y:Plane,ν y)=1)
    {r ell:ℝ} (hr:0<r) (hell:0<ell) (hfar:4*r≤ell)
    (hμcarrier:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center μ) r→μ y=0)
    (hνcarrier:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center ν) r→ν y=0)
    (Γ:ℝ) (x₁ x₂:Plane) (hx₁:ell≤‖x₁-center μ‖) (hx₂:ell≤‖x₂-center ν‖) :
    let f:=canonicalVelocity (fun y=>Γ*μ y)
    let k:=canonicalVelocity (fun y=>Γ*ν y)
    Integrable (fun y:Plane=>μ y • y) volume ∧ Integrable (fun y:Plane=>ν y • y) volume ∧
    Integrable (fun y:Plane=>μ y*‖y-center μ‖^2) volume ∧
    Integrable (fun y:Plane=>ν y*‖y-center ν‖^2) volume ∧
    Integrable (fun y:Plane=>(Γ*μ y) • kernel (x₁-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*ν y) • kernel (x₂-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*μ y) • gradient (x₁-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*ν y) • gradient (x₂-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*μ y) • secondOperator (x₁-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*ν y) • secondOperator (x₂-y)) volume ∧
    HasFDerivAt f (∫y:Plane,(Γ*μ y) • gradient (x₁-y)) x₁ ∧
    HasFDerivAt k (∫y:Plane,(Γ*ν y) • gradient (x₂-y)) x₂ ∧
    HasFDerivAt (fderiv ℝ f) (∫y:Plane,(Γ*μ y) • secondOperator (x₁-y)) x₁ ∧
    HasFDerivAt (fderiv ℝ k) (∫y:Plane,(Γ*ν y) • secondOperator (x₂-y)) x₂ ∧
    ‖fderiv ℝ f x₁-fderiv ℝ k x₂‖≤
      |Γ| *((2/ell^3)*‖(x₁-center μ)-(x₂-center ν)‖+(88/ell^4)*(variance μ+variance ν)) ∧
    ‖fderiv ℝ (fderiv ℝ f) x₁-fderiv ℝ (fderiv ℝ k) x₂‖≤
      |Γ| *((6/ell^4)*‖(x₁-center μ)-(x₂-center ν)‖+(176/ell^5)*(variance μ+variance ν)) := by
  dsimp only
  have hμ:=averages hμTop hμpos hμmass hr hell hfar hμcarrier x₁ hx₁
  have hν:=averages hνTop hνpos hνmass hr hell hfar hνcarrier x₂ hx₂
  have hGapμ : ∀ᵐy∂(volume:Measure Plane),(Γ*μ y)≠0→ell/2≤‖x₁-y‖ :=
    hμ.2.2.2.1.mono fun y hy hn=>hy (fun hz=>hn (by rw [hz,mul_zero]))
  have hGapν : ∀ᵐy∂(volume:Measure Plane),(Γ*ν y)≠0→ell/2≤‖x₂-y‖ :=
    hν.2.2.2.1.mono fun y hy hn=>hy (fun hz=>hn (by rw [hz,mul_zero]))
  have hDμ:=OffSourceKernelIntegral.hasFDerivAt (hμ.1.const_mul Γ) aemeasurable_id (half_pos hell) hGapμ
  have hDν:=OffSourceKernelIntegral.hasFDerivAt (hν.1.const_mul Γ) aemeasurable_id (half_pos hell) hGapν
  have hGradμ : fderiv ℝ (canonicalVelocity (fun y=>Γ*μ y)) x₁=
      ∫y:Plane,(Γ*μ y) • gradient (x₁-y) := hDμ.2.2.fderiv
  have hGradν : fderiv ℝ (canonicalVelocity (fun y=>Γ*ν y)) x₂=
      ∫y:Plane,(Γ*ν y) • gradient (x₂-y) := hDν.2.2.fderiv
  have hHμ:=hessian_at (hμ.1.const_mul Γ) (half_pos hell) hGapμ
  have hHν:=hessian_at (hν.1.const_mul Γ) (half_pos hell) hGapν
  have hGpoint:=TwoCenterMaterialGradientDifference.kernel_gradient_bound hell hx₁ hx₂
  have hHpoint:=KernelSecondDifference.norm_secondOperator_sub_le hell hx₁ hx₂
  have hG := three_errors _ _ _ _ hμ.2.2.2.2.2.2.1 hGpoint hν.2.2.2.2.2.2.1
  have hH := three_errors _ _ _ _ hμ.2.2.2.2.2.2.2 hHpoint hν.2.2.2.2.2.2.2
  refine ⟨hμ.2.1,hν.2.1,hμ.2.2.1,hν.2.2.1,hDμ.1,hDν.1,hDμ.2.1,hDν.2.1,
    hHμ.1,hHν.1,hDμ.2.2,hDν.2.2,hHμ.2,hHν.2,?_,?_⟩
  · rw [hGradμ,hGradν]
    simp only [mul_smul,integral_smul,←smul_sub,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hG (abs_nonneg Γ)).trans_eq (by ring)
  · rw [hHμ.2.fderiv,hHν.2.fderiv]
    simp only [mul_smul,integral_smul,←smul_sub,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hH (abs_nonneg Γ)).trans_eq (by ring)

end EulerLean.Patch.TwoCenterProbabilityKernelJetDifference

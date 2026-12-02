import EulerLean.Patch.TwoCenterProbabilityKernelJetDifference
import EulerLean.Patch.ClusterImpulse

/-!
# The actual full signed four-probability source comparison

Source PDF pp.47--48, second row of (5.12). The field below is literally
canonical velocity of the ENTIRE configuration, with strengths(+,+,-,-).
All four tags remain in every row; no diagonal or signed cancellation is
inserted. Each actual raw centroid and variance belongs to the original
probability density, with genuine closed carrier and endpoint separation.

Original L1/Top kernel integrability gives global canonical finite
linearity. Actual component DK/D2K rows and derivatives are derived first.
Active pole gaps give a genuine observer neighborhood, whose finite
intersection identifies the actual gradient with the component sum BEFORE
the Hessian is taken. The result retains each exact matched displacement
and the sum of BOTH configurations' actual four variances, in all orders.

No incoming jet, centroid/moment identity, radial profile, variance cap,
relative hierarchy envelope, phase, clock, crossing or PDE law is assumed.
The source-index hierarchy translation and coefficient summation remain
separate applications of these actual finite field estimates.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.FourProbabilitySourceJetDifference
open Set Filter MeasureTheory Euler CorrectedEnergyStatic KernelGradient KernelSecondOperator
open Vortex.ConfigurationField
open scoped Topology ENNReal

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

def field (Γ:ℝ) (μ:Fin 4→Plane→ℝ) : Plane→Plane :=
  canonicalVelocity (ClusterEnergy.vorticity (fun i=>Γ*strength i) μ)

private theorem differentiable_near {ω:Plane→ℝ} (hω:Integrable ω volume)
    {x:Plane} {d:ℝ} (hd:0<d)
    (hgap:∀ᵐy∂(volume:Measure Plane),ω y≠0→d≤‖x-y‖) :
    ∀ᶠz in 𝓝 x,DifferentiableAt ℝ (canonicalVelocity ω) z := by
  filter_upwards [Metric.ball_mem_nhds x (half_pos hd)] with z hz
  have hGapZ : ∀ᵐy∂(volume:Measure Plane),ω y≠0→d/2≤‖z-y‖ := by
    filter_upwards [hgap] with y hy hn
    have hzN : ‖x-z‖<d/2 := by simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz
    have hTri:=norm_sub_le_norm_sub_add_norm_sub x z y
    linarith only [hy hn,hzN,hTri]
  exact (OffSourceKernelIntegral.hasFDerivAt hω aemeasurable_id (half_pos hd) hGapZ).2.2.differentiableAt

private theorem sum_hessian (f:Fin 4→Plane→Plane) (H:Fin 4→Plane→L[ℝ](Plane→L[ℝ]Plane))
    (x:Plane) (hNear:∀i,∀ᶠz in 𝓝 x,DifferentiableAt ℝ (f i) z)
    (hH:∀i,HasFDerivAt (fderiv ℝ (f i)) (H i) x) :
    (fderiv ℝ (fun z=>∑i:Fin 4,f i z)=ᶠ[𝓝 x] (fun z=>∑i:Fin 4,fderiv ℝ (f i) z)) ∧
    HasFDerivAt (fderiv ℝ (fun z=>∑i:Fin 4,f i z)) (∑i:Fin 4,H i) x := by
  have hEq : fderiv ℝ (fun z=>∑i:Fin 4,f i z)=ᶠ[𝓝 x] (fun z=>∑i:Fin 4,fderiv ℝ (f i) z) := by
    filter_upwards [(Finset.univ.eventually_all).mpr (fun i _=>hNear i)] with z hz
    exact fderiv_fun_sum hz
  exact ⟨hEq,(HasFDerivAt.fun_sum (fun i _=>hH i)).congr_of_eventuallyEq hEq⟩

theorem bounds (μ ν:Fin 4→Plane→ℝ)
    (hμTop:∀i,MemLp (μ i) ⊤ volume) (hνTop:∀i,MemLp (ν i) ⊤ volume)
    (hμpos:∀i,∀ᵐy∂(volume:Measure Plane),0≤μ i y)
    (hνpos:∀i,∀ᵐy∂(volume:Measure Plane),0≤ν i y)
    (hμmass:∀i,(∫y:Plane,μ i y)=1) (hνmass:∀i,(∫y:Plane,ν i y)=1)
    {r ell:ℝ} (hr:0<r) (hell:0<ell) (hfar:4*r≤ell)
    (hμcarrier:∀i,∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center (μ i)) r→μ i y=0)
    (hνcarrier:∀i,∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center (ν i)) r→ν i y=0)
    (Γ:ℝ) (x₁ x₂:Plane) (hx₁:∀i,ell≤‖x₁-center (μ i)‖) (hx₂:∀i,ell≤‖x₂-center (ν i)‖) :
    (∀i:Fin 4,
      Integrable (fun y:Plane=>μ i y • y) volume ∧ Integrable (fun y:Plane=>ν i y • y) volume ∧
      Integrable (fun y:Plane=>μ i y*‖y-center (μ i)‖^2) volume ∧
      Integrable (fun y:Plane=>ν i y*‖y-center (ν i)‖^2) volume ∧
      Integrable (fun y:Plane=>(Γ*strength i*μ i y) • kernel (x₁-y)) volume ∧
      Integrable (fun y:Plane=>(Γ*strength i*ν i y) • kernel (x₂-y)) volume ∧
      Integrable (fun y:Plane=>(Γ*strength i*μ i y) • gradient (x₁-y)) volume ∧
      Integrable (fun y:Plane=>(Γ*strength i*ν i y) • gradient (x₂-y)) volume ∧
      Integrable (fun y:Plane=>(Γ*strength i*μ i y) • secondOperator (x₁-y)) volume ∧
      Integrable (fun y:Plane=>(Γ*strength i*ν i y) • secondOperator (x₂-y)) volume) ∧
    HasFDerivAt (field Γ μ) (∑i:Fin 4,∫y:Plane,(Γ*strength i*μ i y) • gradient (x₁-y)) x₁ ∧
    HasFDerivAt (field Γ ν) (∑i:Fin 4,∫y:Plane,(Γ*strength i*ν i y) • gradient (x₂-y)) x₂ ∧
    HasFDerivAt (fderiv ℝ (field Γ μ))
      (∑i:Fin 4,∫y:Plane,(Γ*strength i*μ i y) • secondOperator (x₁-y)) x₁ ∧
    HasFDerivAt (fderiv ℝ (field Γ ν))
      (∑i:Fin 4,∫y:Plane,(Γ*strength i*ν i y) • secondOperator (x₂-y)) x₂ ∧
    (fderiv ℝ (field Γ μ)=ᶠ[𝓝 x₁]
      (fun z=>∑i:Fin 4,fderiv ℝ (canonicalVelocity (fun y=>Γ*strength i*μ i y)) z)) ∧
    (fderiv ℝ (field Γ ν)=ᶠ[𝓝 x₂]
      (fun z=>∑i:Fin 4,fderiv ℝ (canonicalVelocity (fun y=>Γ*strength i*ν i y)) z)) ∧
    ‖field Γ μ x₁-field Γ ν x₂‖≤|Γ| *((1/ell^2)*(∑i:Fin 4,‖(x₁-center (μ i))-(x₂-center (ν i))‖)+
      (16/ell^3)*((∑i:Fin 4,variance (μ i))+(∑i:Fin 4,variance (ν i)))) ∧
    ‖fderiv ℝ (field Γ μ) x₁-fderiv ℝ (field Γ ν) x₂‖≤
      |Γ| *((2/ell^3)*(∑i:Fin 4,‖(x₁-center (μ i))-(x₂-center (ν i))‖)+
      (88/ell^4)*((∑i:Fin 4,variance (μ i))+(∑i:Fin 4,variance (ν i)))) ∧
    ‖fderiv ℝ (fderiv ℝ (field Γ μ)) x₁-fderiv ℝ (fderiv ℝ (field Γ ν)) x₂‖≤
      |Γ| *((6/ell^4)*(∑i:Fin 4,‖(x₁-center (μ i))-(x₂-center (ν i))‖)+
      (176/ell^5)*((∑i:Fin 4,variance (μ i))+(∑i:Fin 4,variance (ν i)))) := by
  let F:=fun i:Fin 4=>canonicalVelocity (fun y=>Γ*strength i*μ i y)
  let G:=fun i:Fin 4=>canonicalVelocity (fun y=>Γ*strength i*ν i y)
  have hμI (i:Fin 4):Integrable (μ i) volume :=
    (PairVariance.integrable_centered_moments (hμTop i) (hμcarrier i) (center (μ i))).1
  have hνI (i:Fin 4):Integrable (ν i) volume :=
    (PairVariance.integrable_centered_moments (hνTop i) (hνcarrier i) (center (ν i))).1
  have hFieldμ : field Γ μ=(fun z=>∑i:Fin 4,F i z) := by
    funext z
    rw [field,ClusterImpulse.canonical_vorticity _ _ (fun i=>memLp_one_iff_integrable.mpr (hμI i)) hμTop]
    apply Finset.sum_congr rfl
    intro i _
    simp only [F,canonicalVelocity,mul_smul,integral_smul]
  have hFieldν : field Γ ν=(fun z=>∑i:Fin 4,G i z) := by
    funext z
    rw [field,ClusterImpulse.canonical_vorticity _ _ (fun i=>memLp_one_iff_integrable.mpr (hνI i)) hνTop]
    apply Finset.sum_congr rfl
    intro i _
    simp only [G,canonicalVelocity,mul_smul,integral_smul]
  have hData (i:Fin 4):=TwoCenterProbabilityKernelJetDifference.bounds (hμTop i) (hνTop i)
    (hμpos i) (hνpos i) (hμmass i) (hνmass i) hr hell hfar (hμcarrier i) (hνcarrier i)
    (Γ*strength i) x₁ x₂ (hx₁ i) (hx₂ i)
  have hJets (i:Fin 4) :
      HasFDerivAt (F i) (∫y:Plane,(Γ*strength i*μ i y) • gradient (x₁-y)) x₁ ∧
      HasFDerivAt (G i) (∫y:Plane,(Γ*strength i*ν i y) • gradient (x₂-y)) x₂ ∧
      HasFDerivAt (fderiv ℝ (F i)) (∫y:Plane,(Γ*strength i*μ i y) • secondOperator (x₁-y)) x₁ ∧
      HasFDerivAt (fderiv ℝ (G i)) (∫y:Plane,(Γ*strength i*ν i y) • secondOperator (x₂-y)) x₂ := by
    rcases hData i with ⟨_,_,_,_,_,_,_,_,_,_,a,b,c,d,_,_⟩
    exact ⟨a,b,c,d⟩
  have hNearμ (i:Fin 4) : ∀ᶠz in 𝓝 x₁,DifferentiableAt ℝ (F i) z := by
    have hp:=ProbabilityInversePowerAverage.bound (hμTop i) (hμpos i) (hμmass i) hr hell hfar
      (hμcarrier i) x₁ (hx₁ i) 0 (by decide)
    exact differentiable_near ((hμI i).const_mul (Γ*strength i)) (half_pos hell)
      (hp.2.2.2.1.mono fun y hy hn=>hy (fun hz=>hn (by rw [hz,mul_zero])))
  have hNearν (i:Fin 4) : ∀ᶠz in 𝓝 x₂,DifferentiableAt ℝ (G i) z := by
    have hp:=ProbabilityInversePowerAverage.bound (hνTop i) (hνpos i) (hνmass i) hr hell hfar
      (hνcarrier i) x₂ (hx₂ i) 0 (by decide)
    exact differentiable_near ((hνI i).const_mul (Γ*strength i)) (half_pos hell)
      (hp.2.2.2.1.mono fun y hy hn=>hy (fun hz=>hn (by rw [hz,mul_zero])))
  have hFirstμ : HasFDerivAt (field Γ μ) (∑i:Fin 4,∫y:Plane,(Γ*strength i*μ i y) • gradient (x₁-y)) x₁ := by
    rw [hFieldμ]
    exact HasFDerivAt.fun_sum (fun i _=>(hJets i).1)
  have hFirstν : HasFDerivAt (field Γ ν) (∑i:Fin 4,∫y:Plane,(Γ*strength i*ν i y) • gradient (x₂-y)) x₂ := by
    rw [hFieldν]
    exact HasFDerivAt.fun_sum (fun i _=>(hJets i).2.1)
  have hSecondμ:=sum_hessian F _ x₁ hNearμ (fun i=>(hJets i).2.2.1)
  have hSecondν:=sum_hessian G _ x₂ hNearν (fun i=>(hJets i).2.2.2)
  rw [←hFieldμ] at hSecondμ
  rw [←hFieldν] at hSecondν
  have hAbs (i:Fin 4):|strength i|=1 := by fin_cases i <;> norm_num [strength]
  have hSum (A B:ℝ) :
      (∑i:Fin 4,|Γ*strength i| *(A*‖(x₁-center (μ i))-(x₂-center (ν i))‖+
        B*(variance (μ i)+variance (ν i))))=
      |Γ| *(A*(∑i:Fin 4,‖(x₁-center (μ i))-(x₂-center (ν i))‖)+
        B*((∑i:Fin 4,variance (μ i))+(∑i:Fin 4,variance (ν i)))) := by
    simp only [abs_mul,hAbs,mul_one,Finset.mul_sum,Finset.sum_add_distrib,mul_add]
  refine ⟨?_,hFirstμ,hFirstν,hSecondμ.2,hSecondν.2,hSecondμ.1,hSecondν.1,?_,?_,?_⟩
  · intro i
    rcases hData i with ⟨a,b,c,d,e,f,g,h,j,k,_,_,_,_,_,_⟩
    exact ⟨a,b,c,d,e,f,g,h,j,k⟩
  · rw [hFieldμ,hFieldν,←Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    rw [←hSum]
    apply Finset.sum_le_sum
    intro i _
    rcases TwoCenterProbabilityVelocityDifference.bounds (hμTop i) (hνTop i) (hμpos i) (hνpos i)
      (hμmass i) (hνmass i) hr hell hfar (hμcarrier i) (hνcarrier i)
      (Γ*strength i) x₁ x₂ (hx₁ i) (hx₂ i) with ⟨_,_,_,_,_,_,_,_,_,_,_,_,hb⟩
    exact hb
  · rw [hFieldμ,hFieldν,fderiv_fun_sum (fun i _=>(hJets i).1.differentiableAt),
      fderiv_fun_sum (fun i _=>(hJets i).2.1.differentiableAt),←Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    rw [←hSum]
    apply Finset.sum_le_sum
    intro i _
    exact (hData i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hSecondμ.2.fderiv,hSecondν.2.fderiv,←Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    rw [←hSum]
    apply Finset.sum_le_sum
    intro i _
    have heμ: fderiv ℝ (fderiv ℝ (F i)) x₁=∫y:Plane,(Γ*strength i*μ i y) • secondOperator (x₁-y) :=
      (hJets i).2.2.1.fderiv
    have heν: fderiv ℝ (fderiv ℝ (G i)) x₂=∫y:Plane,(Γ*strength i*ν i y) • secondOperator (x₂-y) :=
      (hJets i).2.2.2.fderiv
    rw [←heμ,←heν]
    exact (hData i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end EulerLean.Patch.FourProbabilitySourceJetDifference

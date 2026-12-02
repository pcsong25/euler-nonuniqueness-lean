import EulerLean.Patch.TwoCenterMaterialVelocityHessianDifference
import EulerLean.Patch.FiniteSourceGradientDifference

/-!
# All three actual finite signed source-comparison orders

Source PDF47--48, (5.12)--(5.13). Every member of an arbitrary finite
source set has a genuine SAME-radius AE Wiener profile, with its actual
source-specific scale, circulation, center and weighted graph distance.
Apply the actual component estimates before summing. The finite set may
include ALL four tags and may be empty; no sign cancellation is inserted.

Actual L1 membership and radius2a carriers imply differentiability on a
WHOLE observer neighborhood. Finite intersection of these neighborhoods
gives the gradient-of-sum identity there BEFORE its derivative is taken.
The second derivative is thus the true Hessian of the original finite
canonical field. All original K/DK/D2K rows are integrable, and every
spatial order retains exact relative displacement and graph distance.

No field jet, relative hierarchy envelope, coefficient sum, stage, phase,
clock reset, desired PDE bound or geometric callback is supplied. Those
remain later applications to actual stopped source histories.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.FiniteSourceVelocityHessianDifference
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier
open scoped Topology

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

private theorem differentiable_near_of_ae_chart {ρ a ell : ℝ} (hρ : 0≤ρ)
    (ha : 0<a) (hell : 0<ell) (hfar : 4*a≤ell) (Γ : ℝ) (b x : Plane)
    (hx : ell≤‖x-b‖) (g : Space ℤ) (hg : ‖g‖≤1/64) {μ : Plane→ℝ}
    (hμ : μ=ᵐ[volume] TranslatedRadialDensityPath.density a b
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g))) :
    ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ (canonicalVelocity (fun y=>Γ*μ y)) z := by
  let R:=WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)
  have hR : Continuous R := (WienerAreaChartGeometry.contDiff_one_radius hρ g).continuous
  have hJoint : Continuous (Function.uncurry (fun _ : Unit=>R)) := hR.comp continuous_snd
  have hI : Integrable μ volume :=
    (memLp_one_iff_integrable.mp
      (TranslatedRadialDensityPath.memLp (c:=fun _ : Unit=>b) ha hJoint () 1)).congr hμ.symm
  have hCarrier : ∀ᵐ y∂(volume:Measure Plane),y∉Metric.closedBall b (2*a)→μ y=0 := by
    filter_upwards [hμ] with y hy hout
    rw [hy]
    exact WienerPhysicalCentroid.physical_carrier ha
      (fun θ=>(WienerRadiusGeometry.radius_bounds hρ g hg θ).2) b y
      (by simpa only [mul_comm] using hout)
  filter_upwards [Metric.ball_mem_nhds x (by positivity : 0<ell/4)] with z hz
  have hGap : ∀ᵐ y∂(volume:Measure Plane),(Γ*μ y)≠0→ell/4≤‖z-y‖ := by
    filter_upwards [hCarrier] with y hy hactive
    have hyB : y∈Metric.closedBall b (2*a) := by
      by_contra hout
      exact hactive (by rw [hy hout,mul_zero])
    have hyN:=Metric.mem_closedBall.mp hyB
    rw [dist_eq_norm] at hyN
    have hzN:=Metric.mem_ball.mp hz
    rw [dist_eq_norm,norm_sub_rev] at hzN
    have hTri₁:=norm_sub_le_norm_sub_add_norm_sub x z b
    have hTri₂:=norm_sub_le_norm_sub_add_norm_sub z y b
    linarith only [hx,hyN,hzN,hTri₁,hTri₂,hfar]
  exact (OffSourceKernelIntegral.hasFDerivAt (hI.const_mul Γ) aemeasurable_id
    (by positivity : 0<ell/4) hGap).2.2.differentiableAt

private theorem hasFDerivAt_fderiv_sum {J : Type*} (S : Finset J) (f : J→Plane→Plane)
    (x : Plane) (hNear : ∀j∈S,∀ᶠ z in 𝓝 x,DifferentiableAt ℝ (f j) z)
    (hD : ∀j∈S,DifferentiableAt ℝ (fderiv ℝ (f j)) x) :
    HasFDerivAt (fderiv ℝ (fun z=>∑j∈S,f j z))
      (∑j∈S,fderiv ℝ (fderiv ℝ (f j)) x) x := by
  have hEq : fderiv ℝ (fun z=>∑j∈S,f j z)=ᶠ[𝓝 x]
      (fun z=>∑j∈S,fderiv ℝ (f j) z) := by
    filter_upwards [(S.eventually_all).mpr hNear] with z hz
    exact fderiv_fun_sum hz
  exact (HasFDerivAt.fun_sum (fun j hj=>(hD j hj).hasFDerivAt)).congr_of_eventuallyEq hEq

theorem bounds {J : Type*} (S : Finset J)
    (ρ β a ell Γ : J→ℝ) (b₁ b₂ : J→Plane) (x₁ x₂ : Plane)
    (hρ : ∀j∈S,0≤ρ j) (hβ : ∀j∈S,0≤β j)
    (ha : ∀j∈S,0<a j) (hell : ∀j∈S,0<ell j) (hfar : ∀j∈S,4*a j≤ell j)
    (hx₁ : ∀j∈S,ell j≤‖x₁-b₁ j‖) (hx₂ : ∀j∈S,ell j≤‖x₂-b₂ j‖)
    (g h : J→Space ℤ) (hg : ∀j∈S,‖g j‖≤1/64) (hh : ∀j∈S,‖h j‖≤1/64)
    (hgHigh : ∀j∈S,WienerProjections.low (g j)=0)
    (hgReal : ∀j∈S,WienerReality.reality (g j)=g j)
    (hhHigh : ∀j∈S,WienerProjections.low (h j)=0)
    (hhReal : ∀j∈S,WienerReality.reality (h j)=h j)
    (hSum : ∀j∈S,Summable (fun m=>weight (β j) 1 m*
      ‖coefficients (weight (ρ j) 1) (g j-h j) m‖))
    (μ ν : J→Plane→ℝ)
    (hμ : ∀j (hj:j∈S),μ j=ᵐ[volume] TranslatedRadialDensityPath.density (a j) (b₁ j)
      (WienerRadialChart.radius (hρ j hj) (WienerAreaChart.coordinate (hρ j hj) (g j))))
    (hν : ∀j (hj:j∈S),ν j=ᵐ[volume] TranslatedRadialDensityPath.density (a j) (b₂ j)
      (WienerRadialChart.radius (hρ j hj) (WienerAreaChart.coordinate (hρ j hj) (h j)))) :
    let f:=fun x:Plane=>∑j∈S,canonicalVelocity (fun y=>Γ j*μ j y) x
    let k:=fun x:Plane=>∑j∈S,canonicalVelocity (fun y=>Γ j*ν j y) x
    let D:=fun j=>wienerNorm (β j) 1 (coefficients (weight (ρ j) 1) (g j-h j))
    (∀j∈S,
      Integrable (fun y:Plane=>(Γ j*μ j y) • kernel (x₁-y)) volume ∧
      Integrable (fun y:Plane=>(Γ j*ν j y) • kernel (x₂-y)) volume ∧
      Integrable (fun y:Plane=>(Γ j*μ j y) • KernelGradient.gradient (x₁-y)) volume ∧
      Integrable (fun y:Plane=>(Γ j*ν j y) • KernelGradient.gradient (x₂-y)) volume ∧
      Integrable (fun y:Plane=>(Γ j*μ j y) • KernelSecondOperator.secondOperator (x₁-y)) volume ∧
      Integrable (fun y:Plane=>(Γ j*ν j y) • KernelSecondOperator.secondOperator (x₂-y)) volume) ∧
    DifferentiableAt ℝ f x₁ ∧ DifferentiableAt ℝ k x₂ ∧
    DifferentiableAt ℝ (fderiv ℝ f) x₁ ∧ DifferentiableAt ℝ (fderiv ℝ k) x₂ ∧
    ‖f x₁-k x₂‖≤∑j∈S,|Γ j| *((4/(ell j)^2)*‖(x₁-b₁ j)-(x₂-b₂ j)‖+
      (4224*(a j)^2/(ell j)^3)*D j) ∧
    ‖fderiv ℝ f x₁-fderiv ℝ k x₂‖≤∑j∈S,|Γ j| *((16/(ell j)^3)*‖(x₁-b₁ j)-(x₂-b₂ j)‖+
      (4224*(a j)^2/(ell j)^4)*D j) ∧
    ‖fderiv ℝ (fderiv ℝ f) x₁-fderiv ℝ (fderiv ℝ k) x₂‖≤
      ∑j∈S,|Γ j| *((96/(ell j)^4)*‖(x₁-b₁ j)-(x₂-b₂ j)‖+
        (8448*(a j)^2/(ell j)^5)*D j) := by
  dsimp only
  classical
  let F:=fun j z=>canonicalVelocity (fun y=>Γ j*μ j y) z
  let K:=fun j z=>canonicalVelocity (fun y=>Γ j*ν j y) z
  have hH (j:J) (hj:j∈S):=TwoCenterMaterialVelocityHessianDifference.hessian_bound_of_ae_charts
    (hρ j hj) (hβ j hj) (ha j hj) (hell j hj) (hfar j hj) (Γ j)
    (b₁ j) (b₂ j) x₁ x₂ (hx₁ j hj) (hx₂ j hj) (g j) (h j) (hg j hj) (hh j hj)
    (hgHigh j hj) (hgReal j hj) (hhHigh j hj) (hhReal j hj) (hSum j hj) (hμ j hj) (hν j hj)
  have hV (j:J) (hj:j∈S):=TwoCenterMaterialVelocityHessianDifference.velocity_bound_of_ae_charts
    (hρ j hj) (hβ j hj) (ha j hj) (hell j hj) (hfar j hj) (Γ j)
    (b₁ j) (b₂ j) x₁ x₂ (hx₁ j hj) (hx₂ j hj) (g j) (h j) (hg j hj) (hh j hj)
    (hgHigh j hj) (hgReal j hj) (hhHigh j hj) (hhReal j hj) (hSum j hj) (hμ j hj) (hν j hj)
  have hGrad:=FiniteSourceGradientDifference.gradient_bound S ρ β a ell Γ b₁ b₂ x₁ x₂
    hρ hβ ha hell hfar hx₁ hx₂ g h hg hh hgHigh hgReal hhHigh hhReal hSum μ ν hμ hν
  have hTail (j:J) (hj:j∈S) := (hH j hj).2.2.2.2.2.2
  have hF2:=hasFDerivAt_fderiv_sum S F x₁
    (fun j hj=>differentiable_near_of_ae_chart (hρ j hj) (ha j hj) (hell j hj)
      (hfar j hj) (Γ j) (b₁ j) x₁ (hx₁ j hj) (g j) (hg j hj) (hμ j hj))
    (fun j hj=>(hTail j hj).2.2.1)
  have hK2:=hasFDerivAt_fderiv_sum S K x₂
    (fun j hj=>differentiable_near_of_ae_chart (hρ j hj) (ha j hj) (hell j hj)
      (hfar j hj) (Γ j) (b₂ j) x₂ (hx₂ j hj) (h j) (hh j hj) (hν j hj))
    (fun j hj=>(hTail j hj).2.2.2.1)
  refine ⟨fun j hj=>⟨(hH j hj).1,(hH j hj).2.1,(hH j hj).2.2.1,
      (hH j hj).2.2.2.1,(hH j hj).2.2.2.2.1,(hH j hj).2.2.2.2.2.1⟩,
    hGrad.2.1,hGrad.2.2.1,hF2.differentiableAt,hK2.differentiableAt,?_,hGrad.2.2.2,?_⟩
  · rw [←Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj=>(hV j hj).2.2.2.2.2.2))
  · rw [hF2.fderiv,hK2.fderiv,←Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj=>(hTail j hj).2.2.2.2))

end EulerLean.Patch.FiniteSourceVelocityHessianDifference

import EulerLean.Patch.TwoCenterMaterialGradientDifference
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Actual finite signed source-gradient comparison

Source PDF47--48, (5.12)--(5.13). Apply the actual single-source comparison
to EVERY member of a genuine finite source set before summing. The set
may be an inclusive hierarchy product with ALL four tags; no diagonal or
sign cancellation is inserted. Original signed canonical component fields
and all original K/DK rows are retained. Both finite fields are genuinely
differentiable before their Frechet derivatives are identified with the
finite sums. The resulting sum keeps every actual source-observer
displacement and weighted centered-graph distance. No hierarchy envelope,
field/derivative certificate, relative forcing or geometric callback is
an input. Coarse coefficient summation and coupled dynamics remain later
applications; this theorem changes no physical scale, clock or phase.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.FiniteSourceGradientDifference
open Set MeasureTheory Euler WeightedWienerSpace CircularMultiplier

theorem gradient_bound {J : Type*} (S : Finset J)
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
      Integrable (fun y:Plane=>(Γ j*ν j y) • KernelGradient.gradient (x₂-y)) volume) ∧
    DifferentiableAt ℝ f x₁ ∧ DifferentiableAt ℝ k x₂ ∧
    ‖fderiv ℝ f x₁-fderiv ℝ k x₂‖≤
      ∑j∈S,|Γ j| *((16/(ell j)^3)*‖(x₁-b₁ j)-(x₂-b₂ j)‖+
        (4224*(a j)^2/(ell j)^4)*D j) :=by
  dsimp only
  classical
  have hData (j:J) (hj:j∈S):=TwoCenterMaterialGradientDifference.gradient_bound_of_ae_charts
    (hρ j hj) (hβ j hj) (ha j hj) (hell j hj) (hfar j hj) (Γ j)
    (b₁ j) (b₂ j) x₁ x₂ (hx₁ j hj) (hx₂ j hj) (g j) (h j) (hg j hj) (hh j hj)
    (hgHigh j hj) (hgReal j hj) (hhHigh j hj) (hhReal j hj) (hSum j hj) (hμ j hj) (hν j hj)
  have hF (j:J) (hj:j∈S):DifferentiableAt ℝ (canonicalVelocity (fun y=>Γ j*μ j y)) x₁:=
    (hData j hj).2.2.2.2.1
  have hK (j:J) (hj:j∈S):DifferentiableAt ℝ (canonicalVelocity (fun y=>Γ j*ν j y)) x₂:=
    (hData j hj).2.2.2.2.2.1
  refine ⟨fun j hj=>⟨(hData j hj).1,(hData j hj).2.1,(hData j hj).2.2.1,
      (hData j hj).2.2.2.1⟩,DifferentiableAt.fun_sum hF,DifferentiableAt.fun_sum hK,?_⟩
  rw [fderiv_fun_sum hF,fderiv_fun_sum hK,←Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj=>(hData j hj).2.2.2.2.2.2))

end EulerLean.Patch.FiniteSourceGradientDifference

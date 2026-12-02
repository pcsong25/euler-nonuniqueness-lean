import EulerLean.Patch.CanonicalPairCompanionMaterialC1
import EulerLean.Patch.HierarchyExteriorHessian
import EulerLean.Patch.SeparatedCanonicalAllDerivatives
import EulerLean.Euler.ActiveTransportTransfer

/-!
# Actual companion spatial caps from original transported probabilities

Source PDF31--32,41--42. Keep the full complement of an arbitrary frozen
tag set P in the literal CanonicalPairCompanionMaterialC1.field. Original
canonical flow and tag transports derive current one/Top, positivity and
unit mass. An honest ACTIVE pole gap at the actual closed-time query
gives original signed K/DK/cubic row integrability and ambient spatial
smoothness. The genuine finite first derivative and its whole-neighborhood
identity precede the actual Hessian and sharp cardinality bounds.

No neutral cancellation, point-source replacement, incoming current norm,
desired spatial jet/cap, joint time smoothness or material law is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairCompanionSpatialBoundsC1
open Set Filter MeasureTheory Euler KernelGradient KernelSecondOperator
open scoped Topology ENNReal

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

theorem at_time {T:ℝ} {Ω:ℝ→Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀l,Flow.ExactTransportOn T (μ l) (μ₀ l) X)
    (h1:∀l,MemLp (μ₀ l) 1 volume) (hTop:∀l,MemLp (μ₀ l) ⊤ volume)
    (hpos:∀l,∀ᵐy∂(volume:Measure Plane),0≤μ₀ l y)
    (hmass:∀l,(∫y:Plane,μ₀ l y)=1)
    {Γ ell:ℝ} (hΓ:0≤Γ) (hell:0<ell)
    (ε:Fin 4→ℝ) (hε:∀l,|ε l|=1) (P:Finset (Fin 4))
    (t:ℝ) (ht:t∈Icc (0:ℝ) T) (x:Plane)
    (hgap:∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),μ l t y≠0→ell≤‖x-y‖) :
    let J:=Finset.univ\P
    let V:=CanonicalPairCompanionMaterialC1.field Γ ε μ P t
    (∀l∈J,MemLp (μ l t) 1 volume ∧ MemLp (μ l t) ⊤ volume ∧
      (∀ᵐy∂(volume:Measure Plane),0≤μ l t y) ∧ (∫y:Plane,μ l t y)=1 ∧
      Integrable (fun y:Plane=>((Γ*ε l)*μ l t y) • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>((Γ*ε l)*μ l t y) • fderiv ℝ kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>((Γ*ε l)*μ l t y) •
        antiLinear (2*Complex.I/(star (x-y))^3)) volume) ∧
    ContDiffAt ℝ (⊤:ℕ∞) V x ∧
    HasFDerivAt V (∑l∈J,(Γ*ε l) • fderiv ℝ (canonicalVelocity (μ l t)) x) x ∧
    (fderiv ℝ V=ᶠ[𝓝 x] (fun z=>∑l∈J,(Γ*ε l) • fderiv ℝ (canonicalVelocity (μ l t)) z)) ∧
    HasFDerivAt (fderiv ℝ V)
      (∑l∈J,(Γ*ε l) • fderiv ℝ (fderiv ℝ (canonicalVelocity (μ l t))) x) x ∧
    ‖fderiv ℝ V x‖≤(J.card:ℝ)*Γ/ell^2 ∧
    ‖fderiv ℝ (fderiv ℝ V) x‖≤(J.card:ℝ)*(2*Γ)/ell^3 := by
  let J:Finset (Fin 4):=Finset.univ\P
  let V:=CanonicalPairCompanionMaterialC1.field Γ ε μ P t
  have hCur1 (l:Fin 4):MemLp (μ l t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr l) (h1 l) t ht).1
  have hCurTop (l:Fin 4):MemLp (μ l t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr l) (hTop l) t ht).1
  have hProb (l:Fin 4):=ActiveTransportTransfer.properties_of_original_transport
    (hflow.inverse_at t ht) (htr l t ht) (memLp_one_iff_integrable.mp (h1 l)) (hpos l)
  have hMass (l:Fin 4):(∫y:Plane,μ l t y)=1:=(hProb l).2.2.trans (hmass l)
  have hG (l:Fin 4) (hl:l∈J):=HierarchyExteriorGradient.canonical_gradient_bound
    (hProb l).1 (hProb l).2.1 (hMass l) hell (hgap l hl)
  have hDK (l:Fin 4) (hl:l∈J):=OffSourceKernelIntegral.fderiv_eq_integral
    (hProb l).1 aemeasurable_id hell (hgap l hl)
  have hH (l:Fin 4) (hl:l∈J):=HierarchyExteriorHessian.canonical_hessian_bound
    (hProb l).1 (hProb l).2.1 (hMass l) hell (hgap l hl)
  have hSmooth (l:Fin 4) (hl:l∈J):ContDiffAt ℝ (⊤:ℕ∞) (canonicalVelocity (μ l t)) x:=
    (SeparatedCanonicalAllDerivatives.all_orders (hProb l).1 (hProb l).2.1
      (hMass l) hell (hgap l hl) 0).2.2.1
  have hField:V=(fun z=>∑l∈J,(Γ*ε l) • canonicalVelocity (μ l t) z):=rfl
  have hNear (l:Fin 4) (hl:l∈J):∀ᶠz in 𝓝 x,DifferentiableAt ℝ (canonicalVelocity (μ l t)) z:=by
    have hC1:ContDiffAt ℝ 1 (canonicalVelocity (μ l t)) x:=(hSmooth l hl).of_le
      (by exact_mod_cast (show (1:ℕ∞)≤⊤ from le_top))
    exact (hC1.eventually (by norm_num)).mono (fun z hz=>hz.differentiableAt (by norm_num))
  have hFirst:HasFDerivAt V (∑l∈J,(Γ*ε l) • fderiv ℝ (canonicalVelocity (μ l t)) x) x:=by
    rw [hField]
    exact HasFDerivAt.fun_sum (fun l hl=>
      ((hG l hl).2.2.1.differentiableAt.hasFDerivAt).const_smul (Γ*ε l))
  have hGerm:fderiv ℝ V=ᶠ[𝓝 x] (fun z=>∑l∈J,(Γ*ε l) • fderiv ℝ (canonicalVelocity (μ l t)) z):=by
    filter_upwards [(J.eventually_all).mpr hNear] with z hz
    rw [hField]
    simpa only [fderiv_const_smul_field,Finset.sum_apply,Pi.smul_apply] using
      fderiv_fun_sum (fun l hl=>(hz l hl).const_smul (Γ*ε l))
  have hSecond:HasFDerivAt (fderiv ℝ V)
      (∑l∈J,(Γ*ε l) • fderiv ℝ (fderiv ℝ (canonicalVelocity (μ l t))) x) x:=by
    apply (HasFDerivAt.fun_sum (fun l hl=>
      ((hH l hl).2.1.differentiableAt.hasFDerivAt).const_smul (Γ*ε l))).congr_of_eventuallyEq hGerm
  have hAbs (l:Fin 4):‖Γ*ε l‖=Γ:=by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hΓ,hε l,mul_one]
  refine ⟨?_,?_,hFirst,hGerm,hSecond,?_,?_⟩
  · intro l hl
    refine ⟨hCur1 l,hCurTop l,(hProb l).2.1,hMass l,?_,?_,?_⟩
    · convert! (hG l hl).1.smul (Γ*ε l) using 1
      ext y
      simp only [Pi.smul_apply,mul_smul]
    · convert! (hDK l hl).1.smul (Γ*ε l) using 1
      ext y
      simp only [Pi.smul_apply,id_eq,mul_smul]
    · convert! (hH l hl).1.smul (Γ*ε l) using 1
      ext y
      simp only [Pi.smul_apply,mul_smul]
  · change ContDiffAt ℝ (⊤:ℕ∞) V x
    rw [hField]
    exact ContDiffAt.sum (fun l hl=>(hSmooth l hl).const_smul (Γ*ε l))
  · rw [hFirst.fderiv]
    calc
      _≤∑l∈J,Γ*(ell⁻¹^2):=(norm_sum_le _ _).trans (Finset.sum_le_sum (fun l hl=>by
        rw [norm_smul,hAbs]
        exact mul_le_mul_of_nonneg_left (hG l hl).2.2.2 hΓ))
      _=(J.card:ℝ)*Γ/ell^2:=by
        simp only [Finset.sum_const,nsmul_eq_mul,inv_pow,div_eq_mul_inv]
        rw [mul_assoc]
  · rw [hSecond.fderiv]
    calc
      _≤∑l∈J,Γ*(2/ell^3):=(norm_sum_le _ _).trans (Finset.sum_le_sum (fun l hl=>by
        rw [norm_smul,hAbs]
        exact mul_le_mul_of_nonneg_left (hH l hl).2.2 hΓ))
      _=(J.card:ℝ)*(2*Γ)/ell^3:=by
        simp only [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
        ring

end EulerLean.Patch.CanonicalPairCompanionSpatialBoundsC1

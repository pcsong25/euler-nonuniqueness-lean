import EulerLean.Patch.WienerPhysicalDensityFlow
import EulerLean.Patch.PrescribedExteriorC0RegularFlow

/-!
# The actual Wiener physical density supplies a flow before transport

The ORIGINAL signed radial density keeps the eta-squared physical clock.
Existing null-boundary density proofs derive its genuine L1/L3/top
memberships, strong paths and finite uniform bounds. Spatially smooth
prescribed stream slices, actual closed-time Hessian continuity and ONE
common compact scalar carrier then construct the SAME explicit physical
forward/inverse maps under continuous time dependence.

All-label ODE/inverse identities and the MP invertible RLF are conclusions.
No density transport, contour equation, field/flow oracle, time derivative
of the stream, or new density is assumed. Source PDF pp.82--86; boundary
transport and identification with an original patch remain separate.
-/

noncomputable section
namespace EulerLean.Patch.WienerPhysicalDensityFlowC0
open Set Filter MeasureTheory Euler
open scoped Topology ENNReal
local notation "E" => WeightedWienerSpace.Space ℤ

theorem regularFlow {ρ ε η T:ℝ} (hρ:0<ρ) (hη:0<η) {g:ℝ→E} {c:ℝ→Plane}
    (hg:ContinuousOn g (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
    (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖<1/64) (hT:0<T)
    {P:ℝ×Plane→ℝ} {K:Set Plane} (hK:IsCompact K)
    (hs:∀τ∈Icc (0:ℝ) (η^2*T),∀x∉K,P (τ,x)=0)
    (hP:∀τ∈Icc (0:ℝ) (η^2*T),ContDiff ℝ (⊤:ℕ∞) (fun x=>P (τ,x)))
    (hH:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>P (p.1,x))) p.2)
      (Icc (0:ℝ) (η^2*T) ×ˢ univ)):
    let ω:=WienerPhysicalDensityFlow.density hρ.le ε η g c
    let u:=PrescribedPatchWeakTransport.drift ω (StreamTestDerivatives.streamTest P)
    let X:=IntervalContinuousFlow.forward (η^2*T) u
    let Y:=IntervalContinuousFlow.inverse (η^2*T) u
    Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) u X Y ∧
      (Continuous (fun p:Icc (0:ℝ) (η^2*T)×Plane=>X p.1 p.2) ∧
       Continuous (fun p:Icc (0:ℝ) (η^2*T)×Plane=>Y p.1 p.2)) ∧
      (∀x,ContDiff ℝ 1 (fun t=>X t x)) ∧
      (∀x,X 0 x=x) ∧
      ∀τ∈Icc (0:ℝ) (η^2*T),∀x,HasDerivAt (fun s=>X s x) (u τ (X τ x)) τ ∧
        Y τ (X τ x)=x ∧ X τ (Y τ x)=x := by
  let :Fact ((1:ENNReal)≤3):=⟨by norm_num⟩
  exact PrescribedExteriorC0RegularFlow.regularFlow (mul_pos (sq_pos_of_pos hη) hT)
    hK hs hP hH
    (fun τ hτ=>WienerPhysicalDensityFlow.memLp_density hρ hη hg hsmall τ hτ 1)
    (fun τ hτ=>WienerPhysicalDensityFlow.memLp_density hρ hη hg hsmall τ hτ 3)
    (fun τ hτ=>WienerPhysicalDensityFlow.memLp_density hρ hη hg hsmall τ hτ ⊤)
    (WienerPhysicalDensityFlow.continuous_toLp_density hρ hη hg hc hsmall (by norm_num))
    (WienerPhysicalDensityFlow.continuous_toLp_density hρ hη hg hc hsmall (by norm_num))
    (WienerPhysicalDensityFlow.uniform_norm_bound hρ hη hg hsmall)

end EulerLean.Patch.WienerPhysicalDensityFlowC0

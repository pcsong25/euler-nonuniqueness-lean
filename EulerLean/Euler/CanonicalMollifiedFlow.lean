import EulerLean.Euler.VelocityMollification
import EulerLean.Euler.CanonicalTrajectory
import EulerLean.Euler.CanonicalDivergence

/-!
# Actual smooth mollified flows from prescribed vorticity classes

One vorticity representative has strong L¹/L³ paths and genuine per-time
L∞ membership with a uniform finite real L¹+L∞ norm bound. The actual
canonical convolution is then jointly continuous and bounded. Its spatial
distributional divergence, including the kernel origin, is proved in
CanonicalDivergence. Spatial mollification therefore has an actual bounded
derivative, trace zero, and the constructed invertible measure-preserving
regular Lagrangian flow. No velocity, flow, or Jacobian oracle is assumed.
The prescribed vorticity is not asserted to solve Euler, and approximation
convergence and measure preservation of the unmollified flow remain separate.
-/

noncomputable section

namespace EulerLean.Euler.CanonicalMollifiedFlow

open Set MeasureTheory PDE.Analysis.ODE
open scoped ENNReal Topology

def field (ρ : Plane → ℝ) (ω : ℝ → Plane → ℝ) : ℝ → Plane → Plane :=
  VelocityMollification.velocity ρ (fun t => canonicalVelocity (ω t))

section Vorticity

variable {ω : ℝ → Plane → ℝ} {ρ : Plane → ℝ} {M : ℝ}
  (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
  (h1 : StrongLpPath ω 1 le_rfl volume)
  (h3 : StrongLpPath ω 3 (by norm_num) volume)
  (hTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) ⊤ volume)
  (hM : ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M)

include hρ hc h1 h3 hTop hM

/-- The field assumptions needed for smooth-flow existence follow from the
actual vorticity paths and norms, with the explicit derivative constant. -/
theorem isC1FieldOn :
    IsC1FieldOn (field ρ ω)
      (VelocityMollification.derivative ρ (fun t => canonicalVelocity (ω t))) 0 1
      (VelocityMollification.derivativeBound ρ ((2 * Real.pi + 1) * M)) := by
  have hM₀ : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
    (hM 0 (by norm_num))
  exact VelocityMollification.isC1FieldOn hρ hc
    (continuousOn_canonicalVelocity_spacetime h1 h3 hTop) (by positivity)
    (fun t ht x => norm_canonicalVelocity_le_uniform_one_top
      (h1.memLp t ht) (hTop t ht) (hM t ht) x)

omit hM in
/-- Trace zero is obtained from the actual canonical weak-divergence theorem
and the translated smooth kernel. There is no off-origin restriction. -/
theorem trace_derivative_eq_zero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    LinearMap.trace ℝ Plane
      (VelocityMollification.derivative ρ (fun s => canonicalVelocity (ω s)) t x).toLinearMap = 0 := by
  apply VelocityMollification.trace_derivative_eq_zero (v := fun s => canonicalVelocity (ω s)) hρ hc
    (continuousOn_canonicalVelocity_spacetime h1 h3 hTop) ht
  intro ψ hψ hcψ
  exact (isCanonicalVelocity_of_memLp_one_three h1.memLp h3.memLp).spatial_distributionally_divergenceFree
    h1.memLp t ht hψ hcψ

omit h3 in
/-- The actual canonical norm estimate also controls the mollified speed.
The kernel need not yet have probability normalization. -/
theorem norm_field_le (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    ‖field ρ ω t x‖ ≤ ((2 * Real.pi + 1) * M) * ∫ y : Plane, ‖ρ y‖ := by
  exact VelocityMollification.norm_velocity_le hρ hc
    (fun s hs z => norm_canonicalVelocity_le_uniform_one_top
      (h1.memLp s hs) (hTop s hs) (hM s hs) z) ht x

/-- Both directions of the actual mollified flow preserve Lebesgue measure. -/
theorem measurePreserving_flowOn {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    MeasurePreserving (flowOn (field ρ ω) 0 1 s t) volume volume := by
  exact SmoothFlowMeasure.measurePreserving_flowOn
    (isC1FieldOn hρ hc h1 h3 hTop hM)
    (trace_derivative_eq_zero hρ hc h1 h3 hTop) hs ht

/-- The genuine smooth approximating velocity has a constructed invertible
regular Lagrangian flow, with all-label C¹ trajectories and explicit inverse. -/
theorem isInvertibleRegularLagrangianFlow :
    Flow.IsInvertibleRegularLagrangianFlow (field ρ ω)
      (SmoothRegularFlow.forward (field ρ ω)) (SmoothRegularFlow.inverse (field ρ ω)) := by
  exact SmoothRegularFlow.isInvertibleRegularLagrangianFlow
    (isC1FieldOn hρ hc h1 h3 hTop hM)
    (trace_derivative_eq_zero hρ hc h1 h3 hTop)

end Vorticity

end EulerLean.Euler.CanonicalMollifiedFlow

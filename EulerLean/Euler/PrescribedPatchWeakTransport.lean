import EulerLean.Euler.FlowWeakTransport
import EulerLean.Euler.RegularFlowStrongTransport
import EulerLean.Euler.RegularFlowFieldCongruence

/-!
# Actual weak difference equation for two patches in one prescribed exterior

Source PDF pp.26–27 and 86, the relative vorticity equation preceding the
projected velocity equation in the proof of Lemma3.4. The vorticities here
are SIGNED normalized vorticities, so their actual self velocities are the
paper's unnormalized K convolutions and their physical curls are 2π times
these vorticities. A signed disk ε μ is represented by ω=ε μ.

Actual measure-preserving RLFs and exact transport from one bounded L1
datum give genuine strong L1/L3 density paths. These supply measurability
of the actual canonical convolutions; conserved norms give finite speeds.
A true smooth compact exterior field then supplies all hypotheses of the
already proved pathwise weak-transport theorem. Only after both tested
densities are integrable are their identities subtracted and the common
initial term cancelled. The relative self-velocity cross flux is literal.

This is a temporal distributional prerequisite on [0,1]. No global curl-free
condition is imposed on the compact exterior extension. No individual
self velocity is assumed globally L2, and no projected relative velocity
PDE, energy law, analytic-contour identification or uniqueness is claimed.
The positive +(2π)^(-1)K*div(curl(V) w) term of the subsequent projected
velocity equation is neither removed nor postulated by this scalar leaf.
-/

noncomputable section
namespace EulerLean.Euler.PrescribedPatchWeakTransport
open Set MeasureTheory
open scoped ENNReal Topology

def drift (ω : ℝ → Plane → ℝ) (V : ℝ × Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  canonicalVelocity (ω t) x + V (t,x)

/-- Weak transport is derived from the actual active-patch flow. -/
theorem weak_transport {ω : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {V : ℝ × Plane → Plane} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow (drift ω V) X Y)
    (htransport : Flow.ExactTransport ω ν X)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume)
    (hω : AEStronglyMeasurable (Function.uncurry ω) WeakEquation.spacetimeVolume)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hcV : HasCompactSupport V) :
    HasWeakTransportWithInitial ω ν (drift ω V) := by
  have h3 : MemLp ν 3 volume := by
    simpa using Flow.RegularFlowStrongTransport.memLp_of_one_top h1 hTop (by norm_num : (1 : ℝ) ≤ 3)
  have hω1 : StrongLpPath ω 1 le_rfl volume :=
    ⟨fun t ht => (Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h1 t ht).1,
      Flow.RegularFlowStrongTransport.continuous_toLp_one hflow.on_unit htransport h1⟩
  have hω3 : StrongLpPath ω 3 (by norm_num) volume :=
    ⟨fun t ht => (Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h3 t ht).1,
      Flow.RegularFlowStrongTransport.continuous_toLp_three hflow.on_unit htransport h1 hTop⟩
  have hCurrentTop (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (ω t) ⊤ volume :=
    (Invariants.memLp_and_eLpNorm_at_every_time hflow htransport hTop t ht).1
  have hcanon := aestronglyMeasurable_canonicalVelocity_spacetime hω1 hω3 hCurrentTop
  have hcanonB : ∀ᵐ z ∂WeakEquation.spacetimeVolume,
      ‖canonicalVelocity (ω z.1) z.2‖ ≤ canonicalVelocityBoundConstant 3 *
        ((eLpNorm ν 1 volume).toReal + (eLpNorm ν 3 volume).toReal) := by
    rw [Flow.spacetimeVolume_eq_restrictedTime_prod]
    apply Flow.ae_spacetime_bound_of_ae_slices (u := fun t x => canonicalVelocity (ω t) x) hcanon
    intro t ht
    have hN1 := Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h1 t ht
    have hN3 := Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h3 t ht
    have h3eq : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
    exact Filter.Eventually.of_forall fun x => norm_canonicalVelocity_le_of_norms_le
      (by norm_num : (2 : ℝ) < 3) hN1.1 (by simpa only [h3eq] using hN3.1)
      (by rw [h3eq,hN1.2,hN3.2]) x
  obtain ⟨B,hB⟩ := hcV.exists_bound_of_continuous hV.continuous
  have hB0 : 0 ≤ B := (norm_nonneg (V (0,0))).trans (hB (0,0))
  have hU0 : 0 ≤ canonicalVelocityBoundConstant 3 *
      ((eLpNorm ν 1 volume).toReal + (eLpNorm ν 3 volume).toReal) + B :=
    add_nonneg (mul_nonneg (canonicalVelocityBoundConstant_pos 3).le
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) hB0
  apply hasWeakTransportWithInitial_of_flow hflow htransport hω
    (memLp_one_iff_integrable.mp h1) (hcanon.add hV.continuous.aestronglyMeasurable) hU0
  filter_upwards [hcanonB] with z hz
  exact (norm_add_le _ _).trans (add_le_add hz (hB z))



/-- Actual weak difference density, with the self-velocity difference kept in the cross flux. -/
def relativeDensity (ω₁ ω₂ : ℝ → Plane → ℝ) (u₁ u₂ : ℝ → Plane → Plane)
    (V : ℝ × Plane → Plane) (ψ : ℝ × Plane → ℝ) (z : ℝ × Plane) : ℝ :=
  (ω₁ z.1 z.2 - ω₂ z.1 z.2) * fderiv ℝ ψ z (1,0) +
    fderiv ℝ ψ z (0, (ω₁ z.1 z.2 - ω₂ z.1 z.2) • (u₁ z.1 z.2 + V z) +
      ω₂ z.1 z.2 • (u₁ z.1 z.2 - u₂ z.1 z.2))

/-- Exact full-spacetime derivative algebra; no derivative is assigned to a rough density. -/
theorem relativeDensity_eq_sub (ω₁ ω₂ : ℝ → Plane → ℝ) (u₁ u₂ : ℝ → Plane → Plane)
    (V : ℝ × Plane → Plane) (ψ : ℝ × Plane → ℝ) (z : ℝ × Plane) :
    relativeDensity ω₁ ω₂ u₁ u₂ V ψ z =
      transportDensity ω₁ (fun t x => u₁ t x + V (t,x)) ψ z -
        transportDensity ω₂ (fun t x => u₂ t x + V (t,x)) ψ z := by
  have hflux : (ω₁ z.1 z.2 - ω₂ z.1 z.2) • (u₁ z.1 z.2 + V z) +
      ω₂ z.1 z.2 • (u₁ z.1 z.2 - u₂ z.1 z.2) =
      ω₁ z.1 z.2 • (u₁ z.1 z.2 + V z) - ω₂ z.1 z.2 • (u₂ z.1 z.2 + V z) := by
    module
  unfold relativeDensity transportDensity
  rw [hflux, show ((0:ℝ), ω₁ z.1 z.2 • (u₁ z.1 z.2 + V z) -
      ω₂ z.1 z.2 • (u₂ z.1 z.2 + V z)) =
      ω₁ z.1 z.2 • ((0:ℝ), u₁ z.1 z.2 + V z) -
        ω₂ z.1 z.2 • ((0:ℝ), u₂ z.1 z.2 + V z) by simp,
    map_sub, map_smul, map_smul]
  simp only [smul_eq_mul, Prod.eta]
  ring


/-- Subtraction occurs only after both tested transport densities are genuinely integrable.
The common initial boundary term cancels exactly. -/
theorem tested_difference_of_transport
    {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {u₁ u₂ : ℝ → Plane → Plane} {V : ℝ × Plane → Plane}
    (h₁ : HasWeakTransportWithInitial ω₁ ν (fun t x => u₁ t x + V (t,x)))
    (h₂ : HasWeakTransportWithInitial ω₂ ν (fun t x => u₂ t x + V (t,x)))
    {ψ : ℝ × Plane → ℝ} (hψ : IsInitialTransportTest ψ) :
    Integrable (relativeDensity ω₁ ω₂ u₁ u₂ V ψ) WeakEquation.spacetimeVolume ∧
      (∫ z, relativeDensity ω₁ ω₂ u₁ u₂ V ψ z ∂WeakEquation.spacetimeVolume) = 0 := by
  have hA := h₁ ψ hψ
  have hB := h₂ ψ hψ
  have he : relativeDensity ω₁ ω₂ u₁ u₂ V ψ =
      fun z => transportDensity ω₁ (fun t x => u₁ t x + V (t,x)) ψ z -
        transportDensity ω₂ (fun t x => u₂ t x + V (t,x)) ψ z :=
    funext (relativeDensity_eq_sub ω₁ ω₂ u₁ u₂ V ψ)
  rw [he]
  refine ⟨hA.1.sub hB.1, ?_⟩
  rw [integral_sub hA.1 hB.1]
  linarith [hA.2.2,hB.2.2]

/-- The source relative vorticity equation follows from the two actual active-patch
flows with the SAME exterior field and the SAME initial datum. No weak transport,
speed bound, strong density path or desired relative equation is supplied. -/
theorem relative_transport
    {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {V : ℝ × Plane → Plane} {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ V) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ V) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁)
    (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume)
    (hω₁ : AEStronglyMeasurable (Function.uncurry ω₁) WeakEquation.spacetimeVolume)
    (hω₂ : AEStronglyMeasurable (Function.uncurry ω₂) WeakEquation.spacetimeVolume)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hcV : HasCompactSupport V)
    {ψ : ℝ × Plane → ℝ} (hψ : IsInitialTransportTest ψ) :
    Integrable (relativeDensity ω₁ ω₂ (fun t => canonicalVelocity (ω₁ t))
      (fun t => canonicalVelocity (ω₂ t)) V ψ) WeakEquation.spacetimeVolume ∧
      (∫ z, relativeDensity ω₁ ω₂ (fun t => canonicalVelocity (ω₁ t))
        (fun t => canonicalVelocity (ω₂ t)) V ψ z ∂WeakEquation.spacetimeVolume) = 0 :=
  tested_difference_of_transport
    (weak_transport hflow₁ htransport₁ h1 hTop hω₁ hV hcV)
    (weak_transport hflow₂ htransport₂ h1 hTop hω₂ hV hcV) hψ

end EulerLean.Euler.PrescribedPatchWeakTransport

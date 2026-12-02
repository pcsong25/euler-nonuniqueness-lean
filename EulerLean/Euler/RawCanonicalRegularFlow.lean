import EulerLean.Euler.RawPreflowWeakJacobian
import EulerLean.Euler.RawCanonicalDriftBounds
import EulerLean.Euler.BoundedSobolevRegularFlow

/-! Actual SAME-u RLF before transport of the raw weak Euler class.
Only the original raw joint-L2 vorticity, honest AE individual L1/Lq bounds
and SAME globally measurable velocity's AE canonical identity are inputs.
One derived joint Jacobian and original speed/divergence packet supply the
actual bounded Sobolev flow constructor internally. No complete evolution,
flow, transported density, strong vorticity time path or gradient is an input.
Global F displacement refers only to the inherited clamped representation. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.RawCanonicalRegularFlow
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem exists_regularFlow
    {w : Lp ℝ 2 WeakEquation.spacetimeVolume}
    {u : ℝ → Plane → Plane} {q M : ℝ}
    (hq : 3 ≤ q)
    (hum : StronglyMeasurable (Function.uncurry u))
    (hslices : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      (MemLp (fun x => w (t,x)) 1 volume ∧
        (eLpNorm (fun x => w (t,x)) 1 volume).toReal ≤ M) ∧
      (MemLp (fun x => w (t,x)) (ENNReal.ofReal q) volume ∧
        (eLpNorm (fun x => w (t,x)) (ENNReal.ofReal q) volume).toReal ≤ M))
    (hcanonical : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      u t =ᵐ[volume] canonicalVelocity (fun x => w (t,x))) :
    ∃ F Y : ℝ → Plane → Plane,
      Measurable (Function.uncurry F) ∧ StronglyMeasurable (Function.uncurry Y) ∧
      Flow.IsInvertibleRegularLagrangianFlow u F Y ∧
      (∀ R : ℝ, StrongLpPath Y 1 le_rfl (volume.restrict (Metric.ball (0 : Plane) R))) ∧
      (∀ᵐ x ∂volume, ∀ t : ℝ, ‖F t x - x‖ ≤ (2 * canonicalVelocityBoundConstant q * M)) ∧
      (∀ᵐ x ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, ‖F t x - x‖ ≤ (2 * canonicalVelocityBoundConstant q * M) * t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂volume, ‖Y t x - x‖ ≤ (2 * canonicalVelocityBoundConstant q * M) * t := by
  obtain ⟨a, hsection, hanorm, J, hJm, hu, hclass, hJ, hNI, hJB⟩ :=
    RawPreflowWeakJacobian.exists_joint_jacobian hq hum hslices hcanonical
  obtain ⟨hM, hspeed, hdiv⟩ :=
    RawCanonicalDriftBounds.speed_and_divergence hq hum hslices hcanonical
  have hU : 0 ≤ 2 * canonicalVelocityBoundConstant q * M :=
    mul_nonneg (mul_nonneg (by norm_num) (canonicalVelocityBoundConstant_pos q).le) hM
  exact BoundedSobolevRegularFlow.exists_regularFlow hU (by linarith) hu hspeed
    hJm.aestronglyMeasurable (hJ.mono fun _ ht => ⟨ht.1, ht.2.1⟩) hNI hdiv

end EulerLean.Euler.RawCanonicalRegularFlow

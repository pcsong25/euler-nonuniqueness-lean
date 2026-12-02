import EulerLean.Euler.RegularFlowStrongTransport
import EulerLean.Euler.IntervalCanonicalFieldRegularity
import EulerLean.Patch.ClusterVarianceDynamics

/-!
# Canonical regularity of an actual transported finite cluster

The original physical field can be arbitrary. The SAME flow transports
the finite signed sum of the components, so actual initial L1/L-infinity
data give conserved finite norms and strong L1/L3 classes. Consequently
the cluster's own canonical field has genuine joint continuity, a finite
global speed and an Osgood modulus. None of these conclusions is asserted
for the original physical field. No component support, current norm,
path continuity, or joint representative measurability is an input.

This is a bridge for localizing the exterior drift in the Section 7
arguments, not an Euler existence or source concentration theorem.
-/

noncomputable section
namespace EulerLean.Patch.TransportedClusterCanonicalRegularity

open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

theorem exactTransportOn {ι : Type*} [Fintype ι] {T : ℝ}
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    {X : ℝ → Plane → Plane}
    (ht : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X) :
    Flow.ExactTransportOn T (ClusterVarianceDynamics.clusterVorticity ε μ)
      (ClusterEnergy.vorticity ε μ₀) X := by
  intro t htTime
  filter_upwards [ae_all_iff.mpr (fun i => ht i t htTime)] with a ha
  simp only [ClusterVarianceDynamics.clusterVorticity, ClusterEnergy.vorticity, ha]

theorem source_field_inputs {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 ≤ T)
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume) :
    ContinuousOn (fun p : ℝ × Plane =>
      canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ p.1) p.2)
      (Icc (0 : ℝ) T ×ˢ univ) ∧
      ∃ U ≥ 0, ∃ Ao > 0, ∃ Co ≥ 0, 1 + 2 * U * T = Ao ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x,
          ‖canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x‖ ≤ U) ∧
        ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ Ao →
          ‖canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x -
            canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) y‖ ≤
              Co * Osgood.osgoodModulus Ao ‖x - y‖ := by
  let ν := ClusterVarianceDynamics.clusterVorticity ε μ
  let ν₀ := ClusterEnergy.vorticity ε μ₀
  have ht : Flow.ExactTransportOn T ν ν₀ X := exactTransportOn ε htransport
  have hν1 : MemLp ν₀ 1 volume := ClusterEnergy.memLp_vorticity ε μ₀ h1
  have hνTop : MemLp ν₀ ⊤ volume := ClusterEnergy.memLp_vorticity ε μ₀ hTop
  have hν3 : MemLp ν₀ 3 volume := by
    simpa using Flow.RegularFlowStrongTransport.memLp_of_one_top hν1 hνTop
      (by norm_num : (1 : ℝ) ≤ 3)
  have hcurrent (p : ℝ≥0∞) (hp : MemLp ν₀ p volume) (t : ℝ) (htime : t ∈ Icc (0 : ℝ) T) :=
    Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow ht hp t htime
  let M := (eLpNorm ν₀ 1 volume).toReal + (eLpNorm ν₀ ⊤ volume).toReal
  have hbound (t : ℝ) (htime : t ∈ Icc (0 : ℝ) T) :
      (eLpNorm (ν t) 1 volume).toReal + (eLpNorm (ν t) ⊤ volume).toReal ≤ M := by
    rw [(hcurrent 1 hν1 t htime).2, (hcurrent ⊤ hνTop t htime).2]
  exact IntervalCanonicalFieldRegularity.source_field_inputs hT
    (fun t ht => (hcurrent 1 hν1 t ht).1) (fun t ht => (hcurrent 3 hν3 t ht).1)
    (Flow.RegularFlowStrongTransport.continuous_toLp_one hflow ht hν1)
    (Flow.RegularFlowStrongTransport.continuous_toLp_three hflow ht hν1 hνTop)
    (fun t ht => (hcurrent ⊤ hνTop t ht).1) hbound

end EulerLean.Patch.TransportedClusterCanonicalRegularity

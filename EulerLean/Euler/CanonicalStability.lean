import EulerLean.Euler.CanonicalBounds
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Stability of the actual canonical convolution under strong vorticity convergence

Source: the canonical Biot–Savart passage in Section6.1, PDF pp.64–67.
These theorems concern actual integrals and genuine finite L¹/Lq norms.
They do not construct an Euler solution or replace the inverse-flow compactness
argument. Every real q>2 is allowed.
-/

namespace EulerLean.Euler

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Linearity is justified by actual pointwise absolute convergence. -/
theorem canonicalVelocity_sub {q : ℝ} (hq : 2 < q) {ω ν : Plane → ℝ}
    (hω1 : MemLp ω 1 volume) (hωq : MemLp ω (ENNReal.ofReal q) volume)
    (hν1 : MemLp ν 1 volume) (hνq : MemLp ν (ENNReal.ofReal q) volume) (x : Plane) :
    canonicalVelocity (fun y => ω y - ν y) x = canonicalVelocity ω x - canonicalVelocity ν x := by
  unfold canonicalVelocity
  simp_rw [sub_smul]
  exact integral_sub (integrable_vorticity_smul_kernel_of_two_lt hq hω1 hωq x)
    (integrable_vorticity_smul_kernel_of_two_lt hq hν1 hνq x)

/-- A uniform linear bound in the actual strong vorticity differences. -/
theorem norm_canonicalVelocity_sub_le {q : ℝ} (hq : 2 < q) {ω ν : Plane → ℝ}
    (hω1 : MemLp ω 1 volume) (hωq : MemLp ω (ENNReal.ofReal q) volume)
    (hν1 : MemLp ν 1 volume) (hνq : MemLp ν (ENNReal.ofReal q) volume) (x : Plane) :
    ‖canonicalVelocity ω x - canonicalVelocity ν x‖ ≤ canonicalVelocityBoundConstant q *
      ((eLpNorm (fun y => ω y - ν y) 1 volume).toReal +
        (eLpNorm (fun y => ω y - ν y) (ENNReal.ofReal q) volume).toReal) := by
  rw [← canonicalVelocity_sub hq hω1 hωq hν1 hνq x]
  exact norm_canonicalVelocity_le_of_norms_le hq (hω1.sub hν1) (hωq.sub hνq) le_rfl x

/-- The optimized source(6.5) estimate also applies to genuine differences. -/
theorem norm_canonicalVelocity_sub_le_interpolation_bound {q : ℝ} (hq : 2 < q)
    {ω ν : Plane → ℝ}
    (hω1 : MemLp ω 1 volume) (hωq : MemLp ω (ENNReal.ofReal q) volume)
    (hν1 : MemLp ν 1 volume) (hνq : MemLp ν (ENNReal.ofReal q) volume) (x : Plane) :
    ‖canonicalVelocity ω x - canonicalVelocity ν x‖ ≤ canonicalVelocityBoundConstant q *
      (eLpNorm (fun y => ω y - ν y) 1 volume).toReal ^ ((q - 2) / (2 * q - 2)) *
      (eLpNorm (fun y => ω y - ν y) (ENNReal.ofReal q) volume).toReal ^ (q / (2 * q - 2)) := by
  rw [← canonicalVelocity_sub hq hω1 hωq hν1 hνq x]
  exact norm_canonicalVelocity_le_interpolation_bound hq (hω1.sub hν1) (hωq.sub hνq) x

/-- Strong L¹ and Lq convergence gives uniform convergence of the actual
canonical velocity on the whole plane, along an arbitrary filter. -/
theorem tendstoUniformly_canonicalVelocity_of_strong_vorticity
    {ι : Type*} {l : Filter ι} {q : ℝ} (hq : 2 < q)
    {ω : ι → Plane → ℝ} {ν : Plane → ℝ}
    (hω1 : ∀ i, MemLp (ω i) 1 volume)
    (hωq : ∀ i, MemLp (ω i) (ENNReal.ofReal q) volume)
    (hν1 : MemLp ν 1 volume) (hνq : MemLp ν (ENNReal.ofReal q) volume)
    (h1 : Tendsto (fun i => (eLpNorm (fun y => ω i y - ν y) 1 volume).toReal) l (𝓝 0))
    (hqq : Tendsto (fun i => (eLpNorm (fun y => ω i y - ν y) (ENNReal.ofReal q) volume).toReal) l (𝓝 0)) :
    TendstoUniformly (fun i => canonicalVelocity (ω i)) (canonicalVelocity ν) l := by
  have hsmall : Tendsto (fun i => canonicalVelocityBoundConstant q *
      ((eLpNorm (fun y => ω i y - ν y) 1 volume).toReal +
        (eLpNorm (fun y => ω i y - ν y) (ENNReal.ofReal q) volume).toReal)) l (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (h1.add hqq).const_mul (canonicalVelocityBoundConstant q)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hsmall.eventually (gt_mem_nhds hε)] with i hi x
  rw [dist_eq_norm, norm_sub_rev]
  exact (norm_canonicalVelocity_sub_le hq (hω1 i) (hωq i) hν1 hνq x).trans_lt hi

end EulerLean.Euler

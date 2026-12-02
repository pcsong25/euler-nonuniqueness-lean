import EulerLean.Patch.ClusterImpulse
import EulerLean.Vortex.SourceOffsetProjection

/-! Signed internal centroid-error cancellation, source printed77.
Only actual L1/Top rows are needed. The fixed signs are (+,+,-,-),
and the whole internal error retains all three companion patches.
No variance, mass, support, chart, flow or current-zero premise is added. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceOffsetInternalCancellation
open MeasureTheory Vortex.ConfigurationField Vortex.SourceOffsetProjection
open scoped ENNReal

theorem loff_internal_error_eq_zero {μ : Fin 4 → Plane → ℝ}
    (h1 : ∀ i, MemLp (μ i) 1 volume) (hTop : ∀ i, MemLp (μ i) ⊤ volume) :
    Loff (fun i => ClusterImpulse.internalError strength μ i) = 0 := by
  let e : Fin 4 → Plane := fun i => ClusterImpulse.internalError strength μ i
  have hSigned := ClusterImpulse.linear_impulse strength μ h1 hTop
  have hCancel : e 0 + e 1 - e 2 - e 3 = 0 := by
    simpa [e, strength, Fin.sum_univ_four, sub_eq_add_neg, add_assoc] using hSigned
  change Loff e = 0
  rw [Loff_apply, hCancel, zero_div]

end EulerLean.Patch.SourceOffsetInternalCancellation

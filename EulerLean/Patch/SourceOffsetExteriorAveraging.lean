import EulerLean.Patch.CentroidAveragingError
import EulerLean.Patch.CorrectedEnergyStatic
import EulerLean.Vortex.SourceOffsetProjection

/-! Exterior averaging after the signed internal cancellation.
Source printed75,(7.1);77: actual unit-mass centroids eliminate the affine term.
This fixed-time lemma keeps all four literal variances and proves weighted
integrability before estimating the signed midpoint offset. It supplies
no variance bound, transported centroid jet or simultaneous stop. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceOffsetExteriorAveraging
open MeasureTheory Vortex.SourceOffsetProjection
open scoped ENNReal

theorem norm_loff_average_le {μ : Fin 4 → Plane → ℝ} {V : Plane → Plane}
    {r H : ℝ} (hr : 0 < r)
    (hTop : ∀ i, MemLp (μ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i x)
    (hmass : ∀ i, (∫ x : Plane, μ i x) = 1)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (∫ z : Plane, μ i z • z) r → μ i x = 0)
    (hV : ∀ i x, ‖x - (∫ z : Plane, μ i z • z)‖ < 2*r → ContDiffAt ℝ 2 V x)
    (hH : ∀ i x, ‖x - (∫ z : Plane, μ i z • z)‖ < 2*r →
      ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ H) :
    (∀ i, Integrable (fun x : Plane => μ i x • (V x - V (∫ z : Plane, μ i z • z))) volume) ∧
    ‖Loff (fun i => ∫ x : Plane, μ i x • (V x - V (∫ z : Plane, μ i z • z)))‖ ≤
      (H/2) * ∑ i, CorrectedEnergyStatic.variance (μ i) := by
  have hError (i : Fin 4) := CentroidAveragingError.exterior_centroid_error
    hr (hTop i) (hpos i) (hmass i) (hs i) (hV i) (hH i)
  refine ⟨fun i => (hError i).1, ?_⟩
  let e : Fin 4 → Plane := fun i =>
    ∫ x : Plane, μ i x • (V x - V (∫ z : Plane, μ i z • z))
  have hi (i : Fin 4) : ‖e i‖ ≤ H * CorrectedEnergyStatic.variance (μ i) := by
    simpa only [e, CorrectedEnergyStatic.variance, CorrectedEnergyStatic.center] using (hError i).2
  have hsum : ‖e 0 + e 1 - e 2 - e 3‖ ≤ ‖e 0‖ + ‖e 1‖ + ‖e 2‖ + ‖e 3‖ :=
    ((norm_sub_le (e 0 + e 1 - e 2) (e 3)).trans
      (add_le_add (norm_sub_le (e 0 + e 1) (e 2)) le_rfl)).trans
        (add_le_add (add_le_add (norm_add_le (e 0) (e 1)) le_rfl) le_rfl)
  change ‖Loff e‖ ≤ _
  rw [Loff_apply, norm_div]
  norm_num only [Complex.norm_ofNat]
  simp only [Fin.sum_univ_four]
  nlinarith only [hsum, hi 0, hi 1, hi 2, hi 3]

end EulerLean.Patch.SourceOffsetExteriorAveraging

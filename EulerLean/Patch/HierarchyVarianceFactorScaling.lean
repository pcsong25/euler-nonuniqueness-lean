import EulerLean.Patch.SpatialDensityMoments
import EulerLean.Patch.HierarchyNthSourceGradientClock

/-! Exact eight-variance factor under probability normalization.
Source printed23,(3.11);75,(7.1). Genuine physical first and square rows
precede actual centroid and variance dilation. Both four-tag sums remain
literal. No probability, nonnegativity, variance bound or PDE is assumed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyVarianceFactorScaling
open MeasureTheory Euler CorrectedEnergyStatic CanonicalSpatialRescaling

theorem variance_factor_dilation (q L : ℝ) (n : ℕ)
    (μ : Fin 2 → Fin 4 → Plane → ℝ)
    (hFirst : ∀ h i, Integrable (fun x : Plane => μ h i x • x) volume)
    (hSquare : ∀ h i, Integrable
      (fun x : Plane => μ h i x * ‖x - center (μ h i)‖^2) volume) :
    let d := Scales.d q L n
    let ν := fun h i => density d 1 (μ h i)
    (∀ h i, Integrable (fun x : Plane => ν h i x * ‖x - center (ν h i)‖^2) volume ∧
      variance (ν h i) = (d⁻¹)^2 * variance (μ h i)) ∧
    (∑ i : Fin 4, variance (ν 1 i)) + (∑ i : Fin 4, variance (ν 0 i)) =
      (Scales.eta q L n)^2 * HierarchyNthSourceGradientClock.varianceFactor q L n (μ 0) (μ 1) := by
  dsimp only
  let d := Scales.d q L n
  let η := Scales.eta q L n
  have hScale (h : Fin 2) (i : Fin 4) :=
    SpatialDensityMoments.variance (Scales.d_pos q L n) (hFirst h i) (hSquare h i)
  refine ⟨hScale, ?_⟩
  have hCoeff : η^2 / (Scales.a q L n)^2 = (d⁻¹)^2 := by
    dsimp only [η, d, Scales.a]
    field_simp [(Scales.d_pos q L n).ne', (Scales.eta_pos q L n).ne']
  have hSum (h : Fin 2) :
      (∑ i : Fin 4, variance (density d 1 (μ h i))) = (d⁻¹)^2 * ∑ i : Fin 4, variance (μ h i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => (hScale h i).2)
  rw [hSum 1, hSum 0, ←hCoeff]
  dsimp only [HierarchyNthSourceGradientClock.varianceFactor]
  ring

end EulerLean.Patch.HierarchyVarianceFactorScaling

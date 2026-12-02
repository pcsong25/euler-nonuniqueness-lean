import EulerLean.Patch.WienerGalerkinInitialCurve
import EulerLean.Patch.WienerFiniteRadiusLift
import EulerLean.Patch.WienerRadiusCompact

/-!
# Genuine initial Galerkin projections at arbitrary analytic radii

Source PDF86--87, preparation for nonzero-graph analytic restart. The
finite high-band projection agrees with the full finite Fourier mask on
an actual high state. Certified compact radius restriction therefore
gives convergence of the WHOLE sequence of projected initial states at
EVERY pair of strictly nested radii, with an explicit exponential error.
Physical coefficients are preserved, rather than identifying weighted
models with different radii. No disk initial value is imposed.

The radius-zero initial finite state can be lifted back to its original
positive radius: it is exactly the finite projection of the original
state. Contractivity gives a genuine initial norm bound independent of
the cutoff. These are initial-data approximation results; nonlinear
confinement, the radius-parametric contour limit and continuation are
separate. No private proof or frozen module is changed.
-/

noncomputable section
namespace EulerLean.Patch.WienerGalerkinInitialProjection
open Set Filter WeightedWienerSpace WienerProjections WienerFiniteHighBand WienerRadiusCompact
open WienerRadiusRestriction WienerFiniteRadiusLift CircularMultiplier
open scoped Topology
local notation "E" => Space ℤ

theorem frequency_projection (N : ℕ) (g : E) (hHigh : low g=0) :
    mask (FourierAnalyticTail.frequencySet N : Set ℤ) g=projection N g := by
  apply lp.ext
  funext m
  rw [projection_apply,mask_apply,mask_apply]
  by_cases hm : m∈FourierAnalyticTail.frequencySet N
  · by_cases hh : 2≤|(m:ℝ)|
    · have hb : m∈band N := Finset.mem_filter.mpr ⟨hm,hh⟩
      simp only [indicator_of_mem hm,indicator_of_mem hb]
    · have hl : m∈lowSet := by
        by_contra hn
        exact hh ((mem_high_iff m).mp hn)
      have hz : g m=0 := by
        have he := congrArg (fun f : E => f m) hHigh
        simpa only [low,WienerProjections.operator_apply,mask_apply,indicator_of_mem hl,
          lp.coeFn_zero,Pi.zero_apply] using he
      have hb : m∉band N := fun h => hh (Finset.mem_filter.mp h).2
      simp only [indicator_of_mem hm,indicator_of_notMem hb,hz]
  · have hb : m∉band N := fun h => hm (Finset.mem_filter.mp h).1
    simp only [indicator_of_notMem hm,indicator_of_notMem hb]

theorem projected_restriction_error {ρ σ : ℝ} (hrs : ρ≤σ) (N : ℕ) (g : E)
    (hHigh : low g=0) :
    ‖projection N (radiusOperator hrs 1 g)-radiusOperator hrs 1 g‖≤
      Real.exp ((ρ-σ)*N)*‖g‖ := by
  have hh := ((radiusOperator hrs 1-approximation hrs 1 N).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right (norm_difference_le hrs 1 N) (norm_nonneg g))
  change ‖radiusOperator hrs 1 g-approximation hrs 1 N g‖≤_ at hh
  have hEq : approximation hrs 1 N g=projection N (radiusOperator hrs 1 g) := by
    simp only [approximation,ContinuousLinearMap.comp_apply,finiteProjection_eq_mask,
      WienerProjections.operator_apply]
    exact frequency_projection N _ (WienerChartRadiusCompatibility.preserves_high hrs g hHigh)
  rw [hEq] at hh
  simpa only [norm_sub_rev] using hh

theorem projected_restriction_tendsto {ρ σ : ℝ} (hrs : ρ<σ) (g : E)
    (hHigh : low g=0) :
    Tendsto (fun N : ℕ => projection N (radiusOperator hrs.le 1 g)) atTop
      (𝓝 (radiusOperator hrs.le 1 g)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun N => projected_restriction_error hrs.le N g hHigh)
    (by simpa only [zero_mul] using (FourierAnalyticTail.tendsto_tail_factor hrs).mul_const ‖g‖)

theorem physical_coefficients {ρ σ : ℝ} (hrs : ρ≤σ) (N : ℕ) (g : E) :
    coefficients (weight ρ 1) (projection N (radiusOperator hrs 1 g))=
      truncate N (coefficients (weight σ 1) g) := by
  rw [coefficients_projection,physical_coefficients_radiusOperator]

theorem lift_projected_restriction {σ : ℝ} (hσ : 0≤σ) (N : ℕ) (g : E) :
    lift σ N (projection N (radiusOperator hσ 1 g))=projection N g := by
  apply WeightedWienerAlgebra.coefficients_injective (weight_pos σ 1)
  rw [coefficients_lift,coefficients_projection,physical_coefficients_radiusOperator,
    truncate_idempotent,coefficients_projection]

theorem initial_norm_bound {σ : ℝ} (hσ : 0≤σ) (N : ℕ) (g : E) :
    ‖lift σ N (projection N (radiusOperator hσ 1 g))‖≤‖g‖ := by
  rw [lift_projected_restriction hσ N g]
  exact norm_projection_le N g

end EulerLean.Patch.WienerGalerkinInitialProjection

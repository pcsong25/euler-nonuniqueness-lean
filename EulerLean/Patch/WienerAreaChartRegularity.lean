/-
Higher-order regularity of the SAME actual area chart, source PDF84.
The originally selected radial shape is ONLY known in W1. The literal
low area correction gains one derivative by its actual finite support,
so a W2 high input gives H in W2. The W1-only small-root uniqueness theorem
then identifies that SAME shape with the proved inverse-series candidate.
Thus the original shape is genuinely W2, with norm<=33/8 times the high
input W2 norm. W1 input norm<=1/64 is the only smallness assumption.
No higher-order shape, inverse identity, selected chart, or desired
regularity estimate is supplied as an assumption. Analytic dependence,
higher-order differences and contour time evolution remain separate.
-/
import EulerLean.Patch.WienerAreaChartGeometry
import EulerLean.Patch.AreaInverseUniqueness

noncomputable section
namespace EulerLean.Patch.WienerAreaChartRegularity
open WeightedWienerSpace WienerProjections WienerLowChart WienerLowChartStability
open WienerAreaChart WienerAreaChartGeometry CircularMultiplier WienerNormalRemainder WienerLogDifference
local notation "E" => Space ℤ
variable {ρ : ℝ} (hρ : 0 ≤ ρ)

theorem area_first_order (g : E) (hg : ‖g‖ ≤ 1/64) (hhigh : low g=0) :
    Summable (fun m => weight ρ 1 m*‖areaCoefficients hρ g m‖) ∧
      wienerNorm ρ 1 (areaCoefficients hρ g) ≤ (19/16:ℝ)*‖g‖ ∧
      wienerNorm ρ 1 (areaCoefficients hρ g) ≤ 1/8 := by
  have hs := summable_coefficients (weight_pos ρ 1) (area hρ (coordinate hρ g))
  have he : wienerNorm ρ 1 (areaCoefficients hρ g)=‖area hρ (coordinate hρ g)‖ :=
    (norm_eq_wienerNorm ρ 1 _).symm
  have hb : ‖area hρ (coordinate hρ g)‖ ≤ ‖g‖+12*‖g‖^2 := by
    rw [area_eq_input_add_correction hρ g hg hhigh]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (correction_bound hρ g hg hhigh))
  have hsq := mul_le_mul_of_nonneg_right hg (norm_nonneg g)
  refine ⟨hs,?_,?_⟩ <;> rw [he]
  · nlinarith only [hb,hsq]
  · nlinarith only [hb,hsq,hg]

theorem radial_first_order (g : E) (hg : ‖g‖ ≤ 1/64) :
    Summable (fun m => weight ρ 1 m*‖radialCoefficients hρ g m‖) ∧
      wienerNorm ρ 1 (radialCoefficients hρ g) ≤ (9/4:ℝ)*‖g‖ ∧
      wienerNorm ρ 1 (radialCoefficients hρ g) ≤ 1/2 := by
  have hv := coordinate_spec hρ g hg
  have hvsmall : ‖coordinate hρ g‖ ≤ 1/16 := by linarith only [hv.1,hg]
  have hs := summable_coefficients (weight_pos ρ 1) (shape hρ (coordinate hρ g))
  have he : wienerNorm ρ 1 (radialCoefficients hρ g)=‖shape hρ (coordinate hρ g)‖ :=
    (norm_eq_wienerNorm ρ 1 _).symm
  have hb := (shape_bounds hρ (coordinate hρ g) hvsmall).1
  refine ⟨hs,?_,?_⟩ <;> rw [he]
  · linarith only [hb,hv.1]
  · linarith only [hb,hv.1,hg]

theorem correction_second_order (g : E) (hg : ‖g‖ ≤ 1/64) (hhigh : low g=0) :
    Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) (correction hρ g) m‖) ∧
      wienerNorm ρ 2 (coefficients (weight ρ 1) (correction hρ g)) ≤ 24*‖g‖^2 := by
  have hh := low_gain_derivative (ρ:=ρ) 1 (correction hρ g) (correction_low hρ g)
  refine ⟨hh.1,?_⟩
  have hb := mul_le_mul_of_nonneg_left (correction_bound hρ g hg hhigh) (by norm_num : (0:ℝ)≤2)
  exact hh.2.trans (by nlinarith only [hb])

theorem area_second_order (g : E) (hg : ‖g‖ ≤ 1/64) (hhigh : low g=0)
    (hg2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) g m‖)) :
    Summable (fun m => weight ρ 2 m*‖areaCoefficients hρ g m‖) ∧
      wienerNorm ρ 2 (areaCoefficients hρ g) ≤
        wienerNorm ρ 2 (coefficients (weight ρ 1) g)+24*‖g‖^2 ∧
      wienerNorm ρ 2 (areaCoefficients hρ g) ≤
        (11/8:ℝ)*wienerNorm ρ 2 (coefficients (weight ρ 1) g) := by
  have hC := correction_second_order hρ g hg hhigh
  have hA := weighted_add (weight ρ 2) (fun m => (weight_pos ρ 2 m).le) _ _ hg2 hC.1
  rw [← area_coefficients_decomposition hρ g hg hhigh] at hA
  have hb : wienerNorm ρ 2 (areaCoefficients hρ g) ≤
      wienerNorm ρ 2 (coefficients (weight ρ 1) g)+24*‖g‖^2 :=
    hA.2.trans (add_le_add le_rfl hC.2)
  have hle : ‖g‖ ≤ wienerNorm ρ 2 (coefficients (weight ρ 1) g) := by
    rw [norm_eq_wienerNorm ρ 1]
    exact (summable_lower (k:=1) hg2).2
  have hsq := mul_le_mul_of_nonneg_right hg (norm_nonneg g)
  exact ⟨hA.1,hb,by nlinarith only [hb,hle,hsq]⟩

theorem radial_eq_inverse (g : E) (hg : ‖g‖ ≤ 1/64) (hhigh : low g=0)
    (hg2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) g m‖)) :
    radialCoefficients hρ g=AreaInverseSeries.candidate (areaCoefficients hρ g) := by
  have hR := radial_first_order hρ g hg
  have hA1 := area_first_order hρ g hg hhigh
  have hA2 := area_second_order hρ g hg hhigh hg2
  exact (AreaInverseUniqueness.candidate_eq_of_area hρ hR.1 hA2.1 hA1.2.2 hR.2.2
    (areaCoefficients_eq hρ g).symm).symm

theorem radial_second_order (g : E) (hg : ‖g‖ ≤ 1/64) (hhigh : low g=0)
    (hg2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) g m‖)) :
    Summable (fun m => weight ρ 2 m*‖radialCoefficients hρ g m‖) ∧
      wienerNorm ρ 2 (radialCoefficients hρ g) ≤
        (33/8:ℝ)*wienerNorm ρ 2 (coefficients (weight ρ 1) g) := by
  have hA1 := area_first_order hρ g hg hhigh
  have hA2 := area_second_order hρ g hg hhigh hg2
  have hR := AreaInverseSeries.candidate_bounds hρ hA2.1 hA1.2.2
  rw [← radial_eq_inverse hρ g hg hhigh hg2] at hR
  exact ⟨hR.2.1,hR.2.2.2.trans (by nlinarith only [hA2.2.2])⟩

end EulerLean.Patch.WienerAreaChartRegularity

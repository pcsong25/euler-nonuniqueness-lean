/-
Actual tame differences for the SAME area chart, source PDF84.
The literal low correction gains a derivative because its actual support
is finite. The area difference has W1 bound13/8*D and W2 bound
rawD2+40*S1*D. The proved inverse difference transfers these to the SAME
original radial graph: W1<=3D and W2<=2rawD2+89*S2*D.
Every weighted difference is genuinely summable before comparison; only
both input W1 norms<=1/64 are small. No higher-order chart, graph
regularity or tame difference is assumed, and no contour PDE is asserted.
-/
import EulerLean.Patch.WienerAreaChartRegularity
import EulerLean.Patch.AreaInverseDifference

noncomputable section
namespace EulerLean.Patch.WienerAreaChartDifference
open WeightedWienerSpace WienerProjections WienerLowChart WienerLowChartStability
open WienerAreaChart WienerAreaChartGeometry WienerAreaChartRegularity
open CircularMultiplier WienerNormalRemainder WienerLogDifference
local notation "E" => Space ℤ
variable {ρ : ℝ} (hρ : 0 ≤ ρ)

theorem correction_difference_gain (g h : E) (hg : ‖g‖ ≤ 1/64) (hh : ‖h‖ ≤ 1/64)
    (hgl : low g=0) (hhl : low h=0) :
    Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) (correction hρ g-correction hρ h) m‖) ∧
      wienerNorm ρ 2 (coefficients (weight ρ 1) (correction hρ g-correction hρ h)) ≤
        40*(‖g‖+‖h‖)*‖g-h‖ := by
  have hlow : low (correction hρ g-correction hρ h)=correction hρ g-correction hρ h := by
    rw [map_sub,correction_low,correction_low]
  have hh' := low_gain_derivative (ρ:=ρ) 1 (correction hρ g-correction hρ h) hlow
  refine ⟨hh'.1,hh'.2.trans ?_⟩
  nlinarith only [correction_difference hρ g h hg hh hgl hhl]

theorem area_difference_first_order (g h : E) (hg : ‖g‖ ≤ 1/64) (hh : ‖h‖ ≤ 1/64)
    (hgl : low g=0) (hhl : low h=0) :
    Summable (fun m => weight ρ 1 m*‖(areaCoefficients hρ g-areaCoefficients hρ h) m‖) ∧
      wienerNorm ρ 1 (areaCoefficients hρ g-areaCoefficients hρ h) ≤ (13/8:ℝ)*‖g-h‖ := by
  have hA := weighted_sub (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _
    (area_first_order hρ g hg hgl).1 (area_first_order hρ h hh hhl).1
  have he : wienerNorm ρ 1 (areaCoefficients hρ g-areaCoefficients hρ h)=
      ‖area hρ (coordinate hρ g)-area hρ (coordinate hρ h)‖ := by
    rw [areaCoefficients,areaCoefficients,← coefficients_sub,← norm_eq_wienerNorm]
  have hv : area hρ (coordinate hρ g)-area hρ (coordinate hρ h)=
      (g-h)+(correction hρ g-correction hρ h) := by
    rw [area_eq_input_add_correction hρ g hg hgl,area_eq_input_add_correction hρ h hh hhl]
    abel
  have hb := norm_add_le (g-h) (correction hρ g-correction hρ h)
  have hc := correction_difference hρ g h hg hh hgl hhl
  have hs : ‖g‖+‖h‖ ≤ (1/32:ℝ) := by linarith only [hg,hh]
  have hsd := mul_le_mul_of_nonneg_right hs (norm_nonneg (g-h))
  refine ⟨hA,?_⟩
  rw [he,hv]
  nlinarith only [hb,hc,hsd]

theorem area_difference_second_order (g h : E) (hg : ‖g‖ ≤ 1/64) (hh : ‖h‖ ≤ 1/64)
    (hgl : low g=0) (hhl : low h=0)
    (hg2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    (hh2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) h m‖)) :
    Summable (fun m => weight ρ 2 m*‖(areaCoefficients hρ g-areaCoefficients hρ h) m‖) ∧
      wienerNorm ρ 2 (areaCoefficients hρ g-areaCoefficients hρ h) ≤
        wienerNorm ρ 2 (coefficients (weight ρ 1) (g-h))+40*(‖g‖+‖h‖)*‖g-h‖ := by
  have hd := weighted_sub (weight ρ 2) (fun m => (weight_pos ρ 2 m).le) _ _ hg2 hh2
  rw [← coefficients_sub] at hd
  have hc := correction_difference_gain hρ g h hg hh hgl hhl
  have hA := weighted_add (weight ρ 2) (fun m => (weight_pos ρ 2 m).le) _ _ hd hc.1
  have he : areaCoefficients hρ g-areaCoefficients hρ h=coefficients (weight ρ 1) (g-h)+
      coefficients (weight ρ 1) (correction hρ g-correction hρ h) := by
    rw [area_coefficients_decomposition hρ g hg hgl,area_coefficients_decomposition hρ h hh hhl]
    simp only [coefficients_sub]
    abel
  rw [he]
  exact ⟨hA.1,hA.2.trans (add_le_add le_rfl hc.2)⟩

theorem radial_difference_first_order (g h : E) (hg : ‖g‖ ≤ 1/64) (hh : ‖h‖ ≤ 1/64) :
    Summable (fun m => weight ρ 1 m*‖(radialCoefficients hρ g-radialCoefficients hρ h) m‖) ∧
      wienerNorm ρ 1 (radialCoefficients hρ g-radialCoefficients hρ h) ≤ 3*‖g-h‖ := by
  have hV := coordinate_spec hρ g hg
  have hW := coordinate_spec hρ h hh
  have hs := weighted_sub (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _
    (radial_first_order hρ g hg).1 (radial_first_order hρ h hh).1
  have he : wienerNorm ρ 1 (radialCoefficients hρ g-radialCoefficients hρ h)=
      ‖shape hρ (coordinate hρ g)-shape hρ (coordinate hρ h)‖ := by
    rw [radialCoefficients,radialCoefficients,WienerRadialChart.shapeCoefficients,WienerRadialChart.shapeCoefficients,
      ← coefficients_sub,← norm_eq_wienerNorm]
    rfl
  have hshape := shape_difference hρ (coordinate hρ g) (coordinate hρ h)
    (by linarith only [hV.1,hg]) (by linarith only [hW.1,hh])
  refine ⟨hs,?_⟩
  rw [he]
  nlinarith only [hshape,coordinate_difference hρ g h hg hh]

theorem radial_difference_second_order (g h : E) (hg : ‖g‖ ≤ 1/64) (hh : ‖h‖ ≤ 1/64)
    (hgl : low g=0) (hhl : low h=0)
    (hg2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    (hh2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) h m‖)) :
    Summable (fun m => weight ρ 2 m*‖(radialCoefficients hρ g-radialCoefficients hρ h) m‖) ∧
      wienerNorm ρ 2 (radialCoefficients hρ g-radialCoefficients hρ h) ≤
        2*wienerNorm ρ 2 (coefficients (weight ρ 1) (g-h))+
          89*(wienerNorm ρ 2 (coefficients (weight ρ 1) g)+wienerNorm ρ 2 (coefficients (weight ρ 1) h))*‖g-h‖ := by
  have hG1 := area_first_order hρ g hg hgl
  have hH1 := area_first_order hρ h hh hhl
  have hG2 := area_second_order hρ g hg hgl hg2
  have hH2 := area_second_order hρ h hh hhl hh2
  have hD := AreaInverseDifference.tame_difference hρ hG2.1 hH2.1 hG1.2.2 hH1.2.2
  rw [← radial_eq_inverse hρ g hg hgl hg2,← radial_eq_inverse hρ h hh hhl hh2] at hD
  have hAD1 := area_difference_first_order hρ g h hg hh hgl hhl
  have hAD2 := area_difference_second_order hρ g h hg hh hgl hhl hg2 hh2
  have hSum : wienerNorm ρ 2 (areaCoefficients hρ g)+wienerNorm ρ 2 (areaCoefficients hρ h) ≤
      (11/8:ℝ)*(wienerNorm ρ 2 (coefficients (weight ρ 1) g)+wienerNorm ρ 2 (coefficients (weight ρ 1) h)) :=
    (add_le_add hG2.2.2 hH2.2.2).trans_eq (by ring)
  have hN (k : ℕ) (F : ℤ → ℂ) : 0 ≤ wienerNorm ρ k F :=
    tsum_nonneg (fun m => mul_nonneg (weight_pos ρ k m).le (norm_nonneg _))
  have hSN := add_nonneg (hN 2 (coefficients (weight ρ 1) g)) (hN 2 (coefficients (weight ρ 1) h))
  have hProduct := mul_le_mul hSum hAD1.2 (hN 1 _) (mul_nonneg (by norm_num : (0:ℝ)≤11/8) hSN)
  have hGLE : ‖g‖ ≤ wienerNorm ρ 2 (coefficients (weight ρ 1) g) := by
    rw [norm_eq_wienerNorm ρ 1]; exact (summable_lower (k:=1) hg2).2
  have hHLE : ‖h‖ ≤ wienerNorm ρ 2 (coefficients (weight ρ 1) h) := by
    rw [norm_eq_wienerNorm ρ 1]; exact (summable_lower (k:=1) hh2).2
  have hSD := mul_le_mul_of_nonneg_right (add_le_add hGLE hHLE) (norm_nonneg (g-h))
  refine ⟨hD.2.1,?_⟩
  have hb := hD.2.2.2
  nlinarith only [hb,hAD2.2,hProduct,hSD,
    mul_nonneg (add_nonneg (hN 2 (coefficients (weight ρ 1) g)) (hN 2 (coefficients (weight ρ 1) h))) (norm_nonneg (g-h))]

end EulerLean.Patch.WienerAreaChartDifference

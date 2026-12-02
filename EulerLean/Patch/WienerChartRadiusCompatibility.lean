/-
The SAME selected graph charts commute with the genuine analytic-radius
restriction. Weighted lp coordinates are reweighted by the proved CLM;
only the physical Fourier coefficients are unchanged. Actual coefficient
injectivity proves mask and convolution compatibility. Genuine small
fixed-point uniqueness then identifies the already selected low/area
charts at the smaller radius, without choosing a new graph or assuming
higher-order smallness. This is an analytic-scale identity, not an
assumed time evolution or cutoff-uniform lifespan.
-/
import EulerLean.Patch.WienerAreaChartGeometry
import EulerLean.Patch.WienerRadiusRestriction

noncomputable section
namespace EulerLean.Patch.WienerChartRadiusCompatibility
open Set WeightedWienerSpace WeightedWienerAlgebra CircularMultiplier WienerProjections
open WienerRadiusRestriction WienerLowChart WienerLowChartStability
local notation "E" => Space ℤ

variable {ρ σ : ℝ} (hρ : 0≤ρ) (hσ : 0≤σ) (hrs : ρ≤σ)

theorem norm_radius_le (g : E) : ‖radiusOperator hrs 1 g‖≤‖g‖ :=
  ((radiusOperator hrs 1).le_opNorm g).trans
    ((mul_le_mul_of_nonneg_right (norm_radiusOperator_le hrs 1) (norm_nonneg g)).trans_eq (one_mul _))

theorem mask_commute (s : Set ℤ) (g : E) :
    radiusOperator hrs 1 (mask s g)=mask s (radiusOperator hrs 1 g) := by
  apply coefficients_injective (weight_pos ρ 1)
  rw [physical_coefficients_radiusOperator,coefficients_mask,coefficients_mask,physical_coefficients_radiusOperator]

theorem low_commute (g : E) : radiusOperator hrs 1 (low g)=low (radiusOperator hrs 1 g) :=
  mask_commute hrs lowSet g

theorem high_commute (g : E) : radiusOperator hrs 1 (high g)=high (radiusOperator hrs 1 g) :=
  mask_commute hrs lowSetᶜ g

theorem product_commute (f g : E) :
    radiusOperator hrs 1 (productOperator hσ 1 f g)=
      productOperator hρ 1 (radiusOperator hrs 1 f) (radiusOperator hrs 1 g) := by
  apply coefficients_injective (weight_pos ρ 1)
  rw [physical_coefficients_radiusOperator,coefficients_productOperator,coefficients_productOperator,
    physical_coefficients_radiusOperator,physical_coefficients_radiusOperator]

theorem square_commute (f : E) :
    radiusOperator hrs 1 (square hσ 1 f)=square hρ 1 (radiusOperator hrs 1 f) :=
  product_commute hρ hσ hrs f f

theorem cube_commute (f : E) :
    radiusOperator hrs 1 (cube hσ 1 f)=cube hρ 1 (radiusOperator hrs 1 f) := by
  rw [cube,product_commute,square_commute]
  rfl

theorem rhs_commute (f g : E) :
    radiusOperator hrs 1 (rhs f g)=rhs (radiusOperator hrs 1 f) (radiusOperator hrs 1 g) := by
  simp only [rhs,map_add,map_sub,map_smul]
  rw [show radiusOperator hrs 1 (zeroMode f)=zeroMode (radiusOperator hrs 1 f) from mask_commute hrs {0} f,
    show radiusOperator hrs 1 (firstModes f)=firstModes (radiusOperator hrs 1 f) from mask_commute hrs {-1,1} f,
    show radiusOperator hrs 1 (firstModes g)=firstModes (radiusOperator hrs 1 g) from mask_commute hrs {-1,1} g]

theorem low_phi_commute (v ell : E) :
    radiusOperator hrs 1 (WienerLowChart.phi hσ 1 v ell)=
      WienerLowChart.phi hρ 1 (radiusOperator hrs 1 v) (radiusOperator hrs 1 ell) := by
  rw [WienerLowChart.phi,rhs_commute,square_commute,cube_commute,map_add]
  rfl

theorem low_unique_small (v ell e : E) (hx : ‖v+ell‖≤1/8) (hy : ‖v+e‖≤1/8)
    (hl : WienerLowChart.phi hρ 1 v ell=ell) (he : WienerLowChart.phi hρ 1 v e=e) : ell=e := by
  have hd : (v+ell)-(v+e)=ell-e := by abel
  have hs : ‖square hρ 1 (v+ell)-square hρ 1 (v+e)‖≤(1/4:ℝ)*‖ell-e‖ := by
    have hh := norm_square_sub_le hρ 1 (v+ell) (v+e)
    rw [hd] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hx,hy]) (norm_nonneg _))
  have hc : ‖cube hρ 1 (v+ell)-cube hρ 1 (v+e)‖≤(3/64:ℝ)*‖ell-e‖ := by
    have hh := norm_cube_sub_le hρ 1 (v+ell) (v+e)
    rw [hd] at hh
    have hb : ‖v+ell‖^2+‖v+ell‖*‖v+e‖+‖v+e‖^2≤(3/64:ℝ) := by
      calc
        _ ≤ (1/8:ℝ)^2+(1/8:ℝ)*(1/8:ℝ)+(1/8:ℝ)^2 := by gcongr
        _ = _ := by norm_num
    exact hh.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hh := norm_rhs_le (square hρ 1 (v+ell)-square hρ 1 (v+e))
    (cube hρ 1 (v+ell)-cube hρ 1 (v+e))
  rw [← WienerLowChart.phi_difference hρ 1,hl,he] at hh
  have hz : ‖ell-e‖=0 := by nlinarith only [hh,hs,hc,norm_nonneg (ell-e)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

theorem chart_commute (v : E) (hv : ‖v‖≤1/16) :
    radiusOperator hrs 1 (chart hσ 1 v)=chart hρ 1 (radiusOperator hrs 1 v) := by
  have hvr := (norm_radius_le hrs v).trans hv
  have hC := chart_spec hσ 1 v hv
  have hCr := chart_spec hρ 1 (radiusOperator hrs 1 v) hvr
  apply low_unique_small hρ (radiusOperator hrs 1 v)
  · rw [← map_add]
    exact (norm_radius_le hrs (v+chart hσ 1 v)).trans (norm_add_le_small v _ hv hC.1).2
  · exact (norm_add_le_small _ _ hvr hCr.1).2
  · rw [← low_phi_commute hρ hσ hrs v (chart hσ 1 v),hC.2.2.1]
  · exact hCr.2.2.1


theorem shape_commute (v : E) (hv : ‖v‖≤1/16) :
    radiusOperator hrs 1 (WienerAreaChart.shape hσ v)=
      WienerAreaChart.shape hρ (radiusOperator hrs 1 v) := by
  rw [WienerAreaChart.shape,map_add,chart_commute hρ hσ hrs v hv]
  rfl

theorem area_phi_commute (g v : E) (hv : ‖v‖≤1/16) :
    radiusOperator hrs 1 (WienerAreaChart.phi hσ g v)=
      WienerAreaChart.phi hρ (radiusOperator hrs 1 g) (radiusOperator hrs 1 v) := by
  rw [WienerAreaChart.phi,map_sub,map_smul,high_commute,square_commute,shape_commute hρ hσ hrs v hv]
  rfl

theorem coordinate_commute (g : E) (hg : ‖g‖≤1/64) :
    radiusOperator hrs 1 (WienerAreaChart.coordinate hσ g)=
      WienerAreaChart.coordinate hρ (radiusOperator hrs 1 g) := by
  have hgr := (norm_radius_le hrs g).trans hg
  have hC := WienerAreaChart.coordinate_spec hσ g hg
  have hCr := WienerAreaChart.coordinate_spec hρ (radiusOperator hrs 1 g) hgr
  have hv : ‖WienerAreaChart.coordinate hσ g‖≤1/16 := by linarith only [hC.1,hg]
  have hvr := (norm_radius_le hrs (WienerAreaChart.coordinate hσ g)).trans hv
  have hw : ‖WienerAreaChart.coordinate hρ (radiusOperator hrs 1 g)‖≤1/16 := by linarith only [hCr.1,hgr]
  have hfix : WienerAreaChart.phi hρ (radiusOperator hrs 1 g)
      (radiusOperator hrs 1 (WienerAreaChart.coordinate hσ g))=
      radiusOperator hrs 1 (WienerAreaChart.coordinate hσ g) := by
    rw [← area_phi_commute hρ hσ hrs g _ hv,hC.2.1]
  have hh := WienerAreaChart.contraction_bound hρ (radiusOperator hrs 1 g)
    (radiusOperator hrs 1 (WienerAreaChart.coordinate hσ g))
    (WienerAreaChart.coordinate hρ (radiusOperator hrs 1 g)) hvr hw
  rw [hfix,hCr.2.1] at hh
  have hn := norm_nonneg (radiusOperator hrs 1 (WienerAreaChart.coordinate hσ g)-WienerAreaChart.coordinate hρ (radiusOperator hrs 1 g))
  have hz : ‖radiusOperator hrs 1 (WienerAreaChart.coordinate hσ g)-
      WienerAreaChart.coordinate hρ (radiusOperator hrs 1 g)‖=0 := by nlinarith only [hh,hn]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

theorem radial_shape_commute (g : E) (hg : ‖g‖≤1/64) :
    radiusOperator hrs 1 (WienerAreaChart.shape hσ (WienerAreaChart.coordinate hσ g))=
      WienerAreaChart.shape hρ (WienerAreaChart.coordinate hρ (radiusOperator hrs 1 g)) := by
  have hc := WienerAreaChart.coordinate_spec hσ g hg
  rw [shape_commute hρ hσ hrs _ (by linarith only [hc.1,hg]),coordinate_commute hρ hσ hrs g hg]

theorem physical_radial_coefficients (g : E) (hg : ‖g‖≤1/64) :
    WienerAreaChartGeometry.radialCoefficients hρ (radiusOperator hrs 1 g)=
      WienerAreaChartGeometry.radialCoefficients hσ g := by
  change coefficients (weight ρ 1)
    (WienerAreaChart.shape hρ (WienerAreaChart.coordinate hρ (radiusOperator hrs 1 g)))=
    coefficients (weight σ 1) (WienerAreaChart.shape hσ (WienerAreaChart.coordinate hσ g))
  rw [← radial_shape_commute hρ hσ hrs g hg,physical_coefficients_radiusOperator]


theorem area_commute (v : E) (hv : ‖v‖≤1/16) :
    radiusOperator hrs 1 (WienerAreaChart.area hσ v)=
      WienerAreaChart.area hρ (radiusOperator hrs 1 v) := by
  rw [WienerAreaChart.area,map_add,map_smul,shape_commute hρ hσ hrs v hv,
    square_commute,shape_commute hρ hσ hrs v hv]
  rfl

theorem physical_area_coefficients (g : E) (hg : ‖g‖≤1/64) :
    WienerAreaChartGeometry.areaCoefficients hρ (radiusOperator hrs 1 g)=
      WienerAreaChartGeometry.areaCoefficients hσ g := by
  have hc := WienerAreaChart.coordinate_spec hσ g hg
  have he := area_commute hρ hσ hrs (WienerAreaChart.coordinate hσ g) (by linarith only [hc.1,hg])
  rw [coordinate_commute hρ hσ hrs g hg] at he
  change coefficients (weight ρ 1)
    (WienerAreaChart.area hρ (WienerAreaChart.coordinate hρ (radiusOperator hrs 1 g)))=
    coefficients (weight σ 1) (WienerAreaChart.area hσ (WienerAreaChart.coordinate hσ g))
  rw [← he,physical_coefficients_radiusOperator]

theorem reality_commute (g : E) :
    radiusOperator hrs 1 (WienerReality.reality g)=WienerReality.reality (radiusOperator hrs 1 g) := by
  apply coefficients_injective (weight_pos ρ 1)
  rw [physical_coefficients_radiusOperator,
    WienerReality.coefficients_reality (weight σ 1) (WienerReality.even_weight σ 1),
    WienerReality.coefficients_reality (weight ρ 1) (WienerReality.even_weight ρ 1),
    physical_coefficients_radiusOperator]

theorem preserves_high (g : E) (hg : low g=0) : low (radiusOperator hrs 1 g)=0 := by
  rw [← low_commute,hg,map_zero]

theorem preserves_reality (g : E) (hg : WienerReality.reality g=g) :
    WienerReality.reality (radiusOperator hrs 1 g)=radiusOperator hrs 1 g := by
  rw [← reality_commute,hg]

end EulerLean.Patch.WienerChartRadiusCompatibility

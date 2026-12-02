/-
Actual original-source difference bound below a FIXED analytic gap,
source PDF87--88. The selected physical radial chart and literal original
nonlinear array commute with the genuine radius-reweighting CLM.
The larger-strip order1 caps then give true order2 summability and caps
on the smaller strip before the actual RHS difference is estimated.
Thus no order2-smallness input or implicit identification of weighted
coordinate spaces is used. One constant depends only on A,J,delta before
all radii, scales, fields, centers and graphs. This is pointwise calculus;
actual evolution, absolute graph caps and dynamic comparison are separate.
-/
import EulerLean.Patch.WienerSourceDifferenceTame
import EulerLean.Patch.WienerCorrectedRadiusCompatibility

noncomputable section
namespace EulerLean.Patch.WienerDifferenceRadiusBounds
open Set Filter MeasureTheory Metric Euler WeightedWienerSpace CircularMultiplier
open WienerActualRhsDifference WienerRadiusRestriction WienerChartRadiusCompatibility
open RadialExteriorMonomialBounds
local notation "E"=>Space ℤ

def boundConstant (A J δ:ℝ):ℝ:=WienerSourceDifferenceTame.boundConstant A ((1+δ⁻¹)*J)

theorem one_le_boundConstant {A J δ:ℝ} (hA:0≤A) (hJ:0≤J) (hδ:0<δ):
    1≤boundConstant A J δ:=
  WienerSourceDifferenceTame.one_le_boundConstant hA (mul_nonneg (by positivity) hJ)

theorem nonlinear_radius {β σ:ℝ} (hβ:0≤β) (hσ:0≤σ) (hrs:β≤σ)
    (η ε:ℝ) (V:Plane→Plane) (b:Plane) (g:E) (hg:‖g‖≤1/64):
    nonlinear hβ η ε V b (radiusOperator hrs 1 g)=nonlinear hσ η ε V b g:=by
  unfold nonlinear exterior
  rw [WienerCorrectedRadiusCompatibility.reduced hβ hσ hrs ε g hg,
    physical_radial_coefficients hβ hσ hrs g hg]

theorem source_bound {A J δ:ℝ} (hA0:0≤A) (hJ0:0≤J) (hδ:0<δ)
    {α σ:ℝ} (hσ:0≤σ) (hσmax:σ≤1/4) (hασ:α≤σ) (hβ:0≤α-δ) {ε:ℝ} (hε:ε^2=1)
    (g h:E) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:WienerProjections.low g=0) (hhl:WienerProjections.low h=0)
    (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    {S U:Set Plane} (hS:IsOpen S) (hU:IsOpen U) {V W:Plane→Plane}
    (hV:DifferentiableOn ℝ V S) (hW:DifferentiableOn ℝ W U)
    (hdivV:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurlV:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    (hdivW:∀x∈U,PlanarDivCurl.divergenceMap (fderiv ℝ W x)=0)
    (hcurlW:∀x∈U,PlanarConvection.curlMap (fderiv ℝ W x)=0)
    {b c:Plane} {R ΔA η:ℝ} (hR:0<R) (hballV:closedBall b R⊆S) (hballW:closedBall c R⊆U)
    (hA:∀x∈sphere b R,‖fderiv ℝ V x‖≤A)
    (hDelta:∀z∈sphere (0:Plane) R,‖fderiv ℝ V (b+z)-fderiv ℝ W (c+z)‖≤ΔA)
    (hη:0<η) (hηR:η≤R/4) (hη1:η≤1)
    (hG:wienerNorm α 1 (coefficients (weight σ 1) g)≤J*η^2)
    (hH:wienerNorm α 1 (coefficients (weight σ 1) h)≤J*η^2):
    Summable (fun m=>weight (α-δ) 2 m*‖coefficients (weight σ 1) (g-h) m‖) ∧
      Summable (fun m=>weight (α-δ) 1 m*‖(nonlinear hσ η ε V b g-nonlinear hσ η ε W c h) m‖) ∧
      wienerNorm (α-δ) 1 (nonlinear hσ η ε V b g-nonlinear hσ η ε W c h)≤
        boundConstant A J δ*η^2*(wienerNorm (α-δ) 2 (coefficients (weight σ 1) (g-h))+
          wienerNorm (α-δ) 1 (coefficients (weight σ 1) (g-h))+ΔA):=by
  have hβα:α-δ<α:=by linarith only [hδ]
  have hβσ:α-δ≤σ:=hβα.le.trans hασ
  let G:E:=radiusOperator hβσ 1 g
  let H:E:=radiusOperator hβσ 1 h
  have hσαg:Summable (fun m=>weight α 1 m*‖coefficients (weight σ 1) g m‖):=by
    simpa only [physical_coefficients_radiusOperator] using
      summable_coefficients (weight_pos α 1) (radiusOperator hασ 1 g)
  have hσαh:Summable (fun m=>weight α 1 m*‖coefficients (weight σ 1) h m‖):=by
    simpa only [physical_coefficients_radiusOperator] using
      summable_coefficients (weight_pos α 1) (radiusOperator hασ 1 h)
  have hGainG:=WienerDerivativeGain.weighted_bound hβα 1 hσαg
  have hGainH:=WienerDerivativeGain.weighted_bound hβα 1 hσαh
  have hC:WienerDerivativeGain.gainConstant (α-δ) α=1+δ⁻¹:=by
    unfold WienerDerivativeGain.gainConstant
    rw [sub_sub_cancel]
  rw [hC] at hGainG hGainH
  have hK:0≤(1+δ⁻¹)*J:=mul_nonneg (by positivity) hJ0
  have hG₂:wienerNorm (α-δ) 2 (coefficients (weight (α-δ) 1) G)≤((1+δ⁻¹)*J)*η^2:=by
    rw [show coefficients (weight (α-δ) 1) G=coefficients (weight σ 1) g from physical_coefficients_radiusOperator hβσ 1 g]
    have hh:=mul_le_mul_of_nonneg_left hG (by positivity : (0:ℝ)≤1+δ⁻¹)
    exact hGainG.2.trans (hh.trans_eq (by ring))
  have hH₂:wienerNorm (α-δ) 2 (coefficients (weight (α-δ) 1) H)≤((1+δ⁻¹)*J)*η^2:=by
    rw [show coefficients (weight (α-δ) 1) H=coefficients (weight σ 1) h from physical_coefficients_radiusOperator hβσ 1 h]
    have hh:=mul_le_mul_of_nonneg_left hH (by positivity : (0:ℝ)≤1+δ⁻¹)
    exact hGainH.2.trans (hh.trans_eq (by ring))
  have hGSum:Summable (fun m=>weight (α-δ) 2 m*‖coefficients (weight (α-δ) 1) G m‖):=by
    simpa only [G,physical_coefficients_radiusOperator] using hGainG.1
  have hHSum:Summable (fun m=>weight (α-δ) 2 m*‖coefficients (weight (α-δ) 1) H m‖):=by
    simpa only [H,physical_coefficients_radiusOperator] using hGainH.1
  have hG₁:‖G‖≤((1+δ⁻¹)*J)*η^2:=by
    rw [norm_eq_wienerNorm]
    exact (WienerNormalRemainder.summable_lower (k:=1) hGSum).2.trans hG₂
  have hH₁:‖H‖≤((1+δ⁻¹)*J)*η^2:=by
    rw [norm_eq_wienerNorm]
    exact (WienerNormalRemainder.summable_lower (k:=1) hHSum).2.trans hH₂
  have hOut:=WienerSourceDifferenceTame.source_bound_of_graph_caps hA0 hK hβ (hβσ.trans hσmax) hε G H
    ((norm_radius_le hβσ g).trans hg) ((norm_radius_le hβσ h).trans hh)
    (preserves_high hβσ g hgl) (preserves_high hβσ h hhl)
    (preserves_reality hβσ g hgr) (preserves_reality hβσ h hhr) hGSum hHSum
    hS hU hV hW hdivV hcurlV hdivW hcurlW hR hballV hballW hA hDelta hη hηR hη1 hG₁ hH₁ hG₂ hH₂
  have hDiff:coefficients (weight (α-δ) 1) (G-H)=coefficients (weight σ 1) (g-h):=by
    change coefficients (weight (α-δ) 1) (radiusOperator hβσ 1 g-radiusOperator hβσ 1 h)=_
    rw [←map_sub,physical_coefficients_radiusOperator]
  have hNorm:‖G-H‖=wienerNorm (α-δ) 1 (coefficients (weight σ 1) (g-h)):=by
    rw [norm_eq_wienerNorm,hDiff]
  rw [nonlinear_radius hβ hσ hβσ η ε V b g hg,
    nonlinear_radius hβ hσ hβσ η ε W c h hh,hDiff,hNorm] at hOut
  exact hOut

end EulerLean.Patch.WienerDifferenceRadiusBounds

/-
Actual original-equation graph/field differences, source PDF87--88.
The non-diagonal array is the reduced self remainder plus the literal
high Fourier projection of the ORIGINAL exterior area-normal integral.
The actual source equation is identified before the exact difference
split into self, one-field graph change, and one-graph field change.

All three differences are genuinely weighted-summable BEFORE the norm
bound. The fields may have DIFFERENT original centers; only their true
translated spatial-Jacobian difference appears as an inhomogeneous term.
No forcing time derivative, positive-correction subtraction, second-order
smallness, assumed Fourier coefficient, time differential inequality or
dynamic proportional-comparison conclusion is introduced. The same real
circulation parameter is retained in both actual self remainders.
-/
import EulerLean.Patch.WienerActualResidualBounds
import EulerLean.Patch.RadialExteriorSeriesDifference
import EulerLean.Patch.RadialExteriorCentering

noncomputable section
namespace EulerLean.Patch.WienerActualRhsDifference
open Set Filter MeasureTheory Metric Euler WeightedWienerSpace CircularMultiplier WienerProjections
open ChartAreaNormalRemainder WienerLogDifference RadialNormalRemainder
private local instance twoPiPositive:Fact (0<2*Real.pi):=⟨Real.two_pi_pos⟩
local notation "𝕋"=>AddCircle (2*Real.pi)

def exterior {ρ:ℝ} (hρ:0≤ρ) (η:ℝ) (V:Plane→Plane) (b:Plane) (g:Space ℤ):ℤ→ℂ:=
  fourierCoeff (fun θ:𝕋=>(RadialExteriorOperator.areaNormal η V b
    (WienerAreaChartGeometry.radialCoefficients hρ g) θ:ℂ))
def nonlinear {ρ:ℝ} (hρ:0≤ρ) (η ε:ℝ) (V:Plane→Plane) (b:Plane) (g:Space ℤ):ℤ→ℂ:=
  reducedCoefficients hρ ε g+highCoefficients (exterior hρ η V b g)

theorem source_identity {ρ:ℝ} (hρ:0≤ρ) (hρmax:ρ≤1/4)
    (g:Space ℤ) (hg:‖g‖≤1/64) (hgl:low g=0) (hgr:WienerReality.reality g=g)
    (hg2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane} (hV:DifferentiableOn ℝ V S)
    (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b:Plane} {R A η:ℝ} (hR:0<R) (hball:closedBall b R⊆S)
    (hA:∀x∈sphere b R,‖fderiv ℝ V x‖≤A) (hη:0<η) (hηR:η≤R/4) (ε:ℝ) (m:ℤ):
    (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) g) m+
      reducedCoefficients hρ ε g m+WienerSourceNormalRate.forcing hρ η V b g m else 0)=
      diagonal ε (coefficients (weight ρ 1) g) m+nonlinear hρ η ε V b g m := by
  have hf:=WienerActualForcingCorrection.source_split hρ hρmax g hg hgl hgr hg2
    hS hV hdiv hcurl hR hball hA hη hηR ε m
  have hlow:∀n:ℤ,|(n:ℝ)|<2→WienerActualForcingCorrection.disk η V b n=0:=
    (DiskExteriorForcing.forcing_properties hS hV hdiv hcurl hR hball hA hη hηR hρmax).2.2.1
  have hdisk:highCoefficients (WienerActualForcingCorrection.disk η V b)=WienerActualForcingCorrection.disk η V b:=by
    funext n
    by_cases hn:n∈lowSetᶜ
    · exact indicator_of_mem hn _
    · have hlt:|(n:ℝ)|<2:=lt_of_not_ge (fun hh=>hn ((mem_high_iff n).mpr hh))
      simp only [highCoefficients,indicator_of_notMem hn,hlow n hlt]
  have heq:nonlinear hρ η ε V b g=
      WienerActualForcingCorrection.residual hρ η ε V b g+WienerActualForcingCorrection.disk η V b:=by
    unfold nonlinear WienerActualForcingCorrection.residual WienerActualForcingCorrection.change
    rw [highCoefficients_sub,hdisk]
    unfold exterior
    abel
  rw [heq]
  simpa only [Pi.add_apply,add_assoc] using hf

theorem difference_split {ρ:ℝ} (hρ:0≤ρ) (η ε:ℝ) (V W:Plane→Plane) (b c:Plane) (g h:Space ℤ):
    nonlinear hρ η ε V b g-nonlinear hρ η ε W c h=
      (reducedCoefficients hρ ε g-reducedCoefficients hρ ε h)+
      highCoefficients (exterior hρ η V b g-exterior hρ η V b h)+
      highCoefficients (exterior hρ η V b h-exterior hρ η W c h) := by
  simp only [nonlinear,highCoefficients_sub]
  abel

theorem difference_bound {ρ:ℝ} (hρ:0≤ρ) (hρmax:ρ≤1/4) (ε:ℝ)
    (g h:Space ℤ) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:low g=0) (hhl:low h=0) (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    (hg2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    (hh2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) h m‖))
    {S T:Set Plane} (hS:IsOpen S) (hT:IsOpen T) {V W:Plane→Plane}
    (hV:DifferentiableOn ℝ V S) (hW:DifferentiableOn ℝ W T)
    (hdivV:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurlV:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    (hdivW:∀x∈T,PlanarDivCurl.divergenceMap (fderiv ℝ W x)=0)
    (hcurlW:∀x∈T,PlanarConvection.curlMap (fderiv ℝ W x)=0)
    {b c:Plane} {R A ΔA η:ℝ} (hR:0<R) (hballV:closedBall b R⊆S) (hballW:closedBall c R⊆T)
    (hA:∀x∈sphere b R,‖fderiv ℝ V x‖≤A)
    (hDelta:∀z∈sphere (0:Plane) R,‖fderiv ℝ V (b+z)-fderiv ℝ W (c+z)‖≤ΔA)
    (hη:0<η) (hηR:η≤R/4):
    Summable (fun m=>weight ρ 1 m*‖(nonlinear hρ η ε V b g-nonlinear hρ η ε W c h) m‖) ∧
      wienerNorm ρ 1 (nonlinear hρ η ε V b g-nonlinear hρ η ε W c h)≤
        65536*|ε| *phase ρ^2*((‖g‖+‖h‖)*wienerNorm ρ 2 (coefficients (weight ρ 1) (g-h))+
          (wienerNorm ρ 2 (coefficients (weight ρ 1) g)+wienerNorm ρ 2 (coefficients (weight ρ 1) h))*‖g-h‖)+
        (128*RadialExteriorSeriesChange.boundConstant)*A*η^2*
          (wienerNorm ρ 2 (coefficients (weight ρ 1) (g-h))+
          (wienerNorm ρ 2 (coefficients (weight ρ 1) g)+wienerNorm ρ 2 (coefficients (weight ρ 1) h))*‖g-h‖)+
        2000*ΔA*η^2*(1+wienerNorm ρ 2 (coefficients (weight ρ 1) h)) := by
  have hN:=reduced_difference hρ ε g h hg hh hgl hhl hg2 hh2
  have hG:=RadialExteriorSeriesDifference.actual_fourier_difference hρ hρmax g h hg hh hgl hhl hgr hhr hg2 hh2
    hS hV hdivV hcurlV hR hballV hA hη hηR
  have hF:=RadialExteriorCentering.translated_fourier_field_difference hρ hρmax h hh hhl hhr hh2
    hS hT hV hW hdivV hcurlV hdivW hcurlW hR hballV hballW hDelta hη hηR
  have hPG:=high_weighted ρ 1 hG.1
  have hPF:=high_weighted ρ 1 hF.1
  rw [difference_split]
  have hNG:=WienerLogDifference.weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) _ _ hN.1 hPG.1
  have hAll:=WienerLogDifference.weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) _ _ hNG.1 hPF.1
  exact ⟨hAll.1,hAll.2.trans ((add_le_add hNG.2 le_rfl).trans
    (add_le_add (add_le_add hN.2 (hPG.2.trans hG.2)) (hPF.2.trans hF.2)))⟩

end EulerLean.Patch.WienerActualRhsDifference

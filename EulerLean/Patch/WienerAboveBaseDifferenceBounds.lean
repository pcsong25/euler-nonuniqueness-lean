/-
Actual original-source difference estimate ABOVE a stored coefficient model,
source PDF87--88. Genuine weighted summability and the actual small cap
at an AVAILABLE higher radius reconstruct both high real states pointwise.
Downward restriction and proved chart uniqueness identify their SAME
physical radial profiles and ORIGINAL nonlinear arrays. The fixed-gap
source difference bound then applies even when its target radius exceeds
the stored base radius. No inverse CLM or higher-radius continuous/C1 path
is asserted, and no second-order smallness or time estimate is assumed.
-/
import EulerLean.Patch.WienerDifferenceRadiusBounds
import EulerLean.Patch.WienerAvailableRadiusState

noncomputable section
namespace EulerLean.Patch.WienerAboveBaseDifferenceBounds
open Set Filter MeasureTheory Metric Euler WeightedWienerSpace CircularMultiplier
open WienerActualRhsDifference WienerRadiusRestriction
local notation "E"=>Space ℤ

theorem source_bound {A J δ:ℝ} (hA0:0≤A) (hJ0:0≤J) (hδ:0<δ)
    {ρ σ:ℝ} (hρ:0≤ρ) (hrs:ρ≤σ) (hσmax:σ≤1/4) (hβ:0≤σ-δ) {ε:ℝ} (hε:ε^2=1)
    (g h:E) (hgl:WienerProjections.low g=0) (hhl:WienerProjections.low h=0)
    (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    (hGSum:Summable (fun m=>weight σ 1 m*‖coefficients (weight ρ 1) g m‖))
    (hHSum:Summable (fun m=>weight σ 1 m*‖coefficients (weight ρ 1) h m‖))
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
    (hG:wienerNorm σ 1 (coefficients (weight ρ 1) g)≤J*η^2)
    (hH:wienerNorm σ 1 (coefficients (weight ρ 1) h)≤J*η^2) (hSmall:J*η^2≤1/64):
    Summable (fun m=>weight (σ-δ) 2 m*‖coefficients (weight ρ 1) (g-h) m‖) ∧
      Summable (fun m=>weight (σ-δ) 1 m*‖(nonlinear hρ η ε V b g-nonlinear hρ η ε W c h) m‖) ∧
      wienerNorm (σ-δ) 1 (nonlinear hρ η ε V b g-nonlinear hρ η ε W c h)≤
        WienerDifferenceRadiusBounds.boundConstant A J δ*η^2*
          (wienerNorm (σ-δ) 2 (coefficients (weight ρ 1) (g-h))+
            wienerNorm (σ-δ) 1 (coefficients (weight ρ 1) (g-h))+ΔA):=by
  obtain ⟨G,hGC,hGD,hGn,hGr,hGh,_⟩:=WienerAvailableRadiusState.exists_state hρ hrs g hgr hgl
    hGSum hG hSmall
  obtain ⟨H,hHC,hHD,hHn,hHr,hHh,_⟩:=WienerAvailableRadiusState.exists_state hρ hrs h hhr hhl
    hHSum hH hSmall
  have hG64:‖G‖≤1/64:=hGn.trans hSmall
  have hH64:‖H‖≤1/64:=hHn.trans hSmall
  have hGc:wienerNorm σ 1 (coefficients (weight σ 1) G)≤J*η^2:=by rw [hGC];exact hG
  have hHc:wienerNorm σ 1 (coefficients (weight σ 1) H)≤J*η^2:=by rw [hHC];exact hH
  have hσ:0≤σ:=hρ.trans hrs
  have hOut:=WienerDifferenceRadiusBounds.source_bound hA0 hJ0 hδ hσ hσmax le_rfl hβ hε
    G H hG64 hH64 hGh hHh hGr hHr hS hU hV hW hdivV hcurlV hdivW hcurlW
    hR hballV hballW hA hDelta hη hηR hη1 hGc hHc
  have hN_G:nonlinear hσ η ε V b G=nonlinear hρ η ε V b g:=by
    have he:=WienerDifferenceRadiusBounds.nonlinear_radius hρ hσ hrs η ε V b G hG64
    rw [hGD] at he
    exact he.symm
  have hN_H:nonlinear hσ η ε W c H=nonlinear hρ η ε W c h:=by
    have he:=WienerDifferenceRadiusBounds.nonlinear_radius hρ hσ hrs η ε W c H hH64
    rw [hHD] at he
    exact he.symm
  have hDiff:coefficients (weight σ 1) (G-H)=coefficients (weight ρ 1) (g-h):=by
    rw [WienerTimeFourierLimit.coefficients_sub,hGC,hHC,←WienerTimeFourierLimit.coefficients_sub]
  rwa [hN_G,hN_H,hDiff] at hOut

end EulerLean.Patch.WienerAboveBaseDifferenceBounds

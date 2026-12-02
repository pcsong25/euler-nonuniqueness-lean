/-
The genuine physical radius time chain at every real angular point.
The existing bounded evaluation CLM is applied to the actual derivative
of the SAME selected area chart. No contour normal equation, patch PDE
or transported-patch identity is asserted.
-/
import EulerLean.Patch.WienerAreaChartAnalytic

noncomputable section
namespace EulerLean.Patch.WienerRadialTimeChain
open CircularMultiplier WeightedWienerSpace FourierAngularDerivative
open WienerAreaChartAnalytic WienerAreaChart
local notation "E" => Space ℤ
variable {ρ : ℝ} (hρ : 0≤ρ)

theorem hasDerivAt_physical_radius {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) (hs : ‖f t‖<1/64) (θ : ℝ) :
    HasDerivAt (fun s => WienerRadialChart.radius hρ (coordinate hρ (f s)) θ)
      ((WienerAngularEvaluation.evaluation (weight ρ 1) (WienerProjections.one_le_weight hρ 1)
        (θ:AddCircle (2*Real.pi)) (shapeDifferential hρ (coordinate hρ (f t))
          (fderiv ℂ (coordinate hρ) (f t) f'))).re) t := by
  have hh := WienerAreaChartAnalytic.hasDerivAt_radialState hρ hf hs
  let L := WienerAngularEvaluation.evaluation (weight ρ 1) (WienerProjections.one_le_weight hρ 1)
    (θ:AddCircle (2*Real.pi))
  have hc := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hh
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
  exact hr.const_add 1

end EulerLean.Patch.WienerRadialTimeChain

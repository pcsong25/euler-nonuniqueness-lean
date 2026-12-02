/-
Actual tame residual at ANY strict smaller positive analytic radius,
source PDF87 moving-strip application. The original material state,
center and centroid are unchanged. The genuine restriction preserves the
physical radial chart, so the original center ODE remains exact there.
The available analytic gap DERIVES order-two summability before the
source material tame estimate is applied. Fixed-radius compatibility
then identifies the resulting z and q with the original physical arrays.
The same C(A,M) precedes every smaller radius/time; no moving-radius time
jet, higher-norm bound, residual or energy oracle is assumed.
-/
import EulerLean.Patch.MaterialMovingWienerBounds
import EulerLean.Patch.WienerMaterialResidualTame

noncomputable section
namespace EulerLean.Patch.MaterialMovingResidualTame
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier WienerRadiusRestriction
open MaterialCorrectedDynamics
open scoped Topology
local notation "E"=>Space ℤ

section Source
variable {ρ η T:ℝ} (hρ:0<ρ) (hρmax:ρ≤1/4) (hT:0≤T) (hη:0<η) {ε:ℝ} (hε:ε^2=1)
variable {g:ℝ→E} {c:ℝ→Plane} {μ:ℝ→Plane→ℝ}
variable (hg:ContinuousOn g (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
variable (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖≤1/1024)
variable (hReal:∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
variable (hHigh:∀s∈Icc (0:ℝ) T,WienerProjections.low (g s)=0)
variable {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) Pe) (hcPe:HasCompactSupport Pe)
variable {V:ℝ→Plane→Plane}
variable (he:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),
  StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x)
variable (hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • RadialExteriorOperator.mean η (V (η^2*s)) (c s)
  (WienerAreaChartGeometry.radialCoefficients hρ.le (g s))) s)
variable (hMoment:∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
  MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2))


variable {U:Set (ℝ×Plane)} (hU:IsOpen U)
variable (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
variable (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
variable (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
variable {R A M:ℝ} (hA0:0≤A) (hM0:0≤M) (hR:0<R) (hηR:η≤R/4)
variable (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
  (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
variable (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A)
variable (hMat:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖MaterialStreamHessian.materialJacobian (Function.uncurry V) (deriv (MaterialDiskForcingTime.firstMoment μ) τ)
    (τ,MaterialDiskForcingTime.firstMoment μ τ+z)‖≤M)
include hρ hρmax hT hη hε hg hc hsmall hReal hHigh hPe hcPe he hCD hMoment
include hM0 hU hV hDiv hCurl hR hηR hA0 hTube hA hMat

theorem source_bound {β:ℝ} (hβ:0<β) (hgap:β<ρ) {s:ℝ} (hs:s∈Ioo (0:ℝ) T):
    Summable (fun m=>weight β 1 m*‖remainder hρ.le η ε g c V μ s m‖) ∧
    wienerNorm β 1 (remainder hρ.le η ε g c V μ s)≤WienerMaterialResidualTame.boundConstant A M*
      ((wienerNorm β 1 (state ρ η ε g V μ s)+η^2)*wienerNorm β 2 (state ρ η ε g V μ s)+
        η^2*(wienerNorm β 1 (state ρ η ε g V μ s)+η^2)):=by
  let G:ℝ→E:=fun t=>radiusOperator hgap.le 1 (g t)
  have hGC:ContinuousOn G (Icc 0 T):=(radiusOperator hgap.le 1).continuous.comp_continuousOn hg
  have hGsmall (t:ℝ) (ht:t∈Icc (0:ℝ) T):‖G t‖≤1/1024:=
    (WienerChartRadiusCompatibility.norm_radius_le hgap.le (g t)).trans (hsmall t ht)
  have hGreal (t:ℝ) (ht:t∈Icc (0:ℝ) T):WienerReality.reality (G t)=G t:=
    WienerChartRadiusCompatibility.preserves_reality hgap.le (g t) (hReal t ht)
  have hGhigh (t:ℝ) (ht:t∈Icc (0:ℝ) T):WienerProjections.low (G t)=0:=
    WienerChartRadiusCompatibility.preserves_high hgap.le (g t) (hHigh t ht)
  have hG2 (t:ℝ) (_ht:t∈Ioo (0:ℝ) T):Summable (fun m=>weight β 2 m*‖coefficients (weight β 1) (G t) m‖):=by
    rw [show coefficients (weight β 1) (G t)=coefficients (weight ρ 1) (g t) from
      physical_coefficients_radiusOperator hgap.le 1 (g t)]
    exact (WienerDerivativeGain.output_weighted_summability hgap 1 (g t)).1
  have hCDG (t:ℝ) (ht:t∈Ioo (0:ℝ) T):HasDerivAt c
      (η • RadialExteriorOperator.mean η (V (η^2*t)) (c t)
        (WienerAreaChartGeometry.radialCoefficients hβ.le (G t))) t:=by
    rw [WienerChartRadiusCompatibility.physical_radial_coefficients hβ.le hρ.le hgap.le (g t)
      ((hsmall t (Ioo_subset_Icc_self ht)).trans (by norm_num))]
    exact hCD t ht
  have hb:=WienerMaterialResidualTame.source_bound hβ (hgap.le.trans hρmax) hT hη hε
    hGC hc hGsmall hGreal hGhigh hPe hcPe he hCDG hMoment hG2
    hU hV hDiv hCurl hR hηR hTube hA hA0 hM0 hMat hs
  change Summable (fun m=>weight β 1 m*‖remainder hβ.le η ε G c V μ s m‖) ∧
    wienerNorm β 1 (remainder hβ.le η ε G c V μ s)≤WienerMaterialResidualTame.boundConstant A M*
      ((wienerNorm β 1 (state β η ε G V μ s)+η^2)*wienerNorm β 2 (state β η ε G V μ s)+
        η^2*(wienerNorm β 1 (state β η ε G V μ s)+η^2)) at hb
  rw [WienerCorrectedRadiusCompatibility.material_remainder hβ.le hρ.le hgap.le η ε g c V μ s
      ((hsmall s (Ioo_subset_Icc_self hs)).trans (by norm_num)),
    WienerCorrectedRadiusCompatibility.material_state hgap.le η ε g V μ s] at hb
  exact hb

end Source
end EulerLean.Patch.MaterialMovingResidualTame

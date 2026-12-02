/-
Closed-endpoint membership and genuine moving Wiener norm continuity for
THE SAME material corrected path, source PDF87. Closed coefficient
continuity follows from the actual smooth physical extension and original
centroid identity. Strict-gap point bounds extend first as finite sums;
positive-series membership and bounds at both endpoints follow afterward.
Actual analytic tails then prove moving full-norm continuity below the
available radius. No endpoint contour jet, full-norm continuity, energy
law or continuation certificate is an input.
-/
import EulerLean.Patch.MaterialMovingWienerBounds
import EulerLean.Patch.WienerEndpointExtension
import EulerLean.Patch.MovingWienerNormContinuity

noncomputable section
namespace EulerLean.Patch.MaterialClosedWienerBounds
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier
open MaterialCorrectedDynamics
open scoped Topology
local notation "E"=>Space ℤ

section Source
variable {ρ η T:ℝ} (hρ:0<ρ) (hρmax:ρ≤1/4) (hT:0<T) (hη:0<η) {ε:ℝ} (hε:ε^2=1)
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
variable {R A M:ℝ} (hA0:0≤A) (hR:0<R) (hηR:η≤R/4)
variable (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
  (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
variable (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A)
variable (hMat:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖MaterialStreamHessian.materialJacobian (Function.uncurry V) (deriv (MaterialDiskForcingTime.firstMoment μ) τ)
    (τ,MaterialDiskForcingTime.firstMoment μ τ+z)‖≤M)
include hρ hρmax hT hη hε hg hc hsmall hReal hHigh hPe hcPe he hCD hMoment
include hU hV hDiv hCurl hR hηR hA0 hTube hA hMat

theorem source_closed_norms {βmax:ℝ} (hβmax:0≤βmax) (hgap:βmax<ρ)
    {r:ℝ→ℝ} (hr:ContinuousOn r (Icc 0 T)) (hrange:∀t∈Icc (0:ℝ) T,r t≤βmax):
    (∀m:ℤ,ContinuousOn (fun t=>state ρ η ε g V μ t m) (Icc 0 T)) ∧
    (∀t∈Icc (0:ℝ) T,Summable (fun m=>weight (r t) 1 m*‖state ρ η ε g V μ t m‖) ∧
      Summable (fun m=>weight (r t) 2 m*‖state ρ η ε g V μ t m‖)) ∧
    ContinuousOn (fun t=>wienerNorm (r t) 1 (state ρ η ε g V μ t)) (Icc 0 T) ∧
    ContinuousOn (fun t=>wienerNorm (r t) 2 (state ρ η ε g V μ t)) (Icc 0 T):=by
  have hForce:=MaterialForcingAC.continuousOn_forcing hη hc hMoment hPe he
  have hCoeff (m:ℤ):ContinuousOn (fun t=>state ρ η ε g V μ t m) (Icc 0 T):=by
    have hx:=((coefficientCLM (weight ρ 1) m).continuous.comp_continuousOn hg)
    have hi:ContinuousOn (fun t=>inverse ε (MaterialDiskForcingTime.forcing η V μ t) m) (Icc 0 T):=by
      by_cases hm:2≤|(m:ℝ)|
      · simpa only [inverse,if_pos hm] using (hForce m).div_const (frequency ε m)
      · simpa only [inverse,if_neg hm] using (continuousOn_const:ContinuousOn (fun _:ℝ=>(0:ℂ)) (Icc 0 T))
    exact hx.add hi
  let σ:ℝ:=(βmax+ρ)/2
  have hbs:βmax<σ:=by dsimp only [σ];linarith only [hgap]
  have hsr:σ<ρ:=by dsimp only [σ];linarith only [hgap]
  have hσ:0≤σ:=hβmax.trans hbs.le
  have hPoint (t:ℝ) (ht:t∈Ioo (0:ℝ) T):=MaterialMovingWienerBounds.source_bounds hρ hρmax hT.le hη hε
    hg hc hsmall hReal hHigh hPe hcPe he hCD hMoment hU hV hDiv hCurl hA0 hR hηR hTube hA hMat
    hσ le_rfl hsr ht
  have hClosed₁:=WienerEndpointExtension.closed_summability_bound hT 1 (state ρ η ε g V μ) hCoeff
    (fun t ht=>(hPoint t ht).1) (fun t ht=>(hPoint t ht).2.2.2.1)
  have hClosed₂:=WienerEndpointExtension.closed_summability_bound hT 2 (state ρ η ε g V μ) hCoeff
    (fun t ht=>(hPoint t ht).2.1) (fun t ht=>(hPoint t ht).2.2.2.2.1)
  have hOne:=MovingWienerNormContinuity.continuousOn_norm hbs 1
    (fun t ht=>(hClosed₁ t ht).1) (fun t ht=>(hClosed₁ t ht).2) hCoeff hr hrange
  have hTwo:=MovingWienerNormContinuity.continuousOn_norm hbs 2
    (fun t ht=>(hClosed₂ t ht).1) (fun t ht=>(hClosed₂ t ht).2) hCoeff hr hrange
  exact ⟨hCoeff,fun t ht=>⟨hOne.1 t ht,hTwo.1 t ht⟩,hOne.2,hTwo.2⟩

end Source
end EulerLean.Patch.MaterialClosedWienerBounds

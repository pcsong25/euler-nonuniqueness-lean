/-
Actual closed-interval full-Wiener energy, source PDF87. The original
source outputs derive closed norm continuity and true full time
integrability. Every compact interior energy inequality was already
proved from the actual coefficient ODE. Primary continuous integral
primitives now extend the SAME inequality to ALL ordered closed
subintervals, including initial and terminal time. No endpoint jet,
integrability, norm-continuity or energy certificate is supplied.
Uniform nonlinear absorption and continuation remain separate.
-/
import EulerLean.Patch.MaterialClosedTimeIntegral
import EulerLean.Foundation.EndpointIntegratedEnergy

noncomputable section
namespace EulerLean.Patch.MaterialClosedEnergy
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier MaterialCorrectedDynamics
open scoped Topology
local notation "E"=>Space ℤ

section Source
variable {ρ η ε T:ℝ} (hρ:0<ρ) (hρmax:ρ≤1/4) (hT:0<T) (hη:0<η) (hε:ε^2=1)
variable {g:ℝ→E} {c:ℝ→Plane} {μ:ℝ→Plane→ℝ}
variable (hg:ContinuousOn g (Icc 0 T)) (hgD:ContDiffOn ℝ 1 g (Ioo 0 T)) (hc:ContinuousOn c (Icc 0 T))
variable (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖≤1/1024)
variable (hReal:∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
variable (hHigh:∀s∈Icc (0:ℝ) T,WienerProjections.low (g s)=0)
variable (hg2:∀s∈Icc (0:ℝ) T,Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g s) m‖))
variable {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) Pe) (hcPe:HasCompactSupport Pe)
variable {V:ℝ→Plane→Plane}
variable (he:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),
  StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x)
variable (hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • RadialExteriorOperator.mean η (V (η^2*s)) (c s)
  (WienerAreaChartGeometry.radialCoefficients hρ.le (g s))) s)
variable (hMoment:∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
  MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2))
variable {U:Set (ℝ×Plane)} (hU:IsOpen U) (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
variable (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
variable (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
variable {R A M:ℝ} (hA0:0≤A) (hR:0<R) (hηR:η≤R/4) (hM:0≤M)
variable (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
  (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
variable (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A)
variable (hMat:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖MaterialStreamHessian.materialJacobian (Function.uncurry V) (deriv (MaterialDiskForcingTime.firstMoment μ) τ)
    (τ,MaterialDiskForcingTime.firstMoment μ τ+z)‖≤M)
variable (hODE:∀s∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun t=>coefficients (weight ρ 1) (g t) m)
  (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g s)) m+
    ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g s) m+
    WienerSourceNormalRate.forcing hρ.le η (V (η^2*s)) (c s) (g s) m else 0) s)
include hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2 hPe hcPe he hCD hMoment
include hA0 hU hV hDiv hCurl hR hηR hM hTube hA hMat hODE

theorem source_energy {ρ₀ v βmax:ℝ} (hv:0≤v) (hgap:βmax<ρ)
    (hrange:∀t∈Icc (0:ℝ) T,0≤ρ₀-v*t ∧ ρ₀-v*t≤βmax):
    ContinuousOn (fun t=>wienerNorm (ρ₀-v*t) 1 (state ρ η ε g V μ t)) (Icc 0 T) ∧
    IntervalIntegrable (fun t=>wienerNorm (ρ₀-v*t) 2 (state ρ η ε g V μ t)) volume 0 T ∧
    IntervalIntegrable (fun t=>wienerNorm (ρ₀-v*t) 1 (remainder hρ.le η ε g c V μ t)) volume 0 T ∧
    ∀a∈Icc (0:ℝ) T,∀b∈Icc a T,
      wienerNorm (ρ₀-v*b) 1 (state ρ η ε g V μ b)+
        ((2/3:ℝ)*v)*(∫t in a..b,wienerNorm (ρ₀-v*t) 2 (state ρ η ε g V μ t))≤
      wienerNorm (ρ₀-v*a) 1 (state ρ η ε g V μ a)+
        ∫t in a..b,wienerNorm (ρ₀-v*t) 1 (remainder hρ.le η ε g c V μ t):=by
  have hCI:=MaterialClosedTimeIntegral.source_integrability hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hPe hcPe he hCD hMoment hU hV hDiv hCurl hA0 hR hηR hM hTube hA hMat hODE hgap hrange
  refine ⟨hCI.1,hCI.2.1,hCI.2.2,?_⟩
  apply EndpointIntegratedEnergy.extend hT.le hCI.1 hCI.2.1 hCI.2.2
  intro a ha b hb hab
  have hsub:uIcc a b⊆Ioo (0:ℝ) T:=by
    rw [uIcc_of_le hab]
    intro t ht
    exact ⟨ha.1.trans_le ht.1,ht.2.trans_lt hb.2⟩
  exact (MaterialInfiniteEnergy.source_integrated_dissipation hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hPe hcPe he hCD hMoment hU hV hDiv hCurl hA0 hR hηR hM hTube hA hMat hODE hab hv hsub hgap
    (fun t ht=>hrange t (Ioo_subset_Icc_self (hsub ht)))).2.2

end Source
end EulerLean.Patch.MaterialClosedEnergy

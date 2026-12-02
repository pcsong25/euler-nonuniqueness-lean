import EulerLean.Patch.MaterialDiskForcingC0
import EulerLean.Patch.WienerIntrinsicProfile
import EulerLean.Patch.WienerSlowPhysicalEvolution

/-!
# Actual intrinsic corrected initial-disk bound from closed C0 exterior data

Source PDF pp.26/87. SAME original RLF/exact tag transport, initial L1/Top
and unit mass with an honest own-centroid carrier derive actual weighted
first integrability and centroid C0 BEFORE literal material forcing data.
Closed exterior C0 and genuine per-time spatial FD/div-curl/full-ball and
sphere bounds yield forcing order-one SUM before its sharp norm bound.
The physical t/eta² clock is the ORIGINAL global clock.

Literal AE initial equality with the zero chart gives intrinsic modes
exactly zero. True signed inverse gain supplies SUM BEFORE the original
positive corrected value is bounded by16*Cd*A*eta² at inclusive kappa<=1/4.
No Pe, time infinity, forcing/moment/energy/budget certificate, graph path,
contour ODE or continuation is assumed. A later transported tag is not
asserted to be a disk merely from its height or rearrangement.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialInitialCorrectedBoundC0
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerSlowPhysicalEvolution
open scoped Topology
local notation "E"=>Space ℤ

theorem source_bound {η ε κ H R Rtag A:ℝ} (hη:0<η) (hε:ε^2=1)
    (hκ:0≤κ) (hκmax:κ≤1/4) (hH:0<H)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
    (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hmass:(∫x:Plane,μ₀ x)=1)
    {b₀:Plane} (hInitial:μ 0=ᵐ[volume] initialDensity hκ η b₀ (0:E))
    (hR:0<R) (hRtag:0≤Rtag) (hηR:η≤R/4)
    (hCarrier:∀t∈Icc (0:ℝ) H,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rtag→μ t x=0)
    {V:ℝ→Plane→Plane}
    (hV:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) H ×ˢ univ))
    {U:ℝ→Set Plane} (hU:∀t∈Icc (0:ℝ) H,IsOpen (U t))
    (hDV:∀t∈Icc (0:ℝ) H,DifferentiableOn ℝ (V t) (U t))
    (hDiv:∀t∈Icc (0:ℝ) H,∀x∈U t,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hCurl:∀t∈Icc (0:ℝ) H,∀x∈U t,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    (hBall:∀t∈Icc (0:ℝ) H,Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) R⊆U t)
    (hA:∀t∈Icc (0:ℝ) H,∀x∈Metric.sphere (MaterialDiskForcingTime.firstMoment μ t) R,
      ‖fderiv ℝ (V t) x‖≤A):
    Summable (fun m=>weight κ 1 m*‖WienerIntrinsicProfile.corrected η ε V μ 0 m‖) ∧
      wienerNorm κ 1 (WienerIntrinsicProfile.corrected η ε V μ 0)≤
        16*DiskForcingCoefficients.boundConstant*A*η^2:=by
  have hData:=MaterialDiskForcingC0.properties hη hR hRtag hηR
    hflow htransport h1 hTop hmass hCarrier hV hU hDV hDiv hCurl hBall hA
  have hF:Summable (fun m=>weight κ 1 m*‖MaterialDiskForcingTime.forcing η V μ 0 m‖) ∧
      wienerNorm κ 1 (MaterialDiskForcingTime.forcing η V μ 0)≤
        (4*DiskForcingCoefficients.boundConstant)*A*η^2:=by
    simpa only [zero_div] using hData.2.2.2 κ hκmax 0 ⟨le_rfl,hH.le⟩
  have hReal:WienerReality.reality (0:E)=0:=by
    apply lp.ext
    funext m
    simp only [WienerReality.reality_apply,lp.coeFn_zero,Pi.zero_apply,star_zero]
  have hRep:WienerIntrinsicProfile.Represents η (μ 0) κ b₀ (0:E):=
    ⟨hκ,by simp,by simp,hReal,hInitial⟩
  have hModes:WienerIntrinsicProfile.modes η (μ 0)=0:=by
    rw [WienerIntrinsicProfile.modes_eq hη hRep]
    funext m
    simp [coefficients]
  have hState:WienerIntrinsicProfile.corrected η ε V μ 0=
      inverse ε (MaterialDiskForcingTime.forcing η V μ 0):=by
    simp only [WienerIntrinsicProfile.corrected,mul_zero,hModes,CircularForcingCorrection.state,zero_add]
  have hInv:=inverse_gain hε _ hF.1
  rw [hState]
  refine ⟨hInv.1,?_⟩
  have h2:0≤wienerNorm κ 2 (inverse ε (MaterialDiskForcingTime.forcing η V μ 0)):=
    tsum_nonneg (fun m=>mul_nonneg (weight_pos κ 2 m).le (norm_nonneg _))
  nlinarith only [hInv.2.2,hF.2,h2]

end EulerLean.Patch.MaterialInitialCorrectedBoundC0

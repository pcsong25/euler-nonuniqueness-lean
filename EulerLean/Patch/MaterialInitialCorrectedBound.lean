import EulerLean.Patch.MaterialGlobalForcing
import EulerLean.Patch.WienerIntrinsicProfile
import EulerLean.Patch.WienerSlowPhysicalEvolution

/-!
# Actual intrinsic corrected bound for the original initial disk

Source PDF26/87. The SAME original RLF/tag, provisional carrier and local
smooth exterior derive genuine disk-forcing summability and its sharp
closed-time bound. Actual AE equality of the time-zero tag with the
literal zero chart gives intrinsic physical modes exactly zero. The
proved inverse multiplier gain supplies summability BEFORE the corrected
norm is bounded by 16*Cd*A*eta^2, at the inclusive initial strip <=1/4.
No forcing certificate, graph path, assigned modes, contour ODE, energy
or continuation budget is assumed. The corrected array is the original
global-clock one, with its literal value at zero retained.
-/

noncomputable section
namespace EulerLean.Patch.MaterialInitialCorrectedBound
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
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    (hTube:∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) R,(t,x)∈U)
    (hA:∀t∈Ioo (0:ℝ) H,∀z∈Metric.sphere (0:Plane) R,
      ‖fderiv ℝ (V t) (MaterialDiskForcingTime.firstMoment μ t+z)‖≤A):
    Summable (fun m=>weight κ 1 m*‖WienerIntrinsicProfile.corrected η ε V μ 0 m‖) ∧
      wienerNorm κ 1 (WienerIntrinsicProfile.corrected η ε V μ 0)≤
        16*DiskForcingCoefficients.boundConstant*A*η^2:=by
  have hsq:0<η^2:=sq_pos_of_pos hη
  have hClock:η^2*(H/η^2)=H:=mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne')
  have hData:=MaterialGlobalForcing.exists_data (div_pos hH hsq) hη hR hRtag hηR
    (by simpa only [hClock] using hflow) (by simpa only [hClock] using htransport)
    h1 hTop hmass (by simpa only [hClock] using hCarrier) hU hV hDiv hCurl
    (by simpa only [hClock] using hTube) (by simpa only [hClock] using hA)
  obtain ⟨_,_,Pe,N,_,_,_,_,_,_,_,_,hForce⟩:=hData
  have hF:=hForce κ hκmax 0 ⟨le_rfl,(div_pos hH hsq).le⟩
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

end EulerLean.Patch.MaterialInitialCorrectedBound

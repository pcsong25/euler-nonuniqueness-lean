/-
Closed spatial data and actual interior C1 give one fixed physical
interaction horizon BEFORE every scale and exterior history, source PDF26/86--87. All numerical guards are discharged by the
single prior choice of constants; actual maximal-prefix continuation is
then applied to each given original transported disk. The loss is fixed
before the scale and also absorbs the fixed-gap difference constant.
This proves uniform all-time actual profile membership and its original
corrected budget. The matching stream is constructed inside the genuine
continuation; no endpoint temporal jet is assumed. Global C1/source
equations and remaining comparison
packaging are separate consequences; no final main theorem is asserted.
-/
import EulerLean.Patch.WienerAdmissibleContinuationC1
import EulerLean.Patch.MaterialContinuationParameters
import EulerLean.Patch.WienerDifferenceRadiusBounds

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerUniformAdmissibilityC1
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerAdmissiblePrefix
open scoped Topology

theorem exists_parameters {Rext κstar A M:ℝ} (hRext:0<Rext) (hκpos:0<κstar)
    (hκmax:κstar≤1/4) (hA:0≤A) (hM:0≤M):
    ∃K>0,∃Kloc>0,∃Λ>0,∃τ>0,∃η₀>0,
      Kloc=8*(K+16*DiskForcingCoefficients.boundConstant*A+1) ∧ η₀<Rext/16 ∧
      Λ*τ≤κstar/4 ∧ 3*WienerMaterialResidualTame.boundConstant A M*(K+1)<Λ ∧
      (3/2:ℝ)*WienerDifferenceRadiusBounds.boundConstant A
        (K+16*DiskForcingCoefficients.boundConstant*A) (κstar/2)<Λ ∧
      (3/2:ℝ)*(32768*Kloc+2000*A)+Kloc<Λ ∧
      (∀η∈Ioc (0:ℝ) η₀,η≤(Rext/32)/16 ∧ η≤1 ∧ 0<Kloc*η^2 ∧
        Kloc*η^2≤min ((Rext/32)/64) (1/1024:ℝ) ∧
        (K+16*DiskForcingCoefficients.boundConstant*A)*η^2≤Kloc*η^2/8 ∧
        (K+16*DiskForcingCoefficients.boundConstant*A)*η^2≤1/1024) ∧
      ∀{η H ε:ℝ},η∈Ioc (0:ℝ) η₀→H∈Ioc (0:ℝ) τ→ε^2=1→
    ∀{u X Y:ℝ→Plane→Plane} (_hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (_htransport:Flow.ExactTransportOn H μ μ₀ X)
    (_h1:MemLp μ₀ 1 volume) (_hTop:MemLp μ₀ ⊤ volume) (_hmass:(∫x:Plane,μ₀ x)=1)
    (_hμ:AEMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    (_hCarrier:∀t∈Icc (0:ℝ) H,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) (Rext/4)→μ t x=0)
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (_hU:IsOpen U)
    (_hVC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) H ×ˢ univ))
    (_hV:ContDiffOn ℝ 1 (Function.uncurry V) U)
    (_hG:ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian (Function.uncurry V)) U)
    (_hSlice:∀t∈Icc (0:ℝ) H,ContDiffOn ℝ (⊤:ℕ∞) (V t)
      (Metric.ball (MaterialDiskForcingTime.firstMoment μ t) Rext))
    (_hJ:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (V p.1) p.2)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) H ∧ p.2∈Metric.ball (MaterialDiskForcingTime.firstMoment μ p.1) Rext})
    (_hDivClosed:∀t∈Icc (0:ℝ) H,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment μ t) Rext,
      LinearMap.trace ℝ Plane (fderiv ℝ (V t) x).toLinearMap=0)
    (_hCurlClosed:∀t∈Icc (0:ℝ) H,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment μ t) Rext,
      PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    (_hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    (_hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    (_hTube:∀t∈Ioo (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,(t,x)∈U)
    (_hBound:∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,
      ‖fderiv ℝ (V t) x‖≤A)
    (_hMat:∀t∈Ioo (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (deriv (MaterialDiskForcingTime.firstMoment μ) t) (t,x)‖≤M)
    (_hfield:∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,
      u t x=canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+V t x)
    {b₀:Plane} (_hInitial:μ 0=ᵐ[volume] fun x=>DiskDensity.density η (x-b₀)),
    ∀t∈Icc (0:ℝ) H,AdmissibleAt η ε κstar Λ
      ((K+16*DiskForcingCoefficients.boundConstant*A)*η^2)
      (16*DiskForcingCoefficients.boundConstant*A*η^2)
      (WienerMaterialResidualTame.boundConstant A M*(K+1)*η^2) V μ t:=by
  let F:ℝ:=16*DiskForcingCoefficients.boundConstant*A
  let extra:ℝ→ℝ:=fun k=>max 0 (WienerDifferenceRadiusBounds.boundConstant A (k+F) (κstar/2))
  obtain ⟨K,hK,Kloc,hKloc,Λ,hΛ,τ,hτ,η₀,hη₀,hLevel,hηR,hAbs,hDiff,hSmall,hTimes⟩:=
    MaterialContinuationParameters.choose extra hA hM (by positivity:0<Rext/32) hκpos
      (fun k=>le_max_left _ _)
  have hF:0≤F:=by have hh:=DiskForcingCoefficients.boundConstant_pos.le;dsimp only [F];positivity
  have hK0:0<K:=hF.trans_lt hK
  have hEta:η₀<Rext/16:=hηR.trans (by linarith only [hRext])
  have hExtra:WienerDifferenceRadiusBounds.boundConstant A (K+F) (κstar/2)≤extra K:=le_max_right _ _
  have hDiff':(3/2:ℝ)*WienerDifferenceRadiusBounds.boundConstant A (K+F) (κstar/2)<Λ:=
    (mul_le_mul_of_nonneg_left hExtra (by norm_num)).trans_lt hDiff
  have hSlope:(3/2:ℝ)*(32768*Kloc+2000*A)+Kloc<Λ:=by
    have hs:=hSmall (η₀/2) ⟨half_pos hη₀,half_le_self hη₀.le⟩
    have hh:=hs.2.2.2.2.2.2 1 (by norm_num)
    simp only [abs_one,mul_one] at hh
    have he:(3/2:ℝ)*(32768*(Kloc*(η₀/2)^2)+2000*A*(η₀/2)^2)+Kloc*(η₀/2)^2=
        ((3/2:ℝ)*(32768*Kloc+2000*A)+Kloc)*(η₀/2)^2:=by ring
    rw [he] at hh
    exact (mul_lt_mul_iff_of_pos_right (sq_pos_of_pos (half_pos hη₀))).mp hh
  refine ⟨K,hK0,Kloc,hKloc,Λ,hΛ,τ,hτ,η₀,hη₀,hLevel,hEta,(hTimes τ ⟨hτ.le,le_rfl⟩).2.1,
    hAbs,hDiff',hSlope,?_,?_⟩
  · intro η hη
    have hs:=hSmall η hη
    exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2.1⟩
  · intro η H ε hη hH hε u X Y hflow μ μ₀ htransport h1 hTop hmass hμ hCarrier V U hU hVC hV hG hSlice hJ hDivClosed hCurlClosed hDiv hCurl
      hTube hBound hMat hfield b₀ hInitial
    have hs:=hSmall η hη
    have hRange:∀t∈Icc (0:ℝ) H,κstar/2≤κstar-Λ*t:=by
      intro t ht
      have hh:=(hTimes t ⟨ht.1,ht.2.trans hH.2⟩).2.2.1
      linarith only [hh,hκpos]
    exact WienerAdmissibleContinuationC1.admissible_all hH.1 hη.1 hε hκmax hΛ.le
      (by positivity:0<κstar/4) (by linarith only [hκpos]:κstar/4<κstar/2)
      hK0.le hKloc hRext (by positivity:0≤Rext/4) hA hM hRange le_rfl
      hs.2.2.2.2.1 hs.2.2.2.1 hs.1 hSlope hAbs.le (hTimes H ⟨hH.1.le,hH.2⟩).1
      hflow htransport h1 hTop hmass hμ hCarrier hU hVC hV hG hSlice hJ hDivClosed hCurlClosed hDiv hCurl hTube hBound hMat hfield hInitial

end EulerLean.Patch.WienerUniformAdmissibilityC1

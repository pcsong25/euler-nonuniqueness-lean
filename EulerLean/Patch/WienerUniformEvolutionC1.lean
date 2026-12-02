/-
Uniform actual source evolution, source PDF26--27/86--88. ONE choice of
constants precedes every scale, history, sign and cutoff. Actual source
transport, literal disk data and actual closed spatial/interior C1 exterior bounds prove
whole-interval admissibility before selecting ONE global base-radius path.
The selected path has its ORIGINAL coefficient and raw-centroid equations,
closed continuity, interior C1 and genuine GLOBAL-strip sums and caps.
No profile, ODE, energy, path regularity or slow local growth is supplied.
The original arbitrary-T0 restriction is an independent same-function
adapter; here the physical horizon is any positive H at most the chosen tau.
-/
import EulerLean.Patch.WienerUniformAdmissibilityC1
import EulerLean.Patch.WienerAdmissibleEvolutionC1

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerUniformEvolutionC1
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerAdmissiblePrefix WienerSlowPhysicalEvolution
open scoped Topology
local notation "E"=>Space ℤ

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
    ∀{u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
    (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hmass:(∫x:Plane,μ₀ x)=1)
    (_hμ:AEMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    (hCarrier:∀t∈Icc (0:ℝ) H,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) (Rext/4)→μ t x=0)
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hVC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) H ×ˢ univ))
    (hV:ContDiffOn ℝ 1 (Function.uncurry V) U)
    (hG:ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian (Function.uncurry V)) U)
    (hSlice:∀t∈Icc (0:ℝ) H,ContDiffOn ℝ (⊤:ℕ∞) (V t)
      (Metric.ball (MaterialDiskForcingTime.firstMoment μ t) Rext))
    (hJ:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (V p.1) p.2)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) H ∧ p.2∈Metric.ball (MaterialDiskForcingTime.firstMoment μ p.1) Rext})
    (hDivClosed:∀t∈Icc (0:ℝ) H,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment μ t) Rext,
      LinearMap.trace ℝ Plane (fderiv ℝ (V t) x).toLinearMap=0)
    (hCurlClosed:∀t∈Icc (0:ℝ) H,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment μ t) Rext,
      PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    (hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    (hTube:∀t∈Ioo (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,(t,x)∈U)
    (hBound:∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,
      ‖fderiv ℝ (V t) x‖≤A)
    (hMat:∀t∈Ioo (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (deriv (MaterialDiskForcingTime.firstMoment μ) t) (t,x)‖≤M)
    (hfield:∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,
      u t x=canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+V t x)
    {b₀:Plane} (hInitial:μ 0=ᵐ[volume] fun x=>DiskDensity.density η (x-b₀)),
    (∀t∈Icc (0:ℝ) H,AdmissibleAt η ε κstar Λ
      ((K+16*DiskForcingCoefficients.boundConstant*A)*η^2)
      (16*DiskForcingCoefficients.boundConstant*A*η^2)
      (WienerMaterialResidualTame.boundConstant A M*(K+1)*η^2) V μ t) ∧
    ∃g:ℝ→E,Continuous g ∧ ContDiffOn ℝ 1 g (Ioo 0 (H/η^2)) ∧
      ContinuousOn (fun s=>MaterialDiskForcingTime.firstMoment μ (η^2*s)) (Icc 0 (H/η^2)) ∧
      ContDiffOn ℝ 1 (fun s=>MaterialDiskForcingTime.firstMoment μ (η^2*s)) (Ioo 0 (H/η^2)) ∧
      (∀s∈Icc (0:ℝ) (H/η^2),WienerReality.reality (g s)=g s ∧ WienerProjections.low (g s)=0 ∧ ‖g s‖≤((K+16*DiskForcingCoefficients.boundConstant*A)*η^2) ∧
        μ (η^2*s)=ᵐ[volume] initialDensity (by positivity : 0≤κstar/4) η (MaterialDiskForcingTime.firstMoment μ (η^2*s)) (g s) ∧
        coefficients (weight (κstar/4) 1) (g s)=WienerIntrinsicProfile.modes η (μ (η^2*s)) ∧
        Integrable (fun x:Plane=>μ (η^2*s) x • x) volume ∧
        Summable (fun m=>weight (κstar/4) 2 m*‖coefficients (weight (κstar/4) 1) (g s) m‖) ∧
        wienerNorm (κstar/4) 2 (coefficients (weight (κstar/4) 1) (g s))≤WienerDerivativeGain.gainConstant (κstar/4) (κstar/2)*((K+16*DiskForcingCoefficients.boundConstant*A)*η^2) ∧
        Summable (fun m=>weight (κstar-(Λ*η^2)*s) 1 m*‖coefficients (weight (κstar/4) 1) (g s) m‖) ∧
        wienerNorm (κstar-(Λ*η^2)*s) 1 (coefficients (weight (κstar/4) 1) (g s))≤((K+16*DiskForcingCoefficients.boundConstant*A)*η^2)) ∧
      (∀s∈Ioo (0:ℝ) (H/η^2),
        HasDerivAt (fun z=>MaterialDiskForcingTime.firstMoment μ (η^2*z))
          (η • RadialExteriorOperator.mean η (V (η^2*s)) (MaterialDiskForcingTime.firstMoment μ (η^2*s))
            (WienerAreaChartGeometry.radialCoefficients (by positivity : 0≤κstar/4) (g s))) s ∧
        ∀m:ℤ,HasDerivAt (fun z=>coefficients (weight (κstar/4) 1) (g z) m)
          (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight (κstar/4) 1) (g s)) m+
            ChartAreaNormalRemainder.reducedCoefficients (by positivity : 0≤κstar/4) ε (g s) m+
            WienerSourceNormalRate.forcing (by positivity : 0≤κstar/4) η (V (η^2*s))
              (MaterialDiskForcingTime.firstMoment μ (η^2*s)) (g s) m else 0) s) ∧
      g 0=0:=by
  obtain ⟨K,hK,Kloc,hKloc,Λ,hΛ,τ,hτ,η₀,hη₀,hLevel,hηR,hTime,hAbs,hDiff,hSlope,hSmall,hUniform⟩:=
    WienerUniformAdmissibilityC1.exists_parameters hRext hκpos hκmax hA hM
  refine ⟨K,hK,Kloc,hKloc,Λ,hΛ,τ,hτ,η₀,hη₀,hLevel,hηR,hTime,hAbs,hDiff,hSlope,hSmall,?_⟩
  intro η H ε hη hH hε u X Y hflow μ μ₀ htransport h1 hTop hmass hμ hCarrier V U hU hVC hV hG hSlice hJ hDivClosed hCurlClosed hDiv hCurl
    hTube hBound hMat hfield b₀ hInitial
  have hAd:=hUniform hη hH hε hflow htransport h1 hTop hmass hμ hCarrier hU hVC hV hG hSlice hJ hDivClosed hCurlClosed hDiv hCurl
    hTube hBound hMat hfield hInitial
  have hs:=hSmall η hη
  have hRange:∀s∈Icc (0:ℝ) H,κstar/2≤κstar-Λ*s:=by
    intro s ht
    have hh:=mul_le_mul_of_nonneg_left (ht.2.trans hH.2) hΛ.le
    linarith only [hh,hTime,hκpos]
  have hεne:ε≠0:=by
    intro hz
    rw [hz] at hε
    norm_num at hε
  obtain ⟨g,hg,hgD,hb,hbD,hGood,hODE,hZero⟩:=
    WienerAdmissibleEvolutionC1.exists_path hH.1.le hη.1 hεne hκmax hΛ.le
      (by positivity : 0<κstar/4) (by linarith only [hκpos] : κstar/4<κstar/2)
      hRext hA hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.1
      hflow htransport h1 hTop hmass hμ hVC hSlice hJ hDivClosed hCurlClosed hBound hfield hRange hAd
  exact ⟨hAd,g,hg,hgD,hb,hbD,hGood,hODE,hZero b₀ hInitial⟩

end EulerLean.Patch.WienerUniformEvolutionC1

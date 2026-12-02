/-
Literal source inputs, source PDF26--27 (3.14)--(3.15). ONE prior choice
of constants depends only on the source radius, analytic radius and
material norm budget. The actual normalized translated OPEN disk, true
provisional essential support, original RLF/exact transport and literal
extended supremum of the two exterior L-infinity norms give the SAME
global analytic profile through exactly min(T0,tau). Initial Lp, mass,
current positivity, AE carrier, raw norm finiteness and pointwise bounds
are all proved before the constructor applies. No such certificate,
analytic path, evolution equation or local growth is supplied.
-/
import EulerLean.Patch.WienerOriginalSourceEvolution
import EulerLean.Patch.WienerSourceInitialData
import EulerLean.Patch.MaterialSourceNormBounds

noncomputable section
namespace EulerLean.Patch.WienerLiteralSourceEvolution
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerAdmissiblePrefix WienerSlowPhysicalEvolution
open scoped Topology ENNReal
local notation "E"=>Space ℤ

theorem exists_parameters {Rext κstar M:ℝ} (hRext:0<Rext) (hκpos:0<κstar)
    (hκmax:κstar≤1/4) (hM:0≤M):
    ∃K>0,∃Kloc>0,∃Λ>0,∃τ>0,∃η₀>0,
      Kloc=8*(K+16*DiskForcingCoefficients.boundConstant*M+1) ∧ η₀<Rext/16 ∧
      Λ*τ≤κstar/4 ∧ 3*WienerMaterialResidualTame.boundConstant M M*(K+1)<Λ ∧
      (3/2:ℝ)*WienerDifferenceRadiusBounds.boundConstant M
        (K+16*DiskForcingCoefficients.boundConstant*M) (κstar/2)<Λ ∧
      (3/2:ℝ)*(32768*Kloc+2000*M)+Kloc<Λ ∧
      (∀η∈Ioc (0:ℝ) η₀,η≤(Rext/32)/16 ∧ η≤1 ∧ 0<Kloc*η^2 ∧
        Kloc*η^2≤min ((Rext/32)/64) (1/1024:ℝ) ∧
        (K+16*DiskForcingCoefficients.boundConstant*M)*η^2≤Kloc*η^2/8 ∧
        (K+16*DiskForcingCoefficients.boundConstant*M)*η^2≤1/1024) ∧
      ∀{η T₀ ε:ℝ},η∈Ioc (0:ℝ) η₀→0<T₀→ε^2=1→
    ∀{u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T₀ u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn T₀ μ μ₀ X)
    (_hμ:AEMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 T₀)).prod (volume:Measure Plane)))
    (hSupport:∀t∈Icc (0:ℝ) T₀,SourceEssentialSupport.essentialSupport (μ t)⊆
      Metric.ball (MaterialDiskForcingTime.firstMoment μ t) (Rext/4))
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    (hTube:∀t∈Icc (0:ℝ) T₀,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,(t,x)∈U)
    (hNorm:(⨆t:Icc (0:ℝ) T₀,
      eLpNorm (fderiv ℝ (V t)) ⊤
        ((volume:Measure Plane).restrict (Metric.ball (MaterialDiskForcingTime.firstMoment μ t) Rext))+
      eLpNorm (fun x=>MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (deriv (MaterialDiskForcingTime.firstMoment μ) t) (t,x)) ⊤
        ((volume:Measure Plane).restrict (Metric.ball (MaterialDiskForcingTime.firstMoment μ t) Rext)))
      ≤ENNReal.ofReal M)
    (hfield:∀t∈Icc (0:ℝ) T₀,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,
      u t x=canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+V t x)
    {b₀:Plane} (hInitial:μ 0=ᵐ[volume] fun x=>DiskDensity.density η (x-b₀)),
    let H:=min T₀ τ
    (∀t∈Icc (0:ℝ) H,AdmissibleAt η ε κstar Λ
      ((K+16*DiskForcingCoefficients.boundConstant*M)*η^2)
      (16*DiskForcingCoefficients.boundConstant*M*η^2)
      (WienerMaterialResidualTame.boundConstant M M*(K+1)*η^2) V μ t) ∧
    ∃g:ℝ→E,Continuous g ∧ ContDiffOn ℝ 1 g (Ioo 0 (H/η^2)) ∧
      ContinuousOn (fun s=>MaterialDiskForcingTime.firstMoment μ (η^2*s)) (Icc 0 (H/η^2)) ∧
      ContDiffOn ℝ 1 (fun s=>MaterialDiskForcingTime.firstMoment μ (η^2*s)) (Ioo 0 (H/η^2)) ∧
      (∀s∈Icc (0:ℝ) (H/η^2),WienerReality.reality (g s)=g s ∧ WienerProjections.low (g s)=0 ∧ ‖g s‖≤((K+16*DiskForcingCoefficients.boundConstant*M)*η^2) ∧
        μ (η^2*s)=ᵐ[volume] initialDensity (by positivity : 0≤κstar/4) η (MaterialDiskForcingTime.firstMoment μ (η^2*s)) (g s) ∧
        coefficients (weight (κstar/4) 1) (g s)=WienerIntrinsicProfile.modes η (μ (η^2*s)) ∧
        Integrable (fun x:Plane=>μ (η^2*s) x • x) volume ∧
        Summable (fun m=>weight (κstar/4) 2 m*‖coefficients (weight (κstar/4) 1) (g s) m‖) ∧
        wienerNorm (κstar/4) 2 (coefficients (weight (κstar/4) 1) (g s))≤WienerDerivativeGain.gainConstant (κstar/4) (κstar/2)*((K+16*DiskForcingCoefficients.boundConstant*M)*η^2) ∧
        Summable (fun m=>weight (κstar-(Λ*η^2)*s) 1 m*‖coefficients (weight (κstar/4) 1) (g s) m‖) ∧
        wienerNorm (κstar-(Λ*η^2)*s) 1 (coefficients (weight (κstar/4) 1) (g s))≤((K+16*DiskForcingCoefficients.boundConstant*M)*η^2)) ∧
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
  obtain ⟨K,hK,Kloc,hKloc,Λ,hΛ,τ,hτ,η₀,hη₀,hLevel,hηR,hTime,hAbs,hDiff,hSlope,hSmall,hAll⟩:=
    WienerOriginalSourceEvolution.exists_parameters hRext hκpos hκmax hM hM
  refine ⟨K,hK,Kloc,hKloc,Λ,hΛ,τ,hτ,η₀,hη₀,hLevel,hηR,hTime,hAbs,hDiff,hSlope,hSmall,?_⟩
  intro η T₀ ε hη hT₀ hε u X Y hflow μ μ₀ htransport hμ hSupport V U hU hV hDiv hCurl
    hTube hNorm hfield b₀ hInitial
  have hInit:=WienerSourceInitialData.initial_properties hT₀.le hη.1 hflow htransport hInitial
  have hCarrier:=WienerSourceInitialData.carrier_of_essential_support hT₀.le hη.1 hflow htransport
    hInitial hSupport
  have hBounds:=MaterialSourceNormBounds.source_bounds_of_iSup hRext hM hU hV hTube hNorm
  exact hAll hη hT₀ hε hflow htransport (hInit.1 1) (hInit.1 ⊤) hInit.2.2 hμ hCarrier
    hU hV hDiv hCurl hTube
    (fun t ht x hx=>(hBounds t ht).2.2 x hx |>.1)
    (fun t ht x hx=>(hBounds t (Ioo_subset_Icc_self ht)).2.2 x hx |>.2)
    hfield hInitial

end EulerLean.Patch.WienerLiteralSourceEvolution

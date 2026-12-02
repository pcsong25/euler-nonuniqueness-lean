/-
Endpoint-insensitive source graph, source PDF26--27/82--88. ONE prior
choice of constants precedes all scales, signs, original lifetimes and
histories. The material norm is required ONLY at interior times; actual
transport and provisional support derive raw-centroid continuity, and
actual spatial Jacobian C0 on the FULL CLOSED moving tube extends
gradient bounds to the closed interval. Closed spatial slices remain
smooth, while actual V and its spatial Jacobian are C1 only on the
interior open tube; no temporal infinity is inferred.
No outside-time values or endpoint material jets of the density enter
any budget. The SAME global profile, original interior equations and
ALL absolute graph/deformation/support conclusions hold through exactly
H=min(T0,tau). No Lp/mass/carrier/path/regularity/ODE conclusion is input.
-/
import EulerLean.Patch.WienerOriginalSourceEvolutionC1
import EulerLean.Patch.SourceInteriorNormBoundsC1
import EulerLean.Patch.WienerAdmissibleGraph

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerInteriorSourceGraphC1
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
    (hVC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) T₀ ×ˢ univ))
    (hV:ContDiffOn ℝ 1 (Function.uncurry V) U)
    (hG:ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian (Function.uncurry V)) U)
    (hSlice:∀t∈Icc (0:ℝ) T₀,ContDiffOn ℝ (⊤:ℕ∞) (V t)
      (Metric.ball (MaterialDiskForcingTime.firstMoment μ t) Rext))
    (hJ:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (V p.1) p.2)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) T₀ ∧ p.2∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ p.1) Rext})
    (hDivClosed:∀t∈Icc (0:ℝ) T₀,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment μ t) Rext,
      LinearMap.trace ℝ Plane (fderiv ℝ (V t) x).toLinearMap=0)
    (hCurlClosed:∀t∈Icc (0:ℝ) T₀,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment μ t) Rext,
      PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    (hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    (hTube:∀t∈Ioo (0:ℝ) T₀,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,(t,x)∈U)
    (hNorm:(⨆t:Ioo (0:ℝ) T₀,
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
      g 0=0 ∧
      (∀t:Icc (0:ℝ) H,WienerAdmissibleGraph.Properties (by positivity : 0≤κstar/4)
        η κstar Λ (K+16*DiskForcingCoefficients.boundConstant*M) μ t (g (t/η^2))):=by
  obtain ⟨K,hK,Kloc,hKloc,Λ,hΛ,τ,hτ,η₀,hη₀,hLevel,hηR,hTime,hAbs,hDiff,hSlope,hSmall,hAll⟩:=
    WienerOriginalSourceEvolutionC1.exists_parameters hRext hκpos hκmax hM hM
  refine ⟨K,hK,Kloc,hKloc,Λ,hΛ,τ,hτ,η₀,hη₀,hLevel,hηR,hTime,hAbs,hDiff,hSlope,hSmall,?_⟩
  intro η T₀ ε hη hT₀ hε u X Y hflow μ μ₀ htransport hμ hSupport V U hU hVC hV hG hSlice hJ hDivClosed hCurlClosed hDiv hCurl
    hTube hNorm hfield b₀ hInitial
  have hInit:=WienerSourceInitialData.initial_properties hT₀.le hη.1 hflow htransport hInitial
  have hCarrier:=WienerSourceInitialData.carrier_of_essential_support hT₀.le hη.1 hflow htransport
    hInitial hSupport
  have hBounds:=SourceInteriorNormBoundsC1.source_bounds hRext hT₀ hM hη.1
    hflow htransport hInitial hSupport hU hG hTube hJ hNorm
  obtain ⟨hAd,g,hg,hgD,hb,hbD,hGood,hODE,hZero⟩:=hAll hη hT₀ hε hflow htransport
    (hInit.1 1) (hInit.1 ⊤) hInit.2.2 hμ hCarrier hU hVC hV hG hSlice
    (hJ.mono (fun p hp=>⟨hp.1,Metric.ball_subset_closedBall hp.2⟩))
    hDivClosed hCurlClosed hDiv hCurl hTube hBounds.2.1 hBounds.2.2 hfield hInitial
  let H:=min T₀ τ
  have hClock (t:ℝ):η^2*(t/η^2)=t:=mul_div_cancel₀ _ (pow_ne_zero 2 hη.1.ne')
  have hCore (t:Icc (0:ℝ) H):t.val/η^2∈Icc (0:ℝ) (H/η^2):=
    ⟨div_nonneg t.property.1 (sq_nonneg η),
      (div_le_div_iff_of_pos_right (sq_pos_of_pos hη.1)).mpr t.property.2⟩
  have hModes (t:Icc (0:ℝ) H):coefficients (weight (κstar/4) 1) (g (t/η^2))=
      WienerIntrinsicProfile.modes η (μ t):=by
    simpa only [hClock] using (hGood (t/η^2) (hCore t)).2.2.2.2.1
  have hRange:∀t∈Icc (0:ℝ) H,κstar/4≤κstar/2-Λ*t:=by
    intro t ht
    have hh:=mul_le_mul_of_nonneg_left (ht.2.trans (min_le_right T₀ τ)) hΛ.le
    linarith only [hh,hTime]
  have hGraph:=WienerAdmissibleGraph.bounds (by positivity : 0≤κstar/4) hη.1 hκpos
    (hSmall η hη).2.2.2.2.2 hAd hRange (fun t=>g (t/η^2)) hModes
  exact ⟨hAd,g,hg,hgD,hb,hbD,hGood,hODE,hZero,hGraph.2⟩

end EulerLean.Patch.WienerInteriorSourceGraphC1

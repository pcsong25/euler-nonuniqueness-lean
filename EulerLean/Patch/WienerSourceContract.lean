/-
Transparent source interfaces for the final Lemma3.4 assembly, PDF26--27.
History lists ONLY the manuscript's actual bounded-vorticity transport,
provisional support, original smooth exterior and literal3.15 hypotheses.
It contains no analytic profile, ODE, energy or desired conclusion.
Only interior material derivatives enter History. The actual source
adapter derives closed-time gradient bounds by continuity, so arbitrary
values of the density outside its original interval do not affect it.
Evolution is a transparent OUTPUT predicate for the already constructed
same core-time graph, actual original equations and full physical graph
bounds. It is never assumed as an existence or PDE certificate.
-/
import EulerLean.Patch.WienerLiteralSourceGraph

noncomputable section
namespace EulerLean.Patch.WienerSourceContract
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerSlowPhysicalEvolution
open scoped Topology ENNReal
local notation "E"=>Space ℤ

def History {T η ε R M:ℝ} (u X Y:ℝ→Plane→Plane) (μ:ℝ→Plane→ℝ) (μ₀:Plane→ℝ)
    (V:ℝ→Plane→Plane) (U:Set (ℝ×Plane)) (b₀:Plane):Prop:=
  Flow.IsInvertibleRegularLagrangianFlowOn T u X Y ∧ Flow.ExactTransportOn T μ μ₀ X ∧
    AEMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)) ∧
    (∀t∈Icc (0:ℝ) T,SourceEssentialSupport.essentialSupport (μ t)⊆
      Metric.ball (MaterialDiskForcingTime.firstMoment μ t) (R/4)) ∧
    IsOpen U ∧ ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U ∧
    (∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0) ∧
    (∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0) ∧
    (∀t∈Icc (0:ℝ) T,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) R,(t,x)∈U) ∧
    (⨆t:Ioo (0:ℝ) T,
      eLpNorm (fderiv ℝ (V t)) ⊤
        ((volume:Measure Plane).restrict (Metric.ball (MaterialDiskForcingTime.firstMoment μ t) R))+
      eLpNorm (fun x=>MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (deriv (MaterialDiskForcingTime.firstMoment μ) t) (t,x)) ⊤
        ((volume:Measure Plane).restrict (Metric.ball (MaterialDiskForcingTime.firstMoment μ t) R)))
      ≤ENNReal.ofReal M ∧
    (∀t∈Icc (0:ℝ) T,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) R,
      u t x=canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+V t x) ∧
    (μ 0=ᵐ[volume] fun x=>DiskDensity.density η (x-b₀))

def Evolution {η H ε κstar Λ J:ℝ} (hκpos:0<κstar) (μ:ℝ→Plane→ℝ)
    (V:ℝ→Plane→Plane) (g:ℝ→E):Prop:=
  Continuous g ∧ ContDiffOn ℝ 1 g (Ioo 0 (H/η^2)) ∧
      ContinuousOn (fun s=>MaterialDiskForcingTime.firstMoment μ (η^2*s)) (Icc 0 (H/η^2)) ∧
      ContDiffOn ℝ 1 (fun s=>MaterialDiskForcingTime.firstMoment μ (η^2*s)) (Ioo 0 (H/η^2)) ∧
      (∀s∈Icc (0:ℝ) (H/η^2),WienerReality.reality (g s)=g s ∧ WienerProjections.low (g s)=0 ∧ ‖g s‖≤(J*η^2) ∧
        μ (η^2*s)=ᵐ[volume] initialDensity (by positivity : 0≤κstar/4) η (MaterialDiskForcingTime.firstMoment μ (η^2*s)) (g s) ∧
        coefficients (weight (κstar/4) 1) (g s)=WienerIntrinsicProfile.modes η (μ (η^2*s)) ∧
        Integrable (fun x:Plane=>μ (η^2*s) x • x) volume ∧
        Summable (fun m=>weight (κstar/4) 2 m*‖coefficients (weight (κstar/4) 1) (g s) m‖) ∧
        wienerNorm (κstar/4) 2 (coefficients (weight (κstar/4) 1) (g s))≤WienerDerivativeGain.gainConstant (κstar/4) (κstar/2)*(J*η^2) ∧
        Summable (fun m=>weight (κstar-(Λ*η^2)*s) 1 m*‖coefficients (weight (κstar/4) 1) (g s) m‖) ∧
        wienerNorm (κstar-(Λ*η^2)*s) 1 (coefficients (weight (κstar/4) 1) (g s))≤(J*η^2)) ∧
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
        η κstar Λ J μ t (g (t/η^2)))

end EulerLean.Patch.WienerSourceContract

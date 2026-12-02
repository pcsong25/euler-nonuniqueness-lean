import EulerLean.Patch.WienerInteriorSourceGraphC1
import EulerLean.Patch.WienerSourceContract

/-!
# Literal actual C0/C1 source-history inputs

Source PDF pp.26--27,86--88. This transparent input conjunction contains
ONLY original bounded transport, provisional support, actual spatial and
interior C1 exterior data, and the literal RAW interior norm budget.
It supplies no graph, path, ODE, mean law, force/energy estimate,
continuation or comparison certificate. Closed spatial Jacobian C0 is
required on the ENTIRE closed moving tube; the actual time-C1 tube and
material budget are required ONLY in the interior. All functions and
raw derivatives retain their original definitions. The existing
WienerSourceContract.Evolution is reused unchanged as a PROVED output;
no new output predicate or exact-main-theorem hypothesis is introduced.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerSourceContractC1
open Set MeasureTheory Euler
open scoped ENNReal Topology

def History {T η ε R M:ℝ} (u X Y:ℝ→Plane→Plane) (μ:ℝ→Plane→ℝ) (μ₀:Plane→ℝ)
    (V:ℝ→Plane→Plane) (U:Set (ℝ×Plane)) (b₀:Plane):Prop:=
  Flow.IsInvertibleRegularLagrangianFlowOn T u X Y ∧ Flow.ExactTransportOn T μ μ₀ X ∧
    AEMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)) ∧
    (∀t∈Icc (0:ℝ) T,SourceEssentialSupport.essentialSupport (μ t)⊆
      Metric.ball (MaterialDiskForcingTime.firstMoment μ t) (R/4)) ∧
    IsOpen U ∧
    ContinuousOn (Function.uncurry V) (Icc (0:ℝ) T ×ˢ univ) ∧
    ContDiffOn ℝ 1 (Function.uncurry V) U ∧
    ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian (Function.uncurry V)) U ∧
    (∀t∈Icc (0:ℝ) T,ContDiffOn ℝ (⊤:ℕ∞) (V t)
      (Metric.ball (MaterialDiskForcingTime.firstMoment μ t) R)) ∧
    ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (V p.1) p.2)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) T ∧ p.2∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ p.1) R} ∧
    (∀t∈Icc (0:ℝ) T,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment μ t) R,
      LinearMap.trace ℝ Plane (fderiv ℝ (V t) x).toLinearMap=0) ∧
    (∀t∈Icc (0:ℝ) T,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment μ t) R,
      PlanarConvection.curlMap (fderiv ℝ (V t) x)=0) ∧
    (∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0) ∧
    (∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0) ∧
    (∀t∈Ioo (0:ℝ) T,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) R,(t,x)∈U) ∧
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

end EulerLean.Patch.WienerSourceContractC1

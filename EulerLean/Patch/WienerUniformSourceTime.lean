import EulerLean.Patch.WienerUniformAdmissibility
import EulerLean.Euler.IntervalFlowRestriction

/-!
# The original source clock, restricted to its exact interaction time

Source PDF26--27/86--87. The SAME numerical choice is made before every
scale, sign, original lifetime and exterior history. For each original
T0>0, the actual target is H=min(T0,tau). Original maps, density, fields,
raw first moment, its derivative and the joint material Jacobian are
literally retained. Actual RLF, exact transport and product AE
measurability restrict before the uniform admissibility theorem applies.
All source tube, derivative, provisional-carrier and field assumptions
are restricted by genuine interval inclusion, including the open-time
material bound. No path, equation, completed admissibility or local
existence certificate is assumed. No positive original time is discarded.
-/

noncomputable section
namespace EulerLean.Patch.WienerUniformSourceTime
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerAdmissiblePrefix
open scoped Topology

/-- The literal original histories restrict without a clock change or
reselection. The interval inclusions also restrict every source pointwise
assumption, while raw derivatives keep their original global definition. -/
theorem restricted_transport {T₀ τ:ℝ} (hT₀:0<T₀) (hτ:0<τ)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T₀ u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn T₀ μ μ₀ X)
    (hμ:AEMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 T₀)).prod (volume:Measure Plane))):
    let H:=min T₀ τ
    0<H ∧ H≤T₀ ∧ H≤τ ∧ Flow.IsInvertibleRegularLagrangianFlowOn H u X Y ∧
      Flow.ExactTransportOn H μ μ₀ X ∧
      AEMeasurable (Function.uncurry μ)
        (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)):=by
  have hH:0<min T₀ τ:=lt_min hT₀ hτ
  have hHT:min T₀ τ≤T₀:=min_le_left _ _
  exact ⟨hH,hHT,min_le_right _ _,hflow.restrict hH.le hHT,htransport.restrict hHT,
    hμ.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Icc_subset_Icc le_rfl hHT) le_rfl) le_rfl)⟩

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
      ∀{η T₀ ε:ℝ},η∈Ioc (0:ℝ) η₀→0<T₀→ε^2=1→
    ∀{u X Y:ℝ→Plane→Plane} (_hflow:Flow.IsInvertibleRegularLagrangianFlowOn T₀ u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (_htransport:Flow.ExactTransportOn T₀ μ μ₀ X)
    (_h1:MemLp μ₀ 1 volume) (_hTop:MemLp μ₀ ⊤ volume) (_hmass:(∫x:Plane,μ₀ x)=1)
    (_hμ:AEMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 T₀)).prod (volume:Measure Plane)))
    (_hCarrier:∀t∈Icc (0:ℝ) T₀,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) (Rext/4)→μ t x=0)
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (_hU:IsOpen U)
    (_hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (_hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    (_hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    (_hTube:∀t∈Icc (0:ℝ) T₀,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,(t,x)∈U)
    (_hBound:∀t∈Icc (0:ℝ) T₀,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,
      ‖fderiv ℝ (V t) x‖≤A)
    (_hMat:∀t∈Ioo (0:ℝ) T₀,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (deriv (MaterialDiskForcingTime.firstMoment μ) t) (t,x)‖≤M)
    (_hfield:∀t∈Icc (0:ℝ) T₀,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,
      u t x=canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+V t x)
    {b₀:Plane} (_hInitial:μ 0=ᵐ[volume] fun x=>DiskDensity.density η (x-b₀)),
    let H:=min T₀ τ
    0<H ∧ Flow.IsInvertibleRegularLagrangianFlowOn H u X Y ∧
      Flow.ExactTransportOn H μ μ₀ X ∧
      AEMeasurable (Function.uncurry μ)
        (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)) ∧
      ∀t∈Icc (0:ℝ) H,AdmissibleAt η ε κstar Λ
        ((K+16*DiskForcingCoefficients.boundConstant*A)*η^2)
        (16*DiskForcingCoefficients.boundConstant*A*η^2)
        (WienerMaterialResidualTame.boundConstant A M*(K+1)*η^2) V μ t:=by
  obtain ⟨K,hK,Kloc,hKloc,Λ,hΛ,τ,hτ,η₀,hη₀,hLevel,hηR,hTime,hAbs,hDiff,hSlope,hSmall,hAll⟩:=
    WienerUniformAdmissibility.exists_parameters hRext hκpos hκmax hA hM
  refine ⟨K,hK,Kloc,hKloc,Λ,hΛ,τ,hτ,η₀,hη₀,hLevel,hηR,hTime,hAbs,hDiff,hSlope,hSmall,?_⟩
  intro η T₀ ε hη hT₀ hε u X Y hflow μ μ₀ htransport h1 hTop hmass hμ hCarrier V U hU hV hDiv hCurl
    hTube hBound hMat hfield b₀ hInitial
  let H:=min T₀ τ
  obtain ⟨hH,hHT,hHτ,hFlowH,hTransportH,hμH⟩:=
    restricted_transport hT₀ hτ hflow htransport hμ
  have htClosed (t:ℝ) (ht:t∈Icc (0:ℝ) H):t∈Icc (0:ℝ) T₀:=⟨ht.1,ht.2.trans hHT⟩
  have htOpen (t:ℝ) (ht:t∈Ioo (0:ℝ) H):t∈Ioo (0:ℝ) T₀:=⟨ht.1,ht.2.trans_le hHT⟩
  refine ⟨hH,hFlowH,hTransportH,hμH,?_⟩
  exact hAll hη ⟨hH,hHτ⟩ hε hFlowH hTransportH h1 hTop hmass hμH
    (fun t ht=>hCarrier t (htClosed t ht)) hU hV hDiv hCurl
    (fun t ht=>hTube t (htClosed t ht))
    (fun t ht=>hBound t (htClosed t ht))
    (fun t ht=>hMat t (htOpen t ht))
    (fun t ht=>hfield t (htClosed t ht)) hInitial

end EulerLean.Patch.WienerUniformSourceTime

import EulerLean.Patch.HierarchyQuietSelectedLowerGraphSlopeC1
import EulerLean.Patch.HierarchySourceShapeDifferenceC1

/-! Actual SAME-selected current patch errors. Full closed raw budgets precede
all projections. Angular errors keep the full original native age; new shape
jets and bounds are queried only at positive event times. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedCurrentPatchC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedNeutralUpperC1
open HierarchyQuietSelectedAngularPatchC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology


open WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedCoefficientPathsC1
open HierarchyQuietSelectedCurrentConcentrationC1

open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open HierarchyMatchedLowerMeanPointRemainderC1 HierarchyMatchedLowerReducedMeanDifferenceC1
open HierarchyMatchedLowerMeanPointGroupC1 HierarchyMatchedLowerMeanRemainderWeightsC1
open HierarchyMatchedLowerFullGradientCouplingC1 HierarchyMatchedLowerNeutralTailCouplingC1
open HierarchyMatchedLowerCenteredFieldC1 HierarchyMatchedLowerGraphCouplingC1 Vortex
open scoped ENNReal Topology

open HierarchyMatchedLowerCenteredPositionC1
open HierarchyMatchedLowerAlignedCenterC1

open HierarchyMatchedLowerPhaseProjectionC1 ConfigurationField

open HierarchyMatchedLowerPhaseProjectionC1 HierarchyMatchedLowerPhasePatchC1

open HierarchyMatchedLowerCoordinateComparisonC1 HierarchyMatchedLowerCoordinatePhaseC1


open HierarchyQuietSelectedLowerCoordinateC1

open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchySourceCurrentWeightedDefectC1
open MaterialStreamHessian FullChartSmooth HierarchyNormalizedRemoteSplit SourceQuadraticShapeDifference

private def ShapeCapability (CshapePatch CshapeQuad:ℝ):Prop:=
    ∀ {T q L δ S : ℝ} (_hT:0<T) (_hq:3≤q) (_hL:Real.log 8≤L)
    (_hScale:Real.log 2≤3*Scales.alpha q*L) (_hδ:0<δ) (_hδmax:δ≤1/64)
    {n N:ℕ} (_hnN:n≤N) (_hS:0≤S) {tin:ℝ} (_htin:0≤tin)
    (_hEnd:tin+Scales.tau q L n*S≤T)
    (Ω:Fin 2 → ℝ → Plane → ℝ) (Ω₀:Fin 2 → Plane → ℝ) (X Y:Fin 2 → ℝ → Plane → Plane)
    (_hflow:∀κ,Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω κ t)) (X κ) (Y κ))
    (_hΩtr:∀κ,Flow.ExactTransportOn T (Ω κ) (Ω₀ κ) (X κ))
    (_hΩ1:∀κ,MemLp (Ω₀ κ) 1 volume) (_hΩTop:∀κ,MemLp (Ω₀ κ) ⊤ volume)
    (μ:Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀:Fin 2 → ℕ → Fin 4 → Plane → ℝ)
    (_htr:∀κ,∀k≤N,∀j,Flow.ExactTransportOn T (μ κ k j) (μ₀ κ k j) (X κ))
    (_hInit:∀κ,Ω₀ κ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength (μ₀ κ))
    (_h1:∀κ,∀k≤N,∀j,MemLp (μ₀ κ k j) 1 volume)
    (_hTop:∀κ,∀k≤N,∀j,MemLp (μ₀ κ k j) ⊤ volume)
    (_hpos:∀κ,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),0≤μ₀ κ k j x)
    (_hmass:∀κ,∀k≤N,∀j,(∫x:Plane,μ₀ κ k j x)=1)
    (_hCS:∀κ,∀k≤N,∀j,HasCompactSupport (μ₀ κ k j))
    (_hμ:∀κ,∀k≤N,∀j,AEStronglyMeasurable (Function.uncurry (μ κ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))),
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let ν:=fun h=>SourceNormalizationExteriorC1.components tin τ d (μ h n)
    let un:=fun h=>velocity tin τ d (fun t=>canonicalVelocity (Ω h t))
    let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
    let y:=fun h z j=>centers (ν h) j z
    ∀s∈Ioo (0:ℝ) S,∀Z:Fin 2 → Plane,
    (∀h,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z h+(Scales.R L k:Plane)) (δ*Scales.R L k) → μ h k j (time tin τ s) x=0) →
    (∀h j,centers (μ h n) j (time tin τ s)∈
      Metric.closedBall (Z h+(Scales.R L n:Plane)) (δ*Scales.R L n)) →
    ∀r ell:ℝ,0<r → 0<ell → r≤ell/8 → 4*(d*r)<δ*Scales.R L n →
    (∀h j,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers (ν h) j s) r → ν h j s x=0) →
    (∀h i j,j≠i → ell≤‖centers (ν h) i s-centers (ν h) j s‖) →
    ∀p:Fin 2 → FullChartSmooth.Parameters,
    (∀h,(p h).1∈smallSaddleBox) → (∀h,‖(p h).2.2‖≤1/16) →
    (∀h,CenteredChart.axesCLM (y h s)=inverseTuple (p h)) →
    let m:=fun h=>Vortex.centroid (y h s 0) (y h s 1) (y h s 2) (y h s 3)
    let Hlower:=fun h=>centered tin τ d (lower q L n strength (μ h)) s (m h)
    let Hupper:=fun h=>centered tin τ d (upper q L N n strength (μ h)) s (m h)
    let Plower:=fun h=>SourceShapeProjection.projected (p h) (Hlower h)
    let Pupper:=fun h=>SourceShapeProjection.projected (p h) (Hupper h)
    let e:=fun h j=>deriv (centroid (ν h j)) s-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) s j
    let E:=fun h=>(1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r)
      (centers (ν h)) (Vn h) s)*(∑j,CorrectedEnergyStatic.variance (ν h j s))
    let Q:=fun h z=>SourceShapeProjection.shapeMap (CenteredChart.axesCLM (y h z))
    let central:=fun h:Fin 2=>
      ((0,coordinateRate (p h).1*(p h).1.2.1,-coordinateRate (p h).1*(p h).1.2.2):SourceShapeProjection.Shape)
    let patch:=fun h=>HierarchySourceShapeResidualC1.patch (p h) (e h)
    let R:=coordinateError (p 1)-coordinateError (p 0)+
      (Plower 1-Plower 0)+(Pupper 1-Pupper 0)+(patch 1-patch 0)
    (∀h,(∀j,Integrable (fun x:Plane=>ν h j s x*‖x-centers (ν h) j s‖^2) volume) ∧
      (∀j,Integrable (fun x:Plane=>ν h j s x • un h s x) volume) ∧
      HasDerivAt (y h) (fun j=>centroidRate (ν h j) (un h) s) s) ∧
    HasDerivAt (fun z=>Q 1 z-Q 0 z) (central 1-central 0+R) s ∧
    deriv (fun z=>Q 1 z-Q 0 z) s=central 1-central 0+R ∧
    ‖coordinateError (p 1)-coordinateError (p 0)‖≤CshapeQuad*
      ((‖(p 1).2.2‖+‖(p 0).2.2‖)*‖(p 1).2.2-(p 0).2.2‖+
        ‖(p 0).2.2‖^2*‖SourceQuadraticOffsetDifference.shapeCoordinates (p 1)-
          SourceQuadraticOffsetDifference.shapeCoordinates (p 0)‖) ∧
    (∀h,‖patch h‖≤CshapePatch*E h) ∧ ‖patch 1-patch 0‖≤CshapePatch*(E 1+E 0)

/-- OUTPUT only: true moments and raw finite receiver-union Hessian at a query. -/
def PatchBudgetAt (q L δ r Cvar:ℝ) (n N:ℕ) (Ω:ℝ→Plane→ℝ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (tin s:ℝ):Prop:=
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let t:=time tin τ s
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let Z:=TransportedCanonicalReference.reference 1 Ω t
    let Hn:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s
    let E:=(1024/(1/2:ℝ)^3+Hn)*(∑i:Fin 4,variance (ν i s))
    (∀i,Integrable (fun x:Plane=>μ n i t x • x) volume ∧
      Integrable (fun x:Plane=>ν i s x • x) volume ∧
      center (ν i s)=d⁻¹ • center (μ n i t) ∧
      Integrable (fun x:Plane=>μ n i t x*‖x-center (μ n i t)‖^2) volume ∧
      Integrable (fun x:Plane=>ν i s x*‖x-center (ν i s)‖^2) volume ∧
      variance (ν i s)=(d⁻¹)^2*variance (μ n i t) ∧
      0≤variance (μ n i t) ∧ 0≤variance (ν i s)) ∧
    (∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k i t x=0) ∧
    (∀i,centers (μ n) i t∈Metric.closedBall (Z+(Scales.R L n:Plane)) (δ*Scales.R L n)) ∧
    (∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers ν i s) r→ν i s x=0) ∧
    (∀i j:Fin 4,j≠i→(1/2:ℝ)≤‖centers ν i s-centers ν j s‖) ∧
    eLpNorm (fun y=>spatialHessian (Function.uncurry Vn) (s,y)) ⊤
      ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) (centers ν) s))<⊤ ∧
    MemLp (fun y=>spatialHessian (Function.uncurry Vn) (s,y)) ⊤
      ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) (centers ν) s)) ∧
    0≤Hn ∧ Hn≤256*(Scales.h L)^3 ∧
    0≤∑i:Fin 4,variance (ν i s) ∧
    (∑i:Fin 4,variance (ν i s))≤4*Cvar*(Scales.eta q L n)^2 ∧
    E≤33792*Cvar*(Scales.eta q L n)^2


/-- Literal current averaging budget, with the original event normalization. -/
def errorBudget (q L r tin:ℝ) (n:ℕ) (Ω:ℝ→Plane→ℝ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (s:ℝ):ℝ:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  (8192+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
    (∑i:Fin 4,variance (ν i s))

/-- OUTPUT only: original event clock and BOTH literal current raw budgets. -/
def NativePatchBudgetData (q L δ r C tin S:ℝ) (n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  let τ:=Scales.tau q L n
  ∀s∈Icc (-(tin/τ)) S,
    time tin τ s∈Icc (0:ℝ) (tin+τ*S) ∧
    PatchBudgetAt q L δ r (2*C) n N (Ω 0) (μ 0) tin s ∧
    PatchBudgetAt q L δ r C n N (Ω 1) (μ 1) tin s ∧
    errorBudget q L r tin n (Ω 1) (μ 1) s+errorBudget q L r tin n (Ω 0) (μ 0) s≤
      101376*C*(Scales.eta q L n)^2

/-- Actual parameters use the SAME physical-zero lift, with no phase window. -/
def eventParameters (q L tin:ℝ) (n:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:ℝ→ℝ) (s:ℝ):FullChartSmooth.Parameters:=
  actualParameters q L μ n Φ (time tin (Scales.tau q L n) s)

/-- OUTPUT only: actual native angular and positive-event vector patch caps. -/
def PatchErrorData (q L tin S C CshapePatch Cres:ℝ) (n:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Fin 2→ℝ→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components tin τ d (μ h n)
  let un:=fun h=>velocity tin τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let p:=fun h s=>eventParameters q L tin n (μ h) (Φ h) s
  let e:=fun h s i=>deriv (centroid (ν h i)) s-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) s i
  (∀s∈Ioo (-(tin/τ)) S,
    |HierarchySourcePhaseResidualC1.patch (p 1 s) (e 1 s)|≤33792*C*Cres*(Scales.eta q L n)^2 ∧
    |HierarchySourcePhaseResidualC1.patch (p 0 s) (e 0 s)|≤67584*C*Cres*(Scales.eta q L n)^2 ∧
    |HierarchySourcePhaseResidualC1.patch (p 1 s) (e 1 s)-
      HierarchySourcePhaseResidualC1.patch (p 0 s) (e 0 s)|≤101376*C*Cres*(Scales.eta q L n)^2) ∧
  ∀s∈Ioo (0:ℝ) S,
    ‖HierarchySourceShapeResidualC1.patch (p 1 s) (e 1 s)‖≤33792*C*CshapePatch*(Scales.eta q L n)^2 ∧
    ‖HierarchySourceShapeResidualC1.patch (p 0 s) (e 0 s)‖≤67584*C*CshapePatch*(Scales.eta q L n)^2 ∧
    ‖HierarchySourceShapeResidualC1.patch (p 1 s) (e 1 s)-
      HierarchySourceShapeResidualC1.patch (p 0 s) (e 0 s)‖≤101376*C*CshapePatch*(Scales.eta q L n)^2

private theorem budget_at {q L δ r C tin s:ℝ} {n N:ℕ}
    (hq:3≤q) (hL:Real.log 8≤L) (hδ:0<δ) (hδmax:δ≤1/64) (hr:0<r)
    (hn:n≤N) (hMargin:4*(Scales.d q L n*r)<δ*Scales.R L n)
    {Ω:ℝ→Plane→ℝ} {Ω0:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn 1 Ω Ω0 X)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀i,Flow.ExactTransportOn 1 (μ k i) (μ0 k i) X)
    (hInit:Ω0=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ0)
    (h1:∀k≤N,∀i,MemLp (μ0 k i) 1 volume)
    (hTop0:∀k≤N,∀i,MemLp (μ0 k i) ⊤ volume)
    (hpos:∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ0 k i x)
    (hmass:∀k≤N,∀i,(∫x:Plane,μ0 k i x)=1)
    (ht:time tin (Scales.tau q L n) s∈Icc (0:ℝ) 1)
    (hMacro:∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (TransportedCanonicalReference.reference 1 Ω
        (time tin (Scales.tau q L n) s)+(Scales.R L k:Plane)) (δ*Scales.R L k)→
          μ k i (time tin (Scales.tau q L n) s) x=0)
    (hMom:let d:=Scales.d q L n
      let ν:=SourceNormalizationExteriorC1.components tin (Scales.tau q L n) d (μ n)
      let t:=time tin (Scales.tau q L n) s
      ∀i,Integrable (fun x:Plane=>μ n i t x • x) volume ∧
        Integrable (fun x:Plane=>ν i s x • x) volume ∧
        center (ν i s)=d⁻¹ • center (μ n i t) ∧
        Integrable (fun x:Plane=>μ n i t x*‖x-center (μ n i t)‖^2) volume ∧
        Integrable (fun x:Plane=>ν i s x*‖x-center (ν i s)‖^2) volume ∧
        variance (ν i s)=(d⁻¹)^2*variance (μ n i t) ∧
        0≤variance (μ n i t) ∧ 0≤variance (ν i s))
    (hBox:CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1
      (μ n i (time tin (Scales.tau q L n) s))))∈SourceQuietChartClosure.sourceBox)
    (hPhysicalCore:∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centers (μ n) i (time tin (Scales.tau q L n) s))
        (Scales.d q L n*(r/2))→μ n i (time tin (Scales.tau q L n) s) x=0)
    (hPhysical:(∑i:Fin 4,variance (μ n i (time tin (Scales.tau q L n) s)))≤4*C*(Scales.a q L n)^2):
    PatchBudgetAt q L δ r C n N Ω μ tin s:=by
  classical
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let t:=time tin τ s
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let Hn:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s
  let Z:=TransportedCanonicalReference.reference 1 Ω
  have hd:0<d:=Scales.d_pos q L n
  have hTop (i:Fin 4):MemLp (μ n i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hn i) (hTop0 n hn i) t ht).1
  have hp (i:Fin 4):=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
    (htr n hn i t ht) (memLp_one_iff_integrable.mp (h1 n hn i)) (hpos n hn i)
  have hCenters (i:Fin 4):centers (μ n) i t∈Metric.closedBall
      (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n):=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hn i) (h1 n hn i) t ht).1
      (hTop i) (hp i).2.1 ((hp i).2.2.trans (hmass n hn i))
      (mul_nonneg hδ.le (Scales.R_pos L n).le) (hMacro n hn i)).2.2
  have hCore (i:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers ν i s) r→ν i s x=0:=by
    have hh:=((SourceCenteredCarrierScalingC1.properties (r:=r/2) hd (hTop i) (hMacro n hn i)).2.2.2).mp (hPhysicalCore i)
    filter_upwards [hh] with x hx hout
    exact hx (fun hin=>hout (Metric.closedBall_subset_ball (half_lt_self hr) hin))
  have hChart:∃p:FullChartSmooth.Parameters,p.1∈smallSaddleBox ∧ ‖p.2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (ν i s))=FullChartSmooth.inverseTuple p:=by
    have hb:CenteredChart.axesCLM (fun i=>center (ν i s))∈SourceQuietChartClosure.sourceBox:=
      hBox
    exact hb
  obtain ⟨p,hBox,hξ,hActual⟩:=hChart
  have hA:|p.1.1-1|≤1/16:=abs_le.mpr ⟨by linarith only [hBox.1.1],by linarith only [hBox.1.2]⟩
  have hU:|p.1.2.1|≤1/16:=abs_le.mpr ⟨by linarith only [hBox.2.1.1],hBox.2.1.2⟩
  have hV:|p.1.2.2|≤1/16:=abs_le.mpr ⟨by linarith only [hBox.2.2.1],hBox.2.2.2⟩
  have hRec:=OffsetErrors.configuration_reconstruction (fun i=>center (ν i s))
  rw [hActual] at hRec
  have hGap (i j:Fin 4) (hij:j≠i):(1/2:ℝ)≤‖centers ν i s-centers ν j s‖:=by
    have hi:=congrFun hRec i
    have hj:=congrFun hRec j
    change Vortex.centroid (center (ν 0 s)) (center (ν 1 s)) (center (ν 2 s)) (center (ν 3 s))+
      FullChartSmooth.inverseConfiguration p i=center (ν i s) at hi
    change Vortex.centroid (center (ν 0 s)) (center (ν 1 s)) (center (ν 2 s)) (center (ν 3 s))+
      FullChartSmooth.inverseConfiguration p j=center (ν j s) at hj
    have he:centers ν i s-centers ν j s=FullChartSmooth.inverseConfiguration p i-
        FullChartSmooth.inverseConfiguration p j:=by
      change center (ν i s)-center (ν j s)=_
      rw [←hi,←hj]
      exact add_sub_add_left_eq_sub _ _ _
    rw [he]
    exact (CenteredGeometry.source_box_geometry p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 hA hU hV hξ).2.2 i j hij.symm
  have hH:=HierarchyNormalizedSourceHessianAt.bound_at hq hL hδ hδmax hr hn
    hMargin strength (by intro i;fin_cases i <;> norm_num [strength])
    hflow hΩtr μ μ0 htr hInit
    h1 hTop0
    hpos hmass
    tin s ht (Z t) hMacro hCenters
  have hVar0:0≤∑i:Fin 4,variance (ν i s):=Finset.sum_nonneg fun i _=>(hMom i).2.2.2.2.2.2.2
  have hVar:(∑i:Fin 4,variance (ν i s))≤4*C*(Scales.eta q L n)^2:=by
    have he:(∑i:Fin 4,variance (ν i s))=(d⁻¹)^2*(∑i:Fin 4,variance (μ n i t)):=by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _=>(hMom i).2.2.2.2.2.1
    rw [he]
    calc
      _≤(d⁻¹)^2*(4*C*(Scales.a q L n)^2):=mul_le_mul_of_nonneg_left hPhysical (sq_nonneg _)
      _=_:=by dsimp only [Scales.a,d];field_simp [Scales.d_pos q L n |>.ne']
  have hh1:Scales.h L≤1:=by
    rw [Scales.h,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Scales.L_pos_of_log_eight_le hL).le
  have hCap:Hn≤256:=hH.2.2.2.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (Scales.h_pos L).le hh1 (n:=3)) (by norm_num:(0:ℝ)≤256))
  have hE:(1024/(1/2:ℝ)^3+Hn)*(∑i:Fin 4,variance (ν i s))≤33792*C*(Scales.eta q L n)^2:=by
    norm_num only [show (1024:ℝ)/(1/2)^3=8192 by norm_num]
    calc
      _≤(8192+256)*(∑i:Fin 4,variance (ν i s)):=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl hCap) hVar0
      _≤(8192+256)*(4*C*(Scales.eta q L n)^2):=mul_le_mul_of_nonneg_left hVar (by norm_num)
      _=_:=by ring
  exact ⟨hMom,hMacro,hCenters,hCore,hGap,hH.1,hH.2.1,hH.2.2.1,hH.2.2.2,hVar0,hVar,hE⟩


/-- OUTPUT only: the full current result and ONE strengthened retained phase packet. -/
def CurrentPatchData (q L δ rn c C Cfr hStar sEnt tin S CshapePatch
    Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ) (n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  CurrentConcentrationData q L δ rn c C Cfr hStar sEnt tin S n Ω μ ∧
  (0<tin+Scales.tau q L n*S→∃Φ:Fin 2→ℝ→ℝ,
    GivenCoefficientPairData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ n N Ω μ Φ ∧
    NativePatchBudgetData q L δ rn C tin S n N Ω μ ∧
    PatchErrorData q L tin S C CshapePatch Cres n Ω μ Φ)

/-- Honest current stops retain their original full-age and weighted guards. -/
def SelectedCurrentPatchCapability (q L B δ rn c C Cfr hStar sEnt CshapePatch Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ) (N:ℕ)
    (p:Parameters q L B N) (u:ℝ→VortexState) {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀tin S:ℝ,0≤tin→0≤S→
    tin+Scales.tau q L n*S≤1→tin/Scales.tau q L n≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    let T:=tin+Scales.tau q L n*S
    let A:=fun h s=>action q L n (μ h) (time tin (Scales.tau q L n) s)
    let U:=fun h s=>unstable q L n (μ h) (time tin (Scales.tau q L n) s)
    let V:=fun h s=>stable q L n (μ h) (time tin (Scales.tau q L n) s)
    let Δ:=fun s=>U 1 s-U 0 s
    let a:=fun s=>SourceSaddleRateDifference.effectiveRate (A 1 s,U 1 s,V 1 s) (A 0 s,U 0 s,V 0 s)
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,axes q L n (μ 1) t∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,core n t≤Scales.d q L n*(rn/2))→
    (∀t∈Icc (0:ℝ) T,(∑i:Fin 4,variance (μ 1 n i t))≤8*C*(Scales.a q L n)^2)→
    (∀t∈Ioo (0:ℝ) T,∀k∈(Finset.range (N+1)).erase (n:ℕ),∀i j:Fin 4,j≠i→
      c*Scales.d q L k+2*core k t≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀s∈Icc (0:ℝ) S,s≤sEnt→|Δ s|≤2*hStar)→
    (∀s∈Icc sEnt S,(cw/2)*Scales.epsilon q L n≤CurrentWeightedDifferenceIntegral.weight a s*Δ s ∧
      CurrentWeightedDifferenceIntegral.weight a s*Δ s≤2*CW*Scales.epsilon q L n)→
    (sEnt≤S→Δ S≤hStar)→
    CurrentPatchData q L δ rn c C Cfr hStar sEnt tin S CshapePatch Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ n N Ω μ

private theorem parameters_at {q L δ tin S Cphase Cres:ℝ} {n N:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ} {Φ:ℝ→ℝ}
    (hΦ:PhaseWitnessData q L δ tin S Cphase Cres n N Ω μ Φ)
    (hBox:∀t∈Icc (0:ℝ) (tin+Scales.tau q L n*S),CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L n) 1 (μ n i t)))∈SourceQuietChartClosure.sourceBox)
    (s:ℝ) (hs:s∈Icc (-(tin/Scales.tau q L n)) S)
    (ht:time tin (Scales.tau q L n) s∈Icc (0:ℝ) (tin+Scales.tau q L n*S)):
    (eventParameters q L tin n μ Φ s).1∈smallSaddleBox ∧
    ‖(eventParameters q L tin n μ Φ s).2.2‖≤1/16 ∧
    CenteredChart.axesCLM (fun i=>center (SourceNormalizationExteriorC1.components tin
      (Scales.tau q L n) (Scales.d q L n) (μ n) i s))=inverseTuple (eventParameters q L tin n μ Φ s):=by
  have hc:=SourceQuietChartPaths.coordinates (hBox _ ht)
  have hU:=hc.1
  have hV:=hc.2.1
  have hA:=hc.2.2.1
  have hUbound:=hc.2.2.2.1
  have hVbound:=hc.2.2.2.2.1
  have hξ:=hc.2.2.2.2.2.1
  have hInv:=hΦ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs
  refine ⟨?_,hξ,?_⟩
  · change ((Intrinsic.A _ _,ActualSaddle.U _ _,ActualSaddle.V _ _)∈smallSaddleBox)
    rw [←hU,←hV]
    simp only [smallSaddleBox,mem_prod,mem_Icc]
    exact ⟨⟨by linarith only [(abs_le.mp hA).1],by linarith only [(abs_le.mp hA).2]⟩,
      ⟨by simpa only [neg_div] using (abs_le.mp hUbound).1,(abs_le.mp hUbound).2⟩,
      ⟨by simpa only [neg_div] using (abs_le.mp hVbound).1,(abs_le.mp hVbound).2⟩⟩
  · exact hInv


private theorem selected_bound {q L B δ rn c C Cfr hStar sEnt CshapePatch CshapeQuad
    Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ ε η:ℝ} {N:ℕ} {hq₁:1<q}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrn16:rn≤1/16)
    (hCshape:0<CshapePatch) (hCres:0<Cres)
    (hShape:ShapeCapability CshapePatch CshapeQuad)
    (degrees:Finset ℕ) (hNumeric:QuietNumericalData q L B ε δ rn η (2*C) degrees)
    {p:Parameters q L B N} {u:ℝ→VortexState}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hQuiet:QuietData q L B δ rn C N eQ p)
    (hTagT:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hBudget:QuietPatchBudgetData q L δ rn (2*C) N (eQ p).vorticity (QuietHierarchyInitialCarrier.tag eQ p))
    (hPaths:SelectedCoefficientPathsCapability q L B δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N p u eQ eT)
    (hCurrent:SelectedCurrentConcentrationCapability q L B δ rn c C Cfr hStar sEnt N p u eQ eT):
    SelectedCurrentPatchCapability q L B δ rn c C Cfr hStar sEnt CshapePatch Cphase Cres Cquad Clinear
      Cscaled Cevt CpatchQ N p u eQ eT:=by
  classical
  dsimp only [SelectedCurrentPatchCapability]
  intro ψ n hn tin S htin hS hEnd hPre
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let Ω0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyEulerParameterFamily.initial q L B p
    else TriggeredHierarchyInitialData.initial q L B p (u 0) ψ
  let X:=fun (h:Fin 2)=>if h=0 then (eQ p).flow else (eT ψ).flow
  let Y:=fun (h:Fin 2)=>if h=0 then (eQ p).inverseFlow else (eT ψ).inverseFlow
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let T:=tin+Scales.tau q L n*S
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let Z:=fun h=>TransportedCanonicalReference.reference 1 (Ω h)
  have hQP:=QuietHierarchyFiniteTagDataC1.properties hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 p
  have hTP:=TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTagT ψ
  have hAll (h:Fin 2):
      Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h) ∧
      Flow.ExactTransportOn 1 (Ω h) (Ω0 h) (X h) ∧ MemLp (Ω0 h) 1 volume ∧ MemLp (Ω0 h) ⊤ volume ∧
      Ω0 h=HierarchyVelocitySplitting.density q L N strength (μ0 h) ∧
      (∀k:ℕ,∀i:Fin 4,Flow.ExactTransportOn 1 (μ h k i) (μ0 h k i) (X h)) ∧
      (∀k≤N,∀i:Fin 4,MemLp (μ0 h k i) 1 volume ∧ MemLp (μ0 h k i) ⊤ volume ∧
        (∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x) ∧ (∫x:Plane,μ0 h k i x)=1 ∧
        HasCompactSupport (μ0 h k i) ∧ AEStronglyMeasurable (Function.uncurry (μ h k i))
          (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane))) ∧
      ∀k:ℕ,N<k→∀i:Fin 4,μ0 h k i=0 ∧ μ h k i=0:=by
    fin_cases h
    · exact hQP
    · exact hTP
  have hReg (h:Fin 2) (k:Fin (N+1)):=CanonicalQuietStopMonitorsC1.properties zero_lt_one
    (Scales.d_pos q L k) (hAll h).1 (hAll h).2.1 (hAll h).2.2.1 (hAll h).2.2.2.1
    (μ h k) (μ0 h k) ((hAll h).2.2.2.2.2.1 k)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.2) (Scales.R L k:Plane)
  have hQData:=hQuiet.2.2.2.2.2.2.2.2.2.2
  intro hMacroStop hBoxStop hCoreStop hVarStop hGapStop hEarly hLate hTerminal
  have hτ:0<τ:=Scales.tau_pos q L n
  have hd:0<d:=Scales.d_pos q L n
  have hT0:0≤T:=add_nonneg htin (mul_nonneg hτ.le hS)
  have hTime (t:ℝ) (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hEnd⟩
  have hMacro (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z h t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ h k i t x=0:=by
    let j:Fin (N+1):=⟨k,Nat.lt_succ_of_le hk⟩
    apply (((hReg h j).2.2.2.2.2.1 t (hTime t ht) _
      (mul_nonneg hδ.le (Scales.R_pos L k).le)).mp ?_) i
    fin_cases h
    · exact (hQData t (hTime t ht) j).2.2.1.le
    · exact hMacroStop t ht k hk
  have hBox (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T):axes q L n (μ h) t∈SourceQuietChartClosure.sourceBox:=by
    fin_cases h
    · exact interior_subset (hQData t (hTime t ht) n).1
    · exact hBoxStop t ht
  have hCur:=hCurrent ψ n hn tin S htin hS hEnd hPre hMacroStop hBoxStop hCoreStop
    hVarStop hGapStop hEarly hLate hTerminal
  refine ⟨hCur,?_⟩
  intro hPos
  have hImp:HierarchySourceCurrentWeightedOtherStopsC1.ImprovementData q L rn C T n (μ 1):=
    (hCur.2.2.2.2 hPos).2.1
  have hPacket:=hPaths ψ n hn tin S htin hS hPos hEnd hBoxStop
  change ∃Φ:Fin 2→ℝ→ℝ,GivenCoefficientPairData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ n N Ω μ Φ at hPacket
  obtain ⟨Φ,hGiven⟩:=hPacket
  have hWitness:=hGiven.1
  have hRaw:NativePatchBudgetData q L δ rn C tin S n N Ω μ:=by
    intro s hs
    have ht:time tin τ s∈Icc (0:ℝ) T:=by
      constructor
      · have hh:=mul_le_mul_of_nonneg_left hs.1 hτ.le
        rw [mul_neg,mul_div_cancel₀ _ hτ.ne'] at hh
        dsimp only [time]
        linarith only [hh]
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)
    have ht1:=hTime _ ht
    have hQ:=hBudget n tin s ht1
    change PatchBudgetAt q L δ rn (2*C) n N (Ω 0) (μ 0) tin s at hQ
    have hI:=hImp.2.2.2.2 _ ht
    have hNew:PatchBudgetAt q L δ rn C n N (Ω 1) (μ 1) tin s:=
      budget_at hq hNumeric.1 hδ hδmax hrn hn.le (hNumeric.2.2.2.2.1 n)
        (hAll 1).1 (hAll 1).2.1 (μ 1) (μ0 1)
        (fun k _ i=>(hAll 1).2.2.2.2.2.1 k i)
        (Eventually.of_forall fun x=>congrFun (hAll 1).2.2.2.2.1 x)
        (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).1)
        (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.1)
        (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.1)
        (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.2.1)
        ht1 (hMacro 1 _ ht) (hCur.1 1 _ ht) (hBox 1 _ ht) (fun i=>(hI.2 i).2) hI.1
    refine ⟨ht,hQ,hNew,?_⟩
    have hE1:errorBudget q L rn tin n (Ω 1) (μ 1) s≤33792*C*(Scales.eta q L n)^2:=by
      simpa only [errorBudget,show (1024:ℝ)/(1/2)^3=8192 by norm_num] using hNew.2.2.2.2.2.2.2.2.2.2.2
    have hE0:errorBudget q L rn tin n (Ω 0) (μ 0) s≤33792*(2*C)*(Scales.eta q L n)^2:=by
      simpa only [errorBudget,show (1024:ℝ)/(1/2)^3=8192 by norm_num] using hQ.2.2.2.2.2.2.2.2.2.2.2
    exact (add_le_add hE1 hE0).trans_eq (by ring)
  refine ⟨Φ,hGiven,hRaw,?_⟩
  have hParam (h:Fin 2) (s:ℝ) (hs:s∈Icc (-(tin/τ)) S):=
    parameters_at (hWitness h) (hBox h) s hs (hRaw s hs).1

  let ν:=fun h=>SourceNormalizationExteriorC1.components tin τ d (μ h n)
  let un:=fun h=>velocity tin τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let pE:=fun h s=>eventParameters q L tin n (μ h) (Φ h) s
  let e:=fun h s i=>deriv (centroid (ν h i)) s-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) s i
  have hBranch (s:ℝ) (hs:s∈Icc (-(tin/τ)) S) (h:Fin 2):
      PatchBudgetAt q L δ rn (if h=0 then 2*C else C) n N (Ω h) (μ h) tin s:=by
    fin_cases h
    · exact (hRaw s hs).2.1
    · exact (hRaw s hs).2.2.1
  have hCap (s:ℝ) (hs:s∈Icc (-(tin/τ)) S) (h:Fin 2):
      errorBudget q L rn tin n (Ω h) (μ h) s≤33792*(if h=0 then 2*C else C)*(Scales.eta q L n)^2:=by
    simpa only [errorBudget,show (1024:ℝ)/(1/2)^3=8192 by norm_num]
      using (hBranch s hs h).2.2.2.2.2.2.2.2.2.2.2
  change (∀s∈Ioo (-(tin/τ)) S,
      |HierarchySourcePhaseResidualC1.patch (pE 1 s) (e 1 s)|≤33792*C*Cres*(Scales.eta q L n)^2 ∧
      |HierarchySourcePhaseResidualC1.patch (pE 0 s) (e 0 s)|≤67584*C*Cres*(Scales.eta q L n)^2 ∧
      |HierarchySourcePhaseResidualC1.patch (pE 1 s) (e 1 s)-
        HierarchySourcePhaseResidualC1.patch (pE 0 s) (e 0 s)|≤101376*C*Cres*(Scales.eta q L n)^2) ∧
    ∀s∈Ioo (0:ℝ) S,
      ‖HierarchySourceShapeResidualC1.patch (pE 1 s) (e 1 s)‖≤33792*C*CshapePatch*(Scales.eta q L n)^2 ∧
      ‖HierarchySourceShapeResidualC1.patch (pE 0 s) (e 0 s)‖≤67584*C*CshapePatch*(Scales.eta q L n)^2 ∧
      ‖HierarchySourceShapeResidualC1.patch (pE 1 s) (e 1 s)-
        HierarchySourceShapeResidualC1.patch (pE 0 s) (e 0 s)‖≤101376*C*CshapePatch*(Scales.eta q L n)^2
  constructor
  · intro s hs
    have hsC:=Ioo_subset_Icc_self hs
    have hAngular (h:Fin 2):|HierarchySourcePhaseResidualC1.patch (pE h s) (e h s)|≤
        Cres*(33792*(if h=0 then 2*C else C)*(Scales.eta q L n)^2):=by
      have hQ:=hBranch s hsC h
      have hResidual:=(hWitness h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hh:=hResidual s hs (Z h (time tin τ s)) hQ.2.1 hQ.2.2.1 rn (1/2)
        hrn (by norm_num) (by norm_num at hrn16 ⊢;exact hrn16) (hNumeric.2.2.2.2.1 n) hQ.2.2.2.1 hQ.2.2.2.2.1
      have hp:|HierarchySourcePhaseResidualC1.patch (pE h s) (e h s)|≤
          Cres*errorBudget q L rn tin n (Ω h) (μ h) s:=by
        simpa only [pE,e,ν,un,Vn,d,τ,eventParameters,actualParameters,SourceNormalizationExteriorC1.components,
          ClusterCorrectedTransport.centers,TransportMoment.centroid,CorrectedEnergyStatic.center,errorBudget,show (1024:ℝ)/(1/2)^3=8192 by norm_num] using hh.2.2.2.2.2.2.2
      exact hp.trans (mul_le_mul_of_nonneg_left (hCap s hsC h) hCres.le)
    have h1:|HierarchySourcePhaseResidualC1.patch (pE 1 s) (e 1 s)|≤33792*C*Cres*(Scales.eta q L n)^2:=
      by
        calc
          _≤Cres*(33792*(C)*(Scales.eta q L n)^2):=by
            simpa only [if_neg (by norm_num:(1:Fin 2)≠0)] using hAngular 1
          _=_:=by ring
    have h0:|HierarchySourcePhaseResidualC1.patch (pE 0 s) (e 0 s)|≤67584*C*Cres*(Scales.eta q L n)^2:=
      by
        calc
          _≤Cres*(33792*(2*C)*(Scales.eta q L n)^2):=by
            simpa only [ite_true] using hAngular 0
          _=_:=by ring
    exact ⟨h1,h0,((abs_sub _ _).trans (add_le_add h1 h0)).trans_eq (by ring)⟩
  · intro s hs
    have hsC:s∈Icc (-(tin/τ)) S:=
      ⟨(neg_nonpos.mpr (div_nonneg htin hτ.le)).trans hs.1.le,hs.2.le⟩
    have hP:=hParam
    have hData:=hShape zero_lt_one hq hNumeric.1 hNumeric.2.1 hδ hδmax hn.le hS htin hEnd
      Ω Ω0 X Y (fun h=>(hAll h).1) (fun h=>(hAll h).2.1)
      (fun h=>(hAll h).2.2.1) (fun h=>(hAll h).2.2.2.1) μ μ0
      (fun h k _ i=>(hAll h).2.2.2.2.2.1 k i)
      (fun h=>Eventually.of_forall fun x=>congrFun (hAll h).2.2.2.2.1 x)
      (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).1)
      (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.1)
      (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.1)
      (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.1)
      (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.2.1)
      (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.2.2)
      s hs (fun h=>Z h (time tin τ s))
      (fun h=>(hBranch s hsC h).2.1) (fun h=>(hBranch s hsC h).2.2.1)
      rn (1/2) hrn (by norm_num) (by norm_num at hrn16 ⊢;exact hrn16) (hNumeric.2.2.2.2.1 n)
      (fun h=>(hBranch s hsC h).2.2.2.1) (fun h=>(hBranch s hsC h).2.2.2.2.1)
      (fun h=>pE h s) (fun h=>(hP h s hsC).1) (fun h=>(hP h s hsC).2.1)
      (fun h=>(hP h s hsC).2.2)
    have hShapeBound (h:Fin 2):‖HierarchySourceShapeResidualC1.patch (pE h s) (e h s)‖≤
        CshapePatch*(33792*(if h=0 then 2*C else C)*(Scales.eta q L n)^2):=by
      have hh:‖HierarchySourceShapeResidualC1.patch (pE h s) (e h s)‖≤
          CshapePatch*errorBudget q L rn tin n (Ω h) (μ h) s:=by
        simpa only [errorBudget,show (1024:ℝ)/(1/2)^3=8192 by norm_num] using hData.2.2.2.2.1 h
      exact hh.trans (mul_le_mul_of_nonneg_left (hCap s hsC h) hCshape.le)
    have h1:‖HierarchySourceShapeResidualC1.patch (pE 1 s) (e 1 s)‖≤33792*C*CshapePatch*(Scales.eta q L n)^2:=
      by
        calc
          _≤CshapePatch*(33792*(C)*(Scales.eta q L n)^2):=by
            simpa only [if_neg (by norm_num:(1:Fin 2)≠0)] using hShapeBound 1
          _=_:=by ring
    have h0:‖HierarchySourceShapeResidualC1.patch (pE 0 s) (e 0 s)‖≤67584*C*CshapePatch*(Scales.eta q L n)^2:=
      by
        calc
          _≤CshapePatch*(33792*(2*C)*(Scales.eta q L n)^2):=by
            simpa only [ite_true] using hShapeBound 0
          _=_:=by ring
    exact ⟨h1,h0,((norm_sub_le _ _).trans (add_le_add h1 h0)).trans_eq (by ring)⟩

/-- One retained selected factory; every prior output remains at the SAME constants. -/
theorem exists_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃CshapePatch:ℝ,0<CshapePatch ∧
    ∃Cshape:ℝ,0<Cshape ∧
    ∃Cy:ℝ,1≤Cy ∧ ∃CphaseLower:ℝ,0<CphaseLower ∧
    let Ccompare:=comparisonConstant Cy CphaseLower
    0<Ccompare ∧ ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧ ∃Cpatch:ℝ,1≤Cpatch ∧
    let R:=(1/2)/4
    let Ctotal:=(512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2
    let Ban:=16/(ap/2)
    let _M:=7*Ctotal*Ban
    ∃ηGraph∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃Cgraph≥1,∃J≥0,
      Λ*τStar≤(1/4)/4 ∧
    ∃Cupper>0,∃Cupperproj>0,
    ∃Cscaled>0,∃Cquad>0,∃Clinear≥1,∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let CpatchQ:=patchConstant Cvar Cres
    0<CpatchQ ∧
    let Cevt:=eventConstant Cvar
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      AuxiliaryData q L sEnt u ∧
      (∀j:ℕ,Scales.eta q L j<ηGraph) ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      HierarchyQuietSelectedAdjacentLineC1.AdjacentLineCapability q L Bquiet δ c N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialAlignmentData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialComparisonData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPhaseCapability q L Bquiet δ Cphase N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedRelativePhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  ∧
      QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedScaledPhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      UpperData q L δ Cupper Cupperproj N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      QuietPatchBudgetData q L δ rn Cvar N (eQ pquiet).vorticity (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedQuietPatchCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoefficientPathsCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentConcentrationCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerCoordinateCapability q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerShapeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerGraphSlopeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentPatchCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt CshapePatch
        Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT :=by
  obtain ⟨CshapePatch,hCshapePatch,CshapeQuad,_hCshapeQuad,hActual⟩:=HierarchySourceShapeDifferenceC1.exists_bound
  refine ⟨CshapePatch,hCshapePatch,?_⟩
  obtain ⟨Cshape,hCshape,Cy,hCy,CphaseLower,hCphaseLower,hCompare,Cproj,hCproj,Cp,hCp,Cchart,hCchart,Cpatch,hCpatch,
    ηGraph,hηGraph,τStar,hτStar,Λ,hΛ,Cgraph,hCgraph,J,hJ,hTime,
    Cupper,hCupper,Cupperproj,hCupperproj,Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,
    Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,hPatchPos,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,hChooser⟩:=HierarchyQuietSelectedLowerGraphSlopeC1.exists_constants
      hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨Cshape,hCshape,Cy,hCy,CphaseLower,hCphaseLower,hCompare,Cproj,hCproj,Cp,hCp,Cchart,hCchart,Cpatch,hCpatch,
    ηGraph,hηGraph,τStar,hτStar,Λ,hΛ,Cgraph,hCgraph,J,hJ,hTime,
    Cupper,hCupper,Cupperproj,hCupperproj,Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,
    Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,hPatchPos,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lrequest
  obtain ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hη,hFamilies⟩:=hChooser Lrequest
  refine ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hη,?_⟩
  intro N
  obtain ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,hScaled,hNeutral,hUpper,hBudget,hPatch,hPaths,hCurrent,hCoordinate,hLowerShape,hGraphSlope⟩:=hFamilies N
  have hrn16:rn≤1/16:=hrnmax.trans
    ((div_le_div_of_nonneg_right hapmax (by norm_num:(0:ℝ)≤64)).trans (by norm_num))
  have hNew:=selected_bound hq hδ hδmax hrn hrn16 hCshapePatch hCres hActual
    degrees hNumeric hQuiet hTop.2.1 hBudget hPaths hCurrent
  exact ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,hScaled,hNeutral,hUpper,hBudget,hPatch,hPaths,hCurrent,hCoordinate,hLowerShape,hGraphSlope,hNew⟩


end EulerLean.Patch.HierarchyQuietSelectedCurrentPatchC1

import EulerLean.Patch.OriginalFamilyParameterCompatibility
import EulerLean.Patch.HierarchyQuietSelectedLowerShapeC1
import EulerLean.Scales.ConcentricMarginParameters

/-! PRIVATE SAME original-family source3.4 graph and lower-shape supplier.
The raw-family graph application and actual-coordinate/shape substitutions
follow the corresponding private source proofs in LowerCoordinateC1 and
LowerShapeC1. This module calls their PUBLIC generic graph producer, never
the old independently chosen selected factory or a compiled private helper.
Original stopped geometry is retained; no availability or Main is claimed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFamilyLowerGraphHelper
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


open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerShapeC1 OriginalFamilyParameterCompatibilityHelper
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCommonLowerJetsC1
private theorem coordinateMaximum_zero {q L κ Λ:ℝ}
    {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ} {n:ℕ}
    {Φ:Fin (n+1)→Fin 2→ℝ→ℝ} {G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ}
    (hCc:∀j:Fin n,HierarchyAlignedPositions.alignedCenterDifference L
      (fun h k i=>center (μ h k i 0)) n j=0)
    (hp:∀j:Fin n,actualParameters q L (μ 1) j (Φ j.castSucc 1) 0=
      actualParameters q L (μ 0) j (Φ j.castSucc 0) 0)
    (hD:∀(j:Fin n)(i:Fin 4),wienerNorm (κ/2) 1
      (coefficients (weight (κ/4) 1) (G j i 0 0-G j i 1 0))=0):
    coordinateMaximum q L κ Λ μ n Φ G 0=0:=by
  simp only [coordinateMaximum,zero_div,mul_zero,sub_zero,hCc,hp,sub_self,norm_zero,
    Real.toNNReal_zero,hD]
  simp only [←bot_eq_zero,Finset.sup_bot,max_self]
  rfl

private theorem actual_coordinates {q L T κ Λ τStar Cy Cphase Ccompare cGap σObs R M C J Cp Cchart Cpatch Cproj:ℝ}
    {hκ:0<κ} {n:ℕ} {N:Fin 2→ℕ}
    {Ω:Fin 2→ℝ→Plane→ℝ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    {Φ:Fin (n+1)→Fin 2→ℝ→ℝ} {G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ}
    (hG:GraphComparisonData cGap q L T κ Λ σObs R M C τStar J Cp Cchart Cpatch Cproj Cy Cphase Ccompare hκ N strength Ω μ n G)
    (hParam:∀t∈Icc (0:ℝ) T,∀h (j:Fin (n+1)),
      (actualParameters q L (μ h) j (Φ j h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
        FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t)):
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G:=by
  have hC:CoordinateComparisonData q L T κ Λ τStar Cy μ n G:=hG.1.2
  have hP:LowerCoordinatePhaseData q L T κ Λ τStar Cy Cphase Ccompare strength μ n G:=hG.2
  dsimp only [ActualCoordinateData]
  intro t ht hNative
  let pD:=fun h (j:Fin n)=>actualParameters q L (μ h) j (Φ j.castSucc h) t
  let pO:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  have hDon (h:Fin 2) (j:Fin n):
      (pD h j).1∈smallSaddleBox ∧ ‖(pD h j).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
        FullChartSmooth.inverseTuple (pD h j):=hParam t ht h j.castSucc
  have hObs (h:Fin 2):
      (pO h).1∈smallSaddleBox ∧ ‖(pO h).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
        FullChartSmooth.inverseTuple (pO h):=hParam t ht h (Fin.last n)
  refine ⟨?_,?_⟩
  · exact (hC t ht hNative).2 pD (fun h j=>(hDon h j).1)
      (fun h j=>(hDon h j).2.1) (fun h j=>(hDon h j).2.2)
  · exact (hP t ht hNative).2.2 pD (fun h j=>(hDon h j).1)
      (fun h j=>(hDon h j).2.1) (fun h j=>(hDon h j).2.2) pO
      (fun h=>(hObs h).1) (fun h=>(hObs h).2.1) (fun h=>(hObs h).2.2)

private theorem actual_shape {q L T κ Λ τStar Cy Cshape Cphase Ccompare cGap σObs R M C J Cp Cchart Cpatch Cproj:ℝ}
    {hκ:0<κ} {n:ℕ} {N:Fin 2→ℕ}
    {Ω:Fin 2→ℝ→Plane→ℝ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    {Φ:Fin (n+1)→Fin 2→ℝ→ℝ} {G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ}
    (hCshape:0<Cshape) (hCy:1≤Cy)
    (hBound:∀(p q:FullChartSmooth.Parameters)(H K:Plane→Plane)(M D:ℝ),
      p.1∈smallSaddleBox→q.1∈smallSaddleBox→‖p.2.2‖≤1/16→‖q.2.2‖≤1/16→
      (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ H x)→
      (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ H x‖≤M)→
      (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (H-K) x)→
      (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (H-K) x‖≤D)→
      ‖SourceShapeProjection.projected p H-SourceShapeProjection.projected q K‖≤Cshape*(M*‖p-q‖+D))
    (hG:GraphComparisonData cGap q L T κ Λ σObs R M C τStar J Cp Cchart Cpatch Cproj Cy Cphase Ccompare hκ N strength Ω μ n G)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hParam:∀t∈Icc (0:ℝ) T,∀h (j:Fin (n+1)),
      (actualParameters q L (μ h) j (Φ j h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖≤1/16):
    ActualLowerShapeData q L T κ Λ τStar Cy Cshape μ n Φ G:=by
  have hCentered:CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G:=
    hG.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [ActualLowerShapeData]
  intro t ht hNative
  have hF:=hCentered t ht hNative
  have hCoords:=(hActual t ht hNative).1
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let A:=τ*Scales.h L^Scales.beta q
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h j=>HierarchyAlignedPositions.center b h j
  let m:=fun h=>Vortex.centroid
    (center (density d 1 (μ h n 0 t))) (center (density d 1 (μ h n 1 t)))
    (center (density d 1 (μ h n 2 t))) (center (density d 1 (μ h n 3 t)))
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n strength (μ h) t
  let F:=fun h z=>(τ/d) • (U h (c h n+d • z)-U h (c h n))
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let Cc:=fun j:Fin n=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun (j:Fin n) i=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j i-
    HierarchyAlignedPositions.normalizedPosition q L b 1 j i‖
  let D:=fun (j:Fin n) i=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j i 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j i 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let B:=τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
    (512*Cc j+128*Scales.positionRatio q L j*(∑i:Fin 4,Dy j i)+
     67584*(Scales.a q L j/Scales.R L j)^2*(∑i:Fin 4,D j i)))
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  have hMom:=hF.1
  have hMean (h:Fin 2):m h=d⁻¹ • c h n:=by
    dsimp only [m,c,HierarchyAlignedPositions.center,SourceRigidResidual.mean]
    rw [(hMom h 0).2.2,(hMom h 1).2.2,(hMom h 2).2.2,(hMom h 3).2.2]
    simp only [Vortex.centroid,Complex.real_smul,Complex.ofReal_inv]
    ring
  have hTime:time 0 τ (t/τ)=t:=by
    rw [time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L n).ne']
  have hFrozen (h:Fin 2):F h=HierarchyNormalizedRemoteSplit.centered 0 τ d
      (HierarchyNormalizedRemoteSplit.lower q L n strength (μ h)) (t/τ) (m h):=by
    funext z
    dsimp only [HierarchyNormalizedRemoteSplit.centered]
    rw [hTime,hMean h,smul_smul,mul_inv_cancel₀ (Scales.d_pos q L n).ne',one_smul]
  have hParam' (h:Fin 2): (p h).1∈smallSaddleBox ∧ ‖(p h).2.2‖≤1/16:=
    hParam t ht h (Fin.last n)
  have hh:=hBound (p 0) (p 1) (F 0) (F 1) (32*A) B
    (hParam' 0).1 (hParam' 1).1 (hParam' 0).2 (hParam' 1).2
    (fun z hz=>(hF.2.2.1 0 z hz).1)
    (fun z hz=>by simpa only [A,τ,mul_assoc] using (hF.2.2.1 0 z hz).2)
    (fun z hz=>(hF.2.2.2.1 z hz).1) (fun z hz=>(hF.2.2.2.1 z hz).2)
  have hRaw:‖SourceShapeProjection.projected (p 1) (F 1)-SourceShapeProjection.projected (p 0) (F 0)‖≤
      Cshape*(32*A*‖p 1-p 0‖+B):=by
    simpa only [norm_sub_rev] using hh
  have hMax:B≤135168*A*(5+4*Cy)*E:=by
    have hm:=hF.2.2.2.2.2.2.2.1
    have hMaximal:=hCoords.2.2.2.2.2.2.2.1.trans hCoords.2.2.2.2.2.2.1
    have hz:0≤135168*A:=mul_nonneg (by norm_num)
      (mul_nonneg (Scales.tau_pos q L n).le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
    exact hm.trans (by simpa only [A,τ,E,coordinateMaximum,mul_assoc] using mul_le_mul_of_nonneg_left hMaximal hz)
  have hSharp:‖SourceShapeProjection.projected (p 1) (F 1)-SourceShapeProjection.projected (p 0) (F 0)‖≤
      Cshape*(32*A*‖p 1-p 0‖+135168*A*(5+4*Cy)*E):=
    hRaw.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hMax) hCshape.le)
  refine ⟨hMom,hMean,hTime,hFrozen,hRaw,hSharp,?_⟩
  have hA0:0≤A:=mul_nonneg (Scales.tau_pos q L n).le
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hE0:0≤E:=hCoords.2.2.2.2.2.2.2.2.1
  have hK0:0≤135168*(5+4*Cy):=by positivity
  have hFirst:32*A≤(32+135168*(5+4*Cy))*A:=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK0) hA0
  have hSecond:135168*A*(5+4*Cy)≤(32+135168*(5+4*Cy))*A:=by
    rw [mul_right_comm (135168:ℝ) A (5+4*Cy)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num:(0:ℝ)≤32)) hA0
  have hPay:=mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hFirst (norm_nonneg (p 1-p 0)))
    (mul_le_mul_of_nonneg_right hSecond hE0)) hCshape.le
  have hCoarse:=hSharp.trans (by simpa only [←mul_add,←mul_assoc] using hPay)
  simpa only [A,τ,mul_assoc] using hCoarse



private theorem graph_at {q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J ηGraph CQ:ℝ} {N n:ℕ} {hq₁:1<q}
    (hq:3≤q) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (hMargin:Scales.h L/2≤δ) (hη:∀j:ℕ,Scales.eta q L j<ηGraph)
    (hRaw:RawGraphApplication (ap/2) (1/2) (1/4) Λ (1/8)
      (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
      Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower Ccompare ηGraph (by norm_num))
    (p:Parameters q L B N) (u:ℝ→VortexState)
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hQuiet:QuietData q L B δ rn CQ N eQ p)
    (hTagT:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (ψ:ℝ) (hn:n<N) (T:ℝ) (hT:0<T) (hEnd:T≤1):
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k≤n,CenteredChart.axesCLM (fun i=>center
      (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k≤n,core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,n<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,n<k→core k t≤Scales.d q L k*(ap/64))→
    ∃G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ,
      GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8)
        (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
        Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower Ccompare (by norm_num)
        (fun _=>N) strength Ω μ n G:=by
  classical
  dsimp only
  intro hMacroStop hBoxStop hCoreStop hHighGap hHighCore
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let Ω0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyEulerParameterFamily.initial q L B p
    else TriggeredHierarchyInitialData.initial q L B p (u 0) ψ
  let X:=fun (h:Fin 2)=>if h=0 then (eQ p).flow else (eT ψ).flow
  let Y:=fun (h:Fin 2)=>if h=0 then (eQ p).inverseFlow else (eT ψ).inverseFlow
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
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
  have hTop (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i:Fin 4):MemLp (μ h k i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hAll h).1
      ((hAll h).2.2.2.2.2.1 k i) ((hAll h).2.2.2.2.2.2.1 k hk i).2.1 t (hTime t ht)).1
  have hBox (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤n):
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ h k i t)))∈SourceQuietChartClosure.sourceBox:=by
    fin_cases h
    · exact interior_subset (hQData t (hTime t ht) ⟨k,Nat.lt_succ_of_le (hk.trans hn.le)⟩).1
    · exact hBoxStop t ht k hk
  let σ:=fun (_:Fin 2) (_:ℝ) (k:ℕ)=>if k<n then (1/2:ℝ) else ap/2
  have hσ (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N):ap/2≤σ h t k:=by
    dsimp only [σ]
    split_ifs <;> linarith only [hapmax]
  have hσhi (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N):σ h t k≤1:=by
    dsimp only [σ]
    split_ifs <;> linarith only [hapmax]
  have hMatched (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:Fin (n:ℕ)):σ h t k=1/2:=if_pos k.isLt
  have hPhysicalCore (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N):
      ∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μ h k) i t)
        (σ h t k*Scales.d q L k/32)→μ h k i t x=0:=by
    let j:Fin (N+1):=⟨k,Nat.lt_succ_of_le hk⟩
    have hd:0<Scales.d q L k:=Scales.d_pos q L k
    have hRad:0≤σ h t k*Scales.d q L k/32:=by
      exact div_nonneg (mul_nonneg ((half_pos hap).le.trans (hσ h t ht k hk)) hd.le) (by norm_num)
    apply ((hReg h j).2.2.2.2.1 t (hTime t ht) _ hRad).mp
    have hPay:rn≤σ h t k/32:=by
      dsimp only [σ]
      split_ifs
      · nlinarith only [hrnmax,hapmax]
      · linarith only [hrnmax]
    have hLow:Scales.d q L k*rn≤σ h t k*Scales.d q L k/32:=by
      nlinarith only [mul_le_mul_of_nonneg_left hPay hd.le]
    fin_cases h
    · exact ((hQData t (hTime t ht) j).2.1.le.trans
        (mul_le_mul_of_nonneg_left (half_le_self hrn.le) hd.le)).trans hLow
    · by_cases hkn:k≤n
      · exact (hCoreStop t ht k hkn).trans hLow
      · have hnK:(n:ℕ)<k:=Nat.lt_of_not_ge hkn
        have hsig:σ 1 t k=ap/2:=if_neg (not_lt.mpr hnK.le)
        change _≤σ 1 t k*Scales.d q L k/32
        rw [hsig,show (ap/2)*Scales.d q L k/32=Scales.d q L k*(ap/64) by ring]
        exact hHighCore t ht k hk hnK
  have hsep (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i l:Fin 4)
      (hl:l∈Finset.univ.erase i):σ h t k*Scales.d q L k≤‖centroid (μ h k i) t-centroid (μ h k l) t‖:=by
    have hd:0<Scales.d q L k:=Scales.d_pos q L k
    have hUse (h:Fin 2) (hBoxK:CenteredChart.axesCLM
        (fun a=>center (density (Scales.d q L k) 1 (μ h k a t)))∈SourceQuietChartClosure.sourceBox):
        Scales.d q L k/2≤‖center (μ h k i t)-center (μ h k l t)‖:=by
      obtain ⟨hU,hV,hA,hUb,hVb,hξ,θ,hChart⟩:=SourceQuietChartPaths.coordinates hBoxK
      have hCoreN (a:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.ball
          (center (density (Scales.d q L k) 1 (μ h k a t))) (2*σ h t k/32)→
          density (Scales.d q L k) 1 (μ h k a t) x=0:=by
        have hC:=hPhysicalCore h t ht k hk a
        rw [show σ h t k*Scales.d q L k/32=Scales.d q L k*(σ h t k/32) by ring] at hC
        have hNorm:=(SourceCenteredCarrierScalingC1.properties hd (hTop h t ht k hk a)
          (hMacro h t ht k hk a)).2.2.2.mp hC
        filter_upwards [hNorm] with x hx hout
        exact hx (fun hin=>hout (Metric.closedBall_subset_ball (by
          have hp:=hσ h t ht k hk
          nlinarith only [hp,hap]) hin))
      have hGap:=SourceChartPhysicalPairGapC1.properties hd (fun a=>μ h k a t)
        (hTop h t ht k hk) (fun _=>Z h t+(Scales.R L k:Plane))
        (fun _=>δ*Scales.R L k) (hMacro h t ht k hk) hA hUb hVb hξ hChart hCoreN
      exact hGap.2.1 i l (Finset.ne_of_mem_erase hl).symm
    fin_cases h
    · have hh:=hUse 0 (interior_subset (hQData t (hTime t ht) ⟨k,Nat.lt_succ_of_le hk⟩).1)
      have hs:σ 0 t k≤1/2:=by dsimp only [σ];split_ifs <;> linarith only [hapmax]
      have hPay:σ 0 t k*Scales.d q L k≤Scales.d q L k/2:=by
        nlinarith only [mul_le_mul_of_nonneg_right hs hd.le]
      exact hPay.trans hh
    · by_cases hkn:k≤n
      · have hh:=hUse 1 (hBox 1 t ht k hkn)
        have hs:σ 1 t k≤1/2:=by dsimp only [σ];split_ifs <;> linarith only [hapmax]
        have hPay:σ 1 t k*Scales.d q L k≤Scales.d q L k/2:=by
          nlinarith only [mul_le_mul_of_nonneg_right hs hd.le]
        exact hPay.trans hh
      · have hnK:(n:ℕ)<k:=Nat.lt_of_not_ge hkn
        simpa only [σ,if_neg (not_lt.mpr hnK.le),TransportMoment.centroid,CorrectedEnergyStatic.center]
          using! hHighGap t ht k hk hnK i l (Finset.ne_of_mem_erase hl)
  let b0:=fun (_:Fin 2) (j:Fin (n:ℕ)) i=>(Scales.R L j:Plane)+
    Scales.d q L j • CenteredGeometry.configuration 1 (p.val ⟨j,Nat.lt_succ_of_le (j.isLt.le.trans hn.le)⟩) 0 0 0 i
  have hDisk (h:Fin 2) (j:Fin (n:ℕ)) (i:Fin 4):μ0 h j i=ᵐ[volume]
      InitialClusterEnergy.translatedDensity (Scales.a q L j) (b0 h j i):=by
    apply Eventually.of_forall
    intro x
    fin_cases h
    · change QuietHierarchyInitialCarrier.initialTag q L B p j i x=_
      simp only [QuietHierarchyInitialCarrier.initialTag,dif_pos (j.isLt.le.trans hn.le),
        QuietHierarchyEulerParameterFamily.centers,b0,
        TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg]
    · change TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ j i x=_
      simp only [TriggeredHierarchyFiniteTagDataC1.initialTag,
        dif_pos (j.isLt.le.trans hn.le),TriggeredHierarchyInitialData.initialTag,TriggeredHierarchyInitialData.centers,
        if_neg (ne_of_lt (j.isLt.trans hn)),QuietHierarchyEulerParameterFamily.radii,
        QuietHierarchyEulerParameterFamily.centers,b0,TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,
        sub_eq_add_neg]
  obtain ⟨G,hG⟩:=hRaw hT (fun _=>hEnd) hq hL hScale hδ.le hδmax hMargin
    (fun _=>hn.le) (fun j=>hη j) strength (fun i=>by fin_cases i <;> norm_num [ConfigurationField.strength])
    (fun h=>(hAll h).1) (fun h=>(hAll h).2.1) (fun h=>(hAll h).2.2.1) (fun h=>(hAll h).2.2.2.1)
    μ μ0 σ hσ hσhi hMatched (fun h k _ i=>(hAll h).2.2.2.2.2.1 k i)
    (fun h=>Eventually.of_forall fun x=>congrFun (hAll h).2.2.2.2.1 x)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.2.1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.2.2)
    hsep hMacro hPhysicalCore b0 hDisk
  exact ⟨G,hG⟩

theorem exists_constants {ap:ℝ} (hap:0<ap) (hapmax:ap≤1/2):
    ∃Cshape>0,∃Cy:ℝ,1≤Cy ∧ ∃CphaseLower>0,
    let Ccompare:=HierarchyMatchedLowerCoordinatePhaseC1.comparisonConstant Cy CphaseLower
    0<Ccompare ∧ ∃Cproj>0,∃Cp>0,∃Cchart:ℝ,1≤Cchart ∧ ∃Cpatch:ℝ,1≤Cpatch ∧
    ∃ηGraph∈Ioo (0:ℝ) (1/128),∃τStar>0,∃Λ>0,∃Cgraph≥1,∃J≥0,
    Λ*τStar≤(1/4)/4 ∧ ∃Cres>0,∃Cphase>0,
    ∀{q δ:ℝ},3≤q→0<δ→δ≤1/64→∀L0:ℝ,∃Lmin:ℝ,L0≤Lmin ∧
    ∀L:ℝ,Lmin≤L→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→
    ∀{B rn CQ:ℝ}{N:ℕ}{hq₁:1<q}, 0 < rn → rn ≤ ap/64 →
    (∀m:ℕ,B*Scales.ReferenceBox.width q L m<1/16)→
    ∀(p:Parameters q L B N) (u:ℝ→VortexState)
      (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p→
    TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    LowerMatchingData q L B N p u eQ eT→
    ∀ψ:ℝ,∀n:ℕ,n<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k≤n,CenteredChart.axesCLM (fun i=>center
      (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k≤n,core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,n<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,n<k→core k t≤Scales.d q L k*(ap/64))→
    ∃Φ:Fin (n+1)→Fin 2→ℝ→ℝ,
      ((∀j:Fin (n+1),∀h:Fin 2,PhaseWitnessData q L δ 0 (T/Scales.tau q L j) Cphase Cres j N (Ω h) (μ h) (Φ j h)) ∧
      (∀j:Fin (n+1),ActualReceiverCenteredPaths.ChartRows q L T j μ (Φ j)) ∧
      ClosedParameterData q L T n μ Φ ∧ ActualParameterJetsData q L T n N Ω μ Φ ∧
      ∀j:Fin (n+1),∀φ:ℝ→ℝ,
        OriginalReceiverStoppedCharts.QuietLift q L j (μ 0) φ→EqOn φ (Φ j 0) (Icc (0:ℝ) T)) ∧
      ∃G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ,
        GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower Ccompare (by norm_num)
          (fun _=>N) strength Ω μ n G ∧
        ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
        coordinateMaximum q L (1/4) Λ μ n Φ G 0=0 ∧
        ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G:=by
  obtain ⟨Cshape,hCshape,hBound⟩:=SourceShapeProjection.exists_bound
  obtain ⟨Cy,hCy,CphaseLower,hCphaseLower,hCompare,Cproj,hCproj,Cp,hCp,Cchart,hCchart,Cpatch,hCpatch,
    ηGraph,hηGraph,τStar,hStar,Λ,hΛ,Cgraph,hCgraph,J,hJ,hTime,hApply⟩:=
    HierarchyMatchedLowerCoordinatePhaseC1.exists_constants (half_pos hap)
      (by linarith only [hapmax]) (by norm_num:(0:ℝ)<1/2) (by norm_num:(0:ℝ)<1/4) le_rfl
  have hRaw:RawGraphApplication (ap/2) (1/2) (1/4) Λ (1/8)
      (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
      Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower
      (HierarchyMatchedLowerCoordinatePhaseC1.comparisonConstant Cy CphaseLower) ηGraph (by norm_num):=by
    intro H T q₀ L δ n N
    simpa only [show (1/2:ℝ)/4=1/8 by norm_num,GraphComparisonData] using @hApply H T q₀ L δ n N
  obtain ⟨Cres,hCres,Cphase,hCphase,hFamily⟩:=OriginalFamilyParameterCompatibilityHelper.exists_constants
  refine ⟨Cshape,hCshape,Cy,hCy,CphaseLower,hCphaseLower,hCompare,Cproj,hCproj,Cp,hCp,Cchart,hCchart,
    Cpatch,hCpatch,ηGraph,?_,τStar,hStar,Λ,hΛ,Cgraph,hCgraph,J,hJ,hTime,Cres,hCres,Cphase,hCphase,?_⟩
  · norm_num at hηGraph ⊢
    exact hηGraph
  intro q δ hq hδ hδmax L0
  obtain ⟨A,hA⟩:=eventually_atTop.mp (Scales.ConcentricMarginParameters.eventually_margin hδ 1)
  obtain ⟨Lmin,hPrior,hMin0,hSmall⟩:=Scales.SourceEtaSmall.exists_threshold hq hηGraph.1 (max L0 A)
  refine ⟨Lmin,(le_max_left L0 A).trans hPrior,?_⟩
  intro L hMin hL hScale B rn CQ N hq₁ hrn hrnmax hWidth p u eQ eT hQuiet hTagT hLower ψ n hn T hT hEnd
  dsimp only
  intro hMacro hBox hCore hHighGap hHighCore
  let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  obtain ⟨Φ,hOld⟩:=hFamily hq hL hScale hδ hδmax hWidth p u eQ eT hQuiet hTagT hLower ψ n hn T hT hEnd hBox
  have hMargin:Scales.h L/2≤δ:=by
    simpa only [mul_one] using hA L ((le_max_right L0 A).trans (hPrior.trans hMin))
  obtain ⟨G,hG⟩:=graph_at hq hL hScale hδ hδmax hrn hap hapmax hrnmax hMargin
    (fun j=>(hSmall L hMin j).2.1) hRaw p u eQ eT hQuiet hTagT ψ hn T hT hEnd
    hMacro hBox hCore hHighGap hHighCore
  have hParam (t:ℝ) (ht:t∈Icc (0:ℝ) T) (h:Fin 2) (j:Fin (n+1)):
      (actualParameters q L (μ h) j (Φ j h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
        FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t):=(hOld.2.1 j t ht h).2
  have hCoord:=actual_coordinates hG hParam
  refine ⟨Φ,hOld,G,hG,hCoord,?_,actual_shape hCshape hCy hBound hG hCoord
    (fun t ht h j=>⟨(hParam t ht h j).1,(hParam t ht h j).2.1⟩)⟩
  have hEqual (j:Fin (n+1)) (i:Fin 4):μ 1 j i 0=μ 0 j i 0:=
    (hLower ψ ⟨j,Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.isLt).trans hn.le)⟩
      ((Nat.le_of_lt_succ j.isLt).trans_lt hn) i).2.2.1
  have hCc (j:Fin n):HierarchyAlignedPositions.alignedCenterDifference L
      (fun h k i=>center (μ h k i 0)) n j=0:=by
    have hc (k:Fin (n+1)):HierarchyAlignedPositions.center (fun h k i=>center (μ h k i 0)) 1 k=
        HierarchyAlignedPositions.center (fun h k i=>center (μ h k i 0)) 0 k:=by
      simp only [HierarchyAlignedPositions.center,SourceRigidResidual.mean,hEqual k]
    have hcj:HierarchyAlignedPositions.center (fun h k i=>center (μ h k i 0)) 1 (j:ℕ)=
        HierarchyAlignedPositions.center (fun h k i=>center (μ h k i 0)) 0 j:=hc j.castSucc
    have hcn:HierarchyAlignedPositions.center (fun h k i=>center (μ h k i 0)) 1 n=
        HierarchyAlignedPositions.center (fun h k i=>center (μ h k i 0)) 0 n:=hc (Fin.last n)
    simp only [HierarchyAlignedPositions.alignedCenterDifference,HierarchyAlignedPositions.centerDifference,
      hcj,hcn,sub_self,smul_zero]
  have hp (j:Fin n):actualParameters q L (μ 1) j (Φ j.castSucc 1) 0=
      actualParameters q L (μ 0) j (Φ j.castSucc 0) 0:=by
    have hAxes:CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ 1 j i 0)))=
        CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ 0 j i 0))):=by
      congr 1
      funext i
      exact congrArg (fun f:Plane→ℝ=>center (density (Scales.d q L j) 1 f)) (hEqual j.castSucc i)
    have hPhi (h:Fin 2):Φ j.castSucc h 0=0:=(hOld.1 j.castSucc h).2.2.2.2.2.2.1
    dsimp only [actualParameters]
    rw [hAxes,hPhi 1,hPhi 0]
  have hGC:GraphCouplingData q L T (1/4) Λ (1/2) τStar Cgraph (fun _=>N) strength μ n G:=
    hG.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hD (j:Fin n) (i:Fin 4):wienerNorm ((1/4:ℝ)/2) 1
      (coefficients (weight ((1/4:ℝ)/4) 1) (G j i 0 0-G j i 1 0))=0:=by
    have hZero:0≤Scales.tau q L j*min (T/Scales.tau q L j) τStar:=
      mul_nonneg (Scales.tau_pos q L j).le (le_min (div_nonneg hT.le (Scales.tau_pos q L j).le) hStar.le)
    have heq:=(hGC j i).2.2.1 0 ⟨le_rfl,hZero⟩
    have hi:=(hGC j i).2.1
    have hh:=heq.symm.trans hi
    simpa only [zero_div,mul_zero,sub_zero] using hh
  exact coordinateMaximum_zero hCc hp hD

end EulerLean.Patch.OriginalFamilyLowerGraphHelper

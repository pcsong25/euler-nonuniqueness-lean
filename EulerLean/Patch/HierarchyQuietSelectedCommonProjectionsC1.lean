import EulerLean.Patch.HierarchyQuietSelectedCommonLowerJetsC1
import EulerLean.Vortex.SourceShapeProjection
import EulerLean.Vortex.SourcePhaseProjection
import EulerLean.Vortex.SourceOffsetProjection
import EulerLean.Vortex.SourceShapePatchComparison
import EulerLean.Patch.HierarchySourceShapeResidualC1
import EulerLean.Patch.SourceShapePathRegularity
import EulerLean.Patch.SourceQuietChartPaths

/-! Same selected histories: common projected fields, closed parameter paths,
and proportional A/U/V patch rows on the original observer clocks. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedCommonProjectionsC1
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

open HierarchyQuietSelectedCurrentPatchC1

open HierarchyQuietSelectedStableRateC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerGraphSlopeC1
open WeightedWienerSpace CircularMultiplier
open QuietHierarchyEulerParameterFamily CanonicalSpatialRescaling ClusterCorrectedTransport
open Vortex.ConfigurationField HierarchyQuietSelectedLowerShapeC1
open scoped Topology ENNReal
open HierarchyQuietSelectedLowerGraphMaximumC1

open HierarchyQuietSelectedPrefixLowerFieldC1

open HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1

private def CommonShapeProjectionCapability (Ccommon:ℝ):Prop:=
    ∀{q L T κ Λ τStar Cy Cphase Ccompare:ℝ},{n:ℕ}→
    ∀(ε:Fin 4→ℝ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
      (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ),
    CoordinateCommonReceiverData q L T κ Λ τStar Cy ε μ n Φ G→
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G→
    ∀j:ℕ,∀hj:j≤n,∀t∈Icc (0:ℝ) T,
    (∀k:Fin n,t/Scales.tau q L k≤τStar)→
    let jf:Fin (n+1):=⟨j,Nat.lt_succ_of_le hj⟩
    let p:=fun h=>actualParameters q L (μ h) j (Φ jf h) t
    (∀h,(p h).1∈smallSaddleBox)→(∀h,‖(p h).2.2‖≤1/16)→
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let τn:=Scales.tau q L n
    let A:=τn*Scales.h L^Scales.beta q
    let K:Finset (Fin n):=Finset.univ.filter (fun k=>(k:ℕ)≠j)
    let b:=fun h k l=>center (μ h k l t)
    let c:=fun h k=>HierarchyAlignedPositions.center b h k
    let U:=fun h x=>∑k∈K,HierarchyVelocitySplitting.configuration q L ε (fun k l=>μ h k l t) k x
    let F:=fun h z=>(τ/d) • (U h (c h j+d • z)-U h (c h j))
    let Fobs:=fun h=>(τn/τ) • F h
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    (∀h i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h j i t) x • x) volume ∧
      center (density d 1 (μ h j i t))=d⁻¹ • b h j i) ∧
    (∀h,Vortex.centroid
      (center (density d 1 (μ h j 0 t))) (center (density d 1 (μ h j 1 t)))
      (center (density d 1 (μ h j 2 t))) (center (density d 1 (μ h j 3 t)))=d⁻¹ • c h j) ∧
    (∀h,SourceShapeProjection.projected (p h) (Fobs h)=
      (τn/τ) • SourceShapeProjection.projected (p h) (F h)) ∧
    ‖SourceShapeProjection.projected (p 1) (Fobs 1)-
      SourceShapeProjection.projected (p 0) (Fobs 0)‖≤
      Ccommon*(32*A*‖p 1-p 0‖+135168*A*(6+4*Cy)*E) ∧
    ‖(τn/τ) • (SourceShapeProjection.projected (p 1) (F 1)-
      SourceShapeProjection.projected (p 0) (F 0))‖≤
      Ccommon*(32*A*‖p 1-p 0‖+135168*A*(6+4*Cy)*E) ∧
    (j<n→‖SourceShapeProjection.projected (p 1) (Fobs 1)-
      SourceShapeProjection.projected (p 0) (Fobs 0)‖≤
      Ccommon*(32+135168*(6+4*Cy))*A*E)

private theorem exists_common_shape_projection : ∃Ccommon:ℝ,0<Ccommon ∧ CommonShapeProjectionCapability Ccommon :=by
  obtain ⟨Ccommon,hCcommon,hStatic⟩:=SourceShapeProjection.exists_bound
  refine ⟨Ccommon,hCcommon,?_⟩
  intro q L T κ Λ τStar Cy Cphase Ccompare n ε μ Φ G hCommon hActual j hj t ht hClock
  dsimp only
  let jf:Fin (n+1):=⟨j,Nat.lt_succ_of_le hj⟩
  let p:=fun h=>actualParameters q L (μ h) j (Φ jf h) t
  intro hp hξ
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let τn:=Scales.tau q L n
  let A:=τn*Scales.h L^Scales.beta q
  let K:Finset (Fin n):=Finset.univ.filter (fun k=>(k:ℕ)≠j)
  let b:=fun h k l=>center (μ h k l t)
  let c:=fun h k=>HierarchyAlignedPositions.center b h k
  let U:=fun h x=>∑k∈K,HierarchyVelocitySplitting.configuration q L ε (fun k l=>μ h k l t) k x
  let F:=fun h z=>(τ/d) • (U h (c h j+d • z)-U h (c h j))
  let Fobs:=fun h=>(τn/τ) • F h
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  -- Genuine first rows and the physical/normalized unsigned mean precede projection.
  have hRaw:=hCommon.1 j hj t ht hClock
  have hMom:=hRaw.1
  have hMean:=hRaw.2.1
  have hFields:=hCommon.2 j hj t ht hClock
  have hAbs (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (Fobs h) z ∧ ‖fderiv ℝ (Fobs h) z‖≤32*A:=by
    simpa only [A,mul_assoc] using hFields.2.2.2.1 h z hz
  have hDiff (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (Fobs 0-Fobs 1) z ∧
        ‖fderiv ℝ (Fobs 0-Fobs 1) z‖≤135168*A*(6+4*Cy)*E:=
    hFields.2.2.2.2 z hz
  have hP:‖SourceShapeProjection.projected (p 1) (Fobs 1)-
      SourceShapeProjection.projected (p 0) (Fobs 0)‖≤
      Ccommon*(32*A*‖p 1-p 0‖+135168*A*(6+4*Cy)*E):=by
    have hh:=hStatic (p 0) (p 1) (Fobs 0) (Fobs 1) (32*A)
      (135168*A*(6+4*Cy)*E) (hp 0) (hp 1) (hξ 0) (hξ 1)
      (fun z hz=>(hAbs 0 z hz).1) (fun z hz=>(hAbs 0 z hz).2)
      (fun z hz=>(hDiff z hz).1) (fun z hz=>(hDiff z hz).2)
    calc
      _=‖SourceShapeProjection.projected (p 0) (Fobs 0)-
          SourceShapeProjection.projected (p 1) (Fobs 1)‖:=norm_sub_rev _ _
      _≤Ccommon*(32*A*‖p 0-p 1‖+135168*A*(6+4*Cy)*E):=hh
      _=Ccommon*(32*A*‖p 1-p 0‖+135168*A*(6+4*Cy)*E):=
        congrArg (fun x:ℝ=>Ccommon*(32*A*x+135168*A*(6+4*Cy)*E)) (norm_sub_rev _ _)
  have hScale (h:Fin 2):SourceShapeProjection.projected (p h) (Fobs h)=
      (τn/τ) • SourceShapeProjection.projected (p h) (F h):=
    SourceShapeProjection.projected_smul (p h) (τn/τ) (F h)
  have hNative:‖(τn/τ) • (SourceShapeProjection.projected (p 1) (F 1)-
      SourceShapeProjection.projected (p 0) (F 0))‖≤
      Ccommon*(32*A*‖p 1-p 0‖+135168*A*(6+4*Cy)*E):=by
    rw [smul_sub,←hScale 1,←hScale 0]
    exact hP
  refine ⟨hMom,hMean,hScale,hP,hNative,?_⟩
  intro hlt
  have hPDiff:‖p 1-p 0‖≤E:=by
    let k:Fin n:=⟨j,hlt⟩
    have hh:=((hActual t ht hClock).1.2.2.2.2.2.1 k).2
    have he:k.castSucc=jf:=Fin.ext rfl
    simpa only [p,k,he,E,coordinateMaximum] using hh
  have hA:0≤A:=mul_nonneg (Scales.tau_pos q L n).le
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  calc
    _≤Ccommon*(32*A*E+135168*A*(6+4*Cy)*E):=
      hP.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hPDiff (mul_nonneg (by norm_num) hA)) le_rfl)
        hCcommon.le)
    _=Ccommon*(32+135168*(6+4*Cy))*A*E:=by ring

private theorem projected_smul (p:Parameters) (r:ℝ) (F:Plane→Plane):
    SourcePhaseProjection.projected p (r • F)=r • SourcePhaseProjection.projected p F:=by
  unfold SourcePhaseProjection.projected
  rw [show (fun i=>(r • F) (inverseConfiguration p i))=
    r • (fun i=>F (inverseConfiguration p i)) from rfl,map_smul,
    SourcePhaseProjection.angular_smul,smul_eq_mul]

private def CommonPhaseProjectionCapability (Ccommon:ℝ):Prop:=
    ∀{q L T κ Λ τStar Cy Cphase Ccompare:ℝ},{n:ℕ}→
    ∀(ε:Fin 4→ℝ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
      (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ),
    CoordinateCommonReceiverData q L T κ Λ τStar Cy ε μ n Φ G→
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G→
    ∀j:ℕ,∀hj:j≤n,∀t∈Icc (0:ℝ) T,
    (∀k:Fin n,t/Scales.tau q L k≤τStar)→
    let jf:Fin (n+1):=⟨j,Nat.lt_succ_of_le hj⟩
    let p:=fun h=>actualParameters q L (μ h) j (Φ jf h) t
    (∀h,(p h).1∈smallSaddleBox)→(∀h,‖(p h).2.2‖≤1/16)→
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let τn:=Scales.tau q L n
    let A:=τn*Scales.h L^Scales.beta q
    let K:Finset (Fin n):=Finset.univ.filter (fun k=>(k:ℕ)≠j)
    let b:=fun h k l=>center (μ h k l t)
    let c:=fun h k=>HierarchyAlignedPositions.center b h k
    let U:=fun h x=>∑k∈K,HierarchyVelocitySplitting.configuration q L ε (fun k l=>μ h k l t) k x
    let F:=fun h z=>(τ/d) • (U h (c h j+d • z)-U h (c h j))
    let Fobs:=fun h=>(τn/τ) • F h
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    (∀h i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h j i t) x • x) volume ∧
      center (density d 1 (μ h j i t))=d⁻¹ • b h j i) ∧
    (∀h,Vortex.centroid
      (center (density d 1 (μ h j 0 t))) (center (density d 1 (μ h j 1 t)))
      (center (density d 1 (μ h j 2 t))) (center (density d 1 (μ h j 3 t)))=d⁻¹ • c h j) ∧
    (∀h,SourcePhaseProjection.projected (p h) (Fobs h)=
      (τn/τ) • SourcePhaseProjection.projected (p h) (F h)) ∧
    |SourcePhaseProjection.projected (p 1) (Fobs 1)-
      SourcePhaseProjection.projected (p 0) (Fobs 0)|≤
      Ccommon*(32*A*‖p 1-p 0‖+135168*A*(6+4*Cy)*E) ∧
    |(τn/τ) • (SourcePhaseProjection.projected (p 1) (F 1)-
      SourcePhaseProjection.projected (p 0) (F 0))|≤
      Ccommon*(32*A*‖p 1-p 0‖+135168*A*(6+4*Cy)*E) ∧
    (j<n→|SourcePhaseProjection.projected (p 1) (Fobs 1)-
      SourcePhaseProjection.projected (p 0) (Fobs 0)|≤
      Ccommon*(32+135168*(6+4*Cy))*A*E)

private theorem exists_common_phase_projection : ∃Ccommon:ℝ,0<Ccommon ∧ CommonPhaseProjectionCapability Ccommon :=by
  obtain ⟨Ccommon,hCcommon,hStatic⟩:=SourcePhaseProjection.exists_bound
  refine ⟨Ccommon,hCcommon,?_⟩
  intro q L T κ Λ τStar Cy Cphase Ccompare n ε μ Φ G hCommon hActual j hj t ht hClock
  dsimp only
  let jf:Fin (n+1):=⟨j,Nat.lt_succ_of_le hj⟩
  let p:=fun h=>actualParameters q L (μ h) j (Φ jf h) t
  intro hp hξ
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let τn:=Scales.tau q L n
  let A:=τn*Scales.h L^Scales.beta q
  let K:Finset (Fin n):=Finset.univ.filter (fun k=>(k:ℕ)≠j)
  let b:=fun h k l=>center (μ h k l t)
  let c:=fun h k=>HierarchyAlignedPositions.center b h k
  let U:=fun h x=>∑k∈K,HierarchyVelocitySplitting.configuration q L ε (fun k l=>μ h k l t) k x
  let F:=fun h z=>(τ/d) • (U h (c h j+d • z)-U h (c h j))
  let Fobs:=fun h=>(τn/τ) • F h
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  -- Genuine first rows and the physical/normalized unsigned mean precede projection.
  have hRaw:=hCommon.1 j hj t ht hClock
  have hMom:=hRaw.1
  have hMean:=hRaw.2.1
  have hFields:=hCommon.2 j hj t ht hClock
  have hAbs (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (Fobs h) z ∧ ‖fderiv ℝ (Fobs h) z‖≤32*A:=by
    simpa only [A,mul_assoc] using hFields.2.2.2.1 h z hz
  have hDiff (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (Fobs 0-Fobs 1) z ∧
        ‖fderiv ℝ (Fobs 0-Fobs 1) z‖≤135168*A*(6+4*Cy)*E:=
    hFields.2.2.2.2 z hz
  have hP:|SourcePhaseProjection.projected (p 1) (Fobs 1)-
      SourcePhaseProjection.projected (p 0) (Fobs 0)|≤
      Ccommon*(32*A*‖p 1-p 0‖+135168*A*(6+4*Cy)*E):=by
    have hh:=hStatic (p 0) (p 1) (Fobs 0) (Fobs 1) (32*A)
      (135168*A*(6+4*Cy)*E) (hp 0) (hp 1) (hξ 0) (hξ 1)
      (fun z hz=>(hAbs 0 z hz).1) (fun z hz=>(hAbs 0 z hz).2)
      (fun z hz=>(hDiff z hz).1) (fun z hz=>(hDiff z hz).2)
    calc
      _=|SourcePhaseProjection.projected (p 0) (Fobs 0)-
          SourcePhaseProjection.projected (p 1) (Fobs 1)|:=abs_sub_comm _ _
      _≤Ccommon*(32*A*‖p 0-p 1‖+135168*A*(6+4*Cy)*E):=hh
      _=Ccommon*(32*A*‖p 1-p 0‖+135168*A*(6+4*Cy)*E):=
        congrArg (fun x:ℝ=>Ccommon*(32*A*x+135168*A*(6+4*Cy)*E)) (norm_sub_rev _ _)
  have hScale (h:Fin 2):SourcePhaseProjection.projected (p h) (Fobs h)=
      (τn/τ) • SourcePhaseProjection.projected (p h) (F h):=
    projected_smul (p h) (τn/τ) (F h)
  have hNative:|(τn/τ) • (SourcePhaseProjection.projected (p 1) (F 1)-
      SourcePhaseProjection.projected (p 0) (F 0))|≤
      Ccommon*(32*A*‖p 1-p 0‖+135168*A*(6+4*Cy)*E):=by
    rw [smul_sub,←hScale 1,←hScale 0]
    exact hP
  refine ⟨hMom,hMean,hScale,hP,hNative,?_⟩
  intro hlt
  have hPDiff:‖p 1-p 0‖≤E:=by
    let k:Fin n:=⟨j,hlt⟩
    have hh:=((hActual t ht hClock).1.2.2.2.2.2.1 k).2
    have he:k.castSucc=jf:=Fin.ext rfl
    simpa only [p,k,he,E,coordinateMaximum] using hh
  have hA:0≤A:=mul_nonneg (Scales.tau_pos q L n).le
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  calc
    _≤Ccommon*(32*A*E+135168*A*(6+4*Cy)*E):=
      hP.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hPDiff (mul_nonneg (by norm_num) hA)) le_rfl)
        hCcommon.le)
    _=Ccommon*(32+135168*(6+4*Cy))*A*E:=by ring

private theorem offset_projection_payment {q L T κ Λ τStar Cy Cphase Ccompare:ℝ} {n:ℕ}
    (hCy:0≤Cy) (ε:Fin 4→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hFields:CoordinateCommonReceiverData q L T κ Λ τStar Cy ε μ n Φ G)
    (hBox:∀t∈Icc (0:ℝ) T,∀h (j:Fin n),
      (actualParameters q L (μ h) j (Φ j.castSucc h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ j.castSucc h) t).2.2‖≤1/16)
    (j:Fin n) (t:ℝ) (ht:t∈Icc (0:ℝ) T)
    (hClock:∀k:Fin n,t/Scales.tau q L k≤τStar):
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let τn:=Scales.tau q L n
    let b:=fun h k i=>center (μ h k i t)
    let c:=fun h k=>HierarchyAlignedPositions.center b h k
    let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h j
    let K:Finset (Fin n):=Finset.univ.filter (fun k:Fin n=>(k:ℕ)≠(j:ℕ))
    let U:=fun h x=>∑k∈K,HierarchyVelocitySplitting.configuration q L ε (fun k i=>μ h k i t) k x
    let F:=fun h z=>(τ/d) • (U h (c h j+d • z)-U h (c h j))
    let A:=τn*Scales.h L^Scales.beta q
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    ‖(τn/τ) • (SourceOffsetProjection.projected (Y 1) (F 1)-
        SourceOffsetProjection.projected (Y 0) (F 0))‖≤
      (64*Cy+540672*(6+4*Cy))*A*E:=by
  classical
  dsimp only
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let τn:=Scales.tau q L n
  let b:=fun h k i=>center (μ h k i t)
  let c:=fun h k=>HierarchyAlignedPositions.center b h k
  let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h j
  let K:Finset (Fin n):=Finset.univ.filter (fun k:Fin n=>(k:ℕ)≠(j:ℕ))
  let U:=fun h x=>∑k∈K,HierarchyVelocitySplitting.configuration q L ε (fun k i=>μ h k i t) k x
  let F:=fun h z=>(τ/d) • (U h (c h j+d • z)-U h (c h j))
  let Fo:=fun h:Fin 2=>(τn/τ) • F h
  let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
  let A:=τn*Scales.h L^Scales.beta q
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let M:=32*A
  let D:=135168*A*(6+4*Cy)*E
  have hAt:=hActual t ht hClock
  have hEq (h:Fin 2):Y h=FullChartSmooth.inverseConfiguration (p h):=hAt.1.1 h j
  have hY (h:Fin 2) (i:Fin 4):Y h i∈Metric.closedBall (0:Plane) 2:=by
    have hp:=(hBox t ht h j).1
    have hξ:=(hBox t ht h j).2
    have hA:|(p h).1.1-1|≤1/16:=abs_le.mpr ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩
    have hU:|(p h).1.2.1|≤1/16:=abs_le.mpr ⟨by linarith [hp.2.1.1],hp.2.1.2⟩
    have hV:|(p h).1.2.2|≤1/16:=abs_le.mpr ⟨by linarith [hp.2.2.1],hp.2.2.2⟩
    rw [hEq h]
    simpa only [Metric.mem_closedBall,dist_zero_right,FullChartSmooth.inverseConfiguration] using
      (CenteredGeometry.source_box_geometry _ _ _ _ _ hA hU hV hξ).2.1 i
  have hYdiff:‖Y 0-Y 1‖≤Cy*‖p 1-p 0‖:=hAt.1.2.1 j
  have hPe:‖p 1-p 0‖≤E:=(hAt.1.2.2.2.2.2.1 j).2
  have hE:0≤E:=(norm_nonneg _).trans hPe
  have hA:0≤A:=mul_nonneg (Scales.tau_pos q L n).le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hM:0≤M:=mul_nonneg (by norm_num) hA
  have hD:0≤D:=by dsimp only [D]; positivity
  have hCommon:=hFields.2 j (Nat.le_of_lt j.isLt) t ht hClock
  have hJet (h:Fin 2) (x:Plane) (hx:x∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (Fo h) x ∧ ‖fderiv ℝ (Fo h) x‖≤M:=by
    simpa only [M,A,mul_assoc] using hCommon.2.2.2.1 h x hx
  have hDiff (x:Plane) (hx:x∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (Fo 0-Fo 1) x‖≤D:=(hCommon.2.2.2.2 x hx).2
  have hCompare:=SourceOffsetProjection.comparison (hY 1) (hY 0)
    (fun x hx=>(hJet 1 x hx).1) (fun x hx=>(hJet 0 x hx).1) hM hD
    (fun x hx=>(hJet 0 x hx).2) hDiff
  have hBound:‖SourceOffsetProjection.projected (Y 1) (Fo 1)-
      SourceOffsetProjection.projected (Y 0) (Fo 0)‖≤2*(M*(Cy*E)+2*D):=by
    rw [norm_sub_rev]
    apply hCompare.trans
    apply (mul_le_mul_of_nonneg_right SourceOffsetProjection.norm_Loff_le_two
      (add_nonneg (mul_nonneg hM (norm_nonneg _)) (mul_nonneg (by norm_num) hD))).trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left
        (hYdiff.trans (mul_le_mul_of_nonneg_left hPe hCy)) hM) le_rfl) (by norm_num)
  have hIdent:SourceOffsetProjection.projected (Y 1) (Fo 1)-
      SourceOffsetProjection.projected (Y 0) (Fo 0)=
      (τn/τ) • (SourceOffsetProjection.projected (Y 1) (F 1)-
        SourceOffsetProjection.projected (Y 0) (F 0)):=by
    change SourceOffsetProjection.projected (Y 1) ((τn/τ) • F 1)-
      SourceOffsetProjection.projected (Y 0) ((τn/τ) • F 0)=_
    rw [SourceOffsetProjection.projected_smul,SourceOffsetProjection.projected_smul,smul_sub]
  rw [←hIdent]
  exact hBound.trans_eq (by dsimp only [M,D]; ring)

private theorem parameter_closed
    {q L δ T Cphase Cres:ℝ} {j N:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ} {Φ:ℝ→ℝ}
    (hT:0≤T)
    (hΦ:PhaseWitnessData q L δ 0 (T/Scales.tau q L j) Cphase Cres j N Ω μ Φ)
    (hBox:∀t∈Icc (0:ℝ) T,CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L j) 1 (μ j i t)))∈SourceQuietChartClosure.sourceBox):
    AbsolutelyContinuousOnInterval (actualParameters q L μ j Φ) 0 T ∧
    ContinuousOn (actualParameters q L μ j Φ) (Icc (0:ℝ) T):=by
  let γ:=fun t=>CenteredChart.axesCLM
    (fun i=>center (density (Scales.d q L j) 1 (μ j i t)))
  have hτ:0<Scales.tau q L j:=Scales.tau_pos q L j
  have hEnd:0+Scales.tau q L j*(T/Scales.tau q L j)=T:=by
    rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hγ:AbsolutelyContinuousOnInterval γ 0 T:=by
    simpa only [γ,hEnd] using hΦ.2.1
  have hPhiAC:AbsolutelyContinuousOnInterval Φ 0 T:=by
    simpa only [hEnd] using hΦ.2.2.2.1
  have hBoxU:∀t∈uIcc (0:ℝ) T,γ t∈SourceQuietChartClosure.sourceBox:=by
    simpa only [uIcc_of_le hT,γ] using hBox
  let A:=fun t=>Intrinsic.A (γ t).1.1 (γ t).1.2
  let U:=fun t=>ContinuousUnstableObservable.value (γ t).1
  let V:=fun t=>CanonicalQuietStopMonitorsC1.stableValue (γ t).1
  let ξ:=fun t=>(γ t).2
  -- This choice is geometric only; it supplies no physical phase path or jet.
  obtain ⟨θ,hChart⟩:=SourceQuietChartPaths.exists_phase γ (uIcc (0:ℝ) T) hBoxU
  have hAUV:=SourceShapePathRegularity.coordinates_ac hγ A U V θ ξ
    (fun t ht=>(hChart t ht).1) (fun t ht=>(hChart t ht).2.1)
    (fun t ht=>(hChart t ht).2.2.1) (fun t ht=>(hChart t ht).2.2.2.2)
  have hU:AbsolutelyContinuousOnInterval (fun t=>ActualSaddle.U (γ t).1.1 (γ t).1.2) 0 T:=
    TransportMoment.absolutelyContinuousOnInterval_congr hAUV.2.1
      (fun t ht=>(SourceQuietChartPaths.coordinates (hBoxU t ht)).1)
  have hV:AbsolutelyContinuousOnInterval (fun t=>ActualSaddle.V (γ t).1.1 (γ t).1.2) 0 T:=
    TransportMoment.absolutelyContinuousOnInterval_congr hAUV.2.2
      (fun t ht=>(SourceQuietChartPaths.coordinates (hBoxU t ht)).2.1)
  have hξ:AbsolutelyContinuousOnInterval ξ 0 T:=
    Euler.absolutelyContinuousOnInterval_comp_lipschitz hγ
      (ContinuousLinearMap.snd ℝ (Plane×Plane) Plane).lipschitz
  have hP:AbsolutelyContinuousOnInterval (actualParameters q L μ j Φ) 0 T:=
    Euler.absolutelyContinuousOnInterval_prodMk
      (Euler.absolutelyContinuousOnInterval_prodMk hAUV.1
        (Euler.absolutelyContinuousOnInterval_prodMk hU hV))
      (Euler.absolutelyContinuousOnInterval_prodMk hPhiAC hξ)
  exact ⟨hP,by simpa only [uIcc_of_le hT] using hP.continuousOn⟩

private theorem pair_closed
    {q L δ T Cphase Cres:ℝ} {j N:ℕ}
    {Ω:Fin 2→ℝ→Plane→ℝ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    {Φ:Fin 2→ℝ→ℝ}
    (hT:0≤T)
    (hΦ:∀h,PhaseWitnessData q L δ 0 (T/Scales.tau q L j) Cphase Cres j N (Ω h) (μ h) (Φ h))
    (hBox:∀h,∀t∈Icc (0:ℝ) T,CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))∈SourceQuietChartClosure.sourceBox):
    let P:=fun h=>actualParameters q L (μ h) j (Φ h)
    (∀h,AbsolutelyContinuousOnInterval (P h) 0 T ∧ ContinuousOn (P h) (Icc (0:ℝ) T)) ∧
    AbsolutelyContinuousOnInterval (fun t=>P 1 t-P 0 t) 0 T ∧
    ContinuousOn (fun t=>P 1 t-P 0 t) (Icc (0:ℝ) T) ∧
    AbsolutelyContinuousOnInterval (fun t=>‖P 1 t-P 0 t‖) 0 T ∧
    ContinuousOn (fun t=>‖P 1 t-P 0 t‖) (Icc (0:ℝ) T):=by
  dsimp only
  have hP:=fun h=>parameter_closed hT (hΦ h) (hBox h)
  have hDiff:AbsolutelyContinuousOnInterval
      (fun t=>actualParameters q L (μ 1) j (Φ 1) t-actualParameters q L (μ 0) j (Φ 0) t) 0 T:=
    (hP 1).1.sub (hP 0).1
  have hNorm:=Euler.absolutelyContinuousOnInterval_comp_lipschitz hDiff
    (lipschitzWith_one_norm : LipschitzWith 1 (norm:Parameters→ℝ))
  exact ⟨hP,hDiff,by simpa only [uIcc_of_le hT] using hDiff.continuousOn,
    hNorm,by simpa only [uIcc_of_le hT] using hNorm.continuousOn⟩

/-- Transparent OUTPUT only. Both physical point-error rows keep every companion;
all real phases are admitted under genuine small-box and axes reconstruction. -/
def GlobalShapePatchData (q L T κ Λ R M C σObs τStar Caction:ℝ)
    (N:Fin 2→ℕ) (ε:Fin 4→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (j:ℕ)
    (G:Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let η:=Scales.eta q L j
  let a:=Scales.a q L j
  let ell:=σObs*d/2
  let b:=fun h i t=>center (μ h j i t)
  let Γ:=fun l=>Scales.Gamma q L j*ε l
  let Vp:=fun h i t=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun j l=>μ h j l t)
  let remote:=fun h t=>HierarchyExteriorFiniteGradient.field q L (N h) j ε (fun j l=>μ h j l t)
  let point:=fun h i t=>∑l∈Finset.univ.erase i,(Γ l) • kernel (b h i t-b h l t)
  let obs:=fun h i t=>(∫x:Plane,μ h j i t x • Vp h i t x)-Vp h i t (b h i t)
  let Q:=fun h i l t=>canonicalVelocity (fun y=>Γ l*μ h j l t y) (b h i t)-
    (Γ l) • kernel (b h i t-b h l t)
  let r:=fun h i t=>(∫x:Plane,μ h j i t x • Vp h i t x)-
    (remote h t (b h i t)+point h i t)
  let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i)
  let D:=fun l t=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G l 0 ((t/τ)/η^2)-G l 1 ((t/τ)/η^2)))
  let B:=fun i t=>C*η^2*((d/τ)*M*D i t+d*η^2*A i t)
  let position:=fun i l t=>‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖
  let Cabs:=4*HierarchyCentroidAverage.hessianConstant σObs+256/σObs^3
  let L96:=fun i t=>B i t+∑l∈Finset.univ.erase i,|Γ l| *
    ((4224*a^2/ell^3)*D l t+(96/ell^4)*variance (μ 1 j l t)*position i l t)
  let L384:=fun i t=>B i t+∑l∈Finset.univ.erase i,|Γ l| *
    ((4224*a^2/ell^3)*D l t+(384*a^2/ell^4)*position i l t)
  ∀t∈Icc (0:ℝ) T,t/τ≤τStar→
    (∀i h,Integrable (fun x:Plane=>μ h j i t x • Vp h i t x) volume ∧
      r h i t=obs h i t+∑l∈Finset.univ.erase i,Q h i l t) ∧
    ‖fun i=>r 0 i t‖≤Cabs*(d/τ)*η^2 ∧
    ∀p:Fin 2→Parameters,
    (∀h,(p h).1∈smallSaddleBox)→(∀h,‖(p h).2.2‖≤1/16)→
    (∀h,CenteredChart.axesCLM (fun i=>center (density d 1 (μ h j i t)))=inverseTuple (p h))→
    ∀τObs:ℝ,0<τObs→
      let E:=fun h:Fin 2=>fun i:Fin 4=>(τObs/d) • r h i t
      let P:=fun h=>SourceShapePatchComparison.action (p h) (E h)
      (∀h,P h=HierarchySourceShapeResidualC1.patch (p h) (E h)) ∧
      ‖E 0‖≤Cabs*(τObs/τ)*η^2 ∧
      ‖P 1-P 0‖≤Caction*((τObs/d)*(∑i:Fin 4,L96 i t)+Cabs*(τObs/τ)*η^2*‖p 1-p 0‖) ∧
      ‖P 1-P 0‖≤Caction*((τObs/d)*(∑i:Fin 4,L384 i t)+Cabs*(τObs/τ)*η^2*‖p 1-p 0‖)

private def GlobalShapePatchCapability (Caction:ℝ):Prop:=
    ∀{q L T κ Λ R M C σObs τStar Cchart:ℝ} {j:ℕ},
    ∀(N:Fin 2→ℕ)(ε:Fin 4→ℝ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
      (G:Fin 4→Fin 2→ℝ→Space ℤ),
    PointRemainderData q L T κ Λ R M C σObs τStar N ε μ j G→
    ProjectedPatchData q L T κ Λ R M C σObs τStar Cchart N ε μ j G→
    GlobalShapePatchData q L T κ Λ R M C σObs τStar Caction N ε μ j G

private theorem exists_global_shape_patch : ∃Caction:ℝ,1≤Caction ∧ GlobalShapePatchCapability Caction :=by
  obtain ⟨Caction,hCaction,hStatic⟩:=SourceShapePatchComparison.exists_bound
  refine ⟨Caction,hCaction,?_⟩
  intro q L T κ Λ R M C σObs τStar Cchart j N ε μ G hPoint hProjected
  dsimp only [GlobalShapePatchData]
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let η:=Scales.eta q L j
  let a:=Scales.a q L j
  let ell:=σObs*d/2
  let b:=fun h i t=>center (μ h j i t)
  let Γ:=fun l=>Scales.Gamma q L j*ε l
  let Vp:=fun h i t=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun j l=>μ h j l t)
  let remote:=fun h t=>HierarchyExteriorFiniteGradient.field q L (N h) j ε (fun j l=>μ h j l t)
  let point:=fun h i t=>∑l∈Finset.univ.erase i,(Γ l) • kernel (b h i t-b h l t)
  let r:=fun h i t=>(∫x:Plane,μ h j i t x • Vp h i t x)-
    (remote h t (b h i t)+point h i t)
  let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i)
  let D:=fun l t=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G l 0 ((t/τ)/η^2)-G l 1 ((t/τ)/η^2)))
  let B:=fun i t=>C*η^2*((d/τ)*M*D i t+d*η^2*A i t)
  let position:=fun i l t=>‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖
  let Cabs:=4*HierarchyCentroidAverage.hessianConstant σObs+256/σObs^3
  let L96:=fun i t=>B i t+∑l∈Finset.univ.erase i,|Γ l| *
    ((4224*a^2/ell^3)*D l t+(96/ell^4)*variance (μ 1 j l t)*position i l t)
  let L384:=fun i t=>B i t+∑l∈Finset.univ.erase i,|Γ l| *
    ((4224*a^2/ell^3)*D l t+(384*a^2/ell^4)*position i l t)
  have hd:0<d:=Scales.d_pos q L j
  have hτ:0<τ:=Scales.tau_pos q L j
  intro t ht hClock
  have hRem (i:Fin 4):=(hPoint t ht hClock i)
  -- Unconditional SAME-G quiet PDE cap is extracted before any phase query.
  have hQuiet:‖fun i=>r 0 i t‖≤Cabs*(d/τ)*η^2:=(hProjected t ht hClock).1
  refine ⟨fun i h=>(hRem i).1 h,hQuiet,?_⟩
  intro p hp hξ hChart τObs hτObs
  let E:=fun h:Fin 2=>fun i:Fin 4=>(τObs/d) • r h i t
  have hE0:‖E 0‖≤Cabs*(τObs/τ)*η^2:=by
    change ‖(τObs/d) • (fun i:Fin 4=>r 0 i t)‖≤_
    rw [norm_smul,Real.norm_of_nonneg (div_pos hτObs hd).le]
    apply (mul_le_mul_of_nonneg_left hQuiet (div_pos hτObs hd).le).trans_eq
    calc
      (τObs/d)*(Cabs*(d/τ)*η^2)=Cabs*((τObs/d)*(d/τ))*η^2:=by ac_rfl
      _=Cabs*(τObs/τ)*η^2:=by rw [div_mul_div_cancel₀ hd.ne']
  have hDiff (F:Fin 4→ℝ) (hF:∀i,‖r 0 i t-r 1 i t‖≤F i):
      ‖E 1-E 0‖≤(τObs/d)*(∑i,F i):=by
    have hFn (i:Fin 4):0≤F i:=(norm_nonneg _).trans (hF i)
    have hRF:‖(fun i:Fin 4=>r 0 i t)-(fun i:Fin 4=>r 1 i t)‖≤∑i,F i:=by
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _=>hFn i)).mpr
      intro i
      exact (hF i).trans (Finset.single_le_sum (fun i _=>hFn i) (Finset.mem_univ i))
    rw [norm_sub_rev (E 1) (E 0)]
    change ‖(τObs/d) • (fun i:Fin 4=>r 0 i t)-(τObs/d) • (fun i:Fin 4=>r 1 i t)‖≤_
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (div_pos hτObs hd).le]
    exact mul_le_mul_of_nonneg_left hRF (div_pos hτObs hd).le
  have hAction:=hStatic (p 1) (p 0) (E 1) (E 0) (hp 1) (hp 0) (hξ 1) (hξ 0)
  have hBound (F:Fin 4→ℝ) (hF:∀i,‖r 0 i t-r 1 i t‖≤F i):
      ‖SourceShapePatchComparison.action (p 1) (E 1)-
        SourceShapePatchComparison.action (p 0) (E 0)‖≤
        Caction*((τObs/d)*(∑i,F i)+Cabs*(τObs/τ)*η^2*‖p 1-p 0‖):=by
    apply hAction.trans
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hCaction)
    exact (add_le_add (hDiff F hF) (mul_le_mul_of_nonneg_left hE0 (norm_nonneg _))).trans_eq
      (by ac_rfl)
  exact ⟨fun _=>rfl,hE0,hBound (fun i=>L96 i t) (fun i=>(hRem i).2.1),
    hBound (fun i=>L384 i t) (fun i=>(hRem i).2.2.1)⟩

private theorem coarse_l384_payment
    {q L T κ Λ τStar Cy Cphase Ccompare R M C:ℝ} {n:ℕ}
    (hCy:0≤Cy) (hM:0≤M) (hC:0≤C)
    (N:Fin 2→ℕ) (ε:Fin 4→ℝ) (hε:∀l,|ε l|=1)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (j:Fin n) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (hClock:∀k:Fin n,t/Scales.tau q L k≤τStar):
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let τn:=Scales.tau q L n
    let η:=Scales.eta q L j
    let a:=Scales.a q L j
    let ell:=d/4
    let b:=fun h k i=>center (μ h k i t)
    let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun k l=>μ h k l u)
    let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i)
      (fun u=>center (μ 0 j i u)) (fun u=>center (μ 1 j i u)) t
    let D:=fun l=>wienerNorm (κ/2-Λ*(t/τ)) 1
      (coefficients (weight (κ/4) 1) (G j l 0 ((t/τ)/η^2)-G j l 1 ((t/τ)/η^2)))
    let B:=fun i=>C*η^2*((d/τ)*M*D i+d*η^2*A i)
    let position:=fun i l=>‖(b 0 j i-b 0 j l)-(b 1 j i-b 1 j l)‖
    let L384:=fun i=>B i+∑l∈Finset.univ.erase i,|Scales.Gamma q L j*ε l| *
      ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l)
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
    let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
    (τn/d)*(∑i:Fin 4,L384 i)≤
      (4*C*M+3244032+2359296*Cy)*(τn/τ)*η^2*E+C*τn*η^4*(∑i:Fin 4,A i) ∧
    (τn/d)*(∑i:Fin 4,L384 i)+Cabs*(τn/τ)*η^2*‖p 1-p 0‖≤
      (4*C*M+3244032+2359296*Cy+Cabs)*(τn/τ)*η^2*E+C*τn*η^4*(∑i:Fin 4,A i):=by
  dsimp only
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let τn:=Scales.tau q L n
  let η:=Scales.eta q L j
  let a:=Scales.a q L j
  let ell:=d/4
  let b:=fun h k i=>center (μ h k i t)
  let Y:=fun h i=>HierarchyAlignedPositions.normalizedPosition q L b h j i
  let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun k l=>μ h k l u)
  let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i)
    (fun u=>center (μ 0 j i u)) (fun u=>center (μ 1 j i u)) t
  let D:=fun l=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G j l 0 ((t/τ)/η^2)-G j l 1 ((t/τ)/η^2)))
  let B:=fun i=>C*η^2*((d/τ)*M*D i+d*η^2*A i)
  let position:=fun i l=>‖(b 0 j i-b 0 j l)-(b 1 j i-b 1 j l)‖
  let L384:=fun i=>B i+∑l∈Finset.univ.erase i,|Scales.Gamma q L j*ε l| *
    ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l)
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
  let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
  have hd:0<d:=Scales.d_pos q L j
  have hτ:0<τ:=Scales.tau_pos q L j
  have hτn:0<τn:=Scales.tau_pos q L n
  have hRow:=(hActual t ht hClock).1
  have hP:‖p 1-p 0‖≤E:=(hRow.2.2.2.2.2.1 j).2
  have hD (l:Fin 4):D l≤E:=(hRow.2.2.2.2.1 j l).2
  have hDy (l:Fin 4):‖Y 0 l-Y 1 l‖≤Cy*E:=
    (hRow.2.2.1 j l).trans (mul_le_mul_of_nonneg_left hP hCy)
  have hPos (i l:Fin 4):position i l≤2*d*Cy*E:=by
    have he:(b 0 j i-b 0 j l)-(b 1 j i-b 1 j l)=
        d • ((Y 0 i-Y 1 i)-(Y 0 l-Y 1 l)):=by
      rw [sub_sub_sub_comm,HierarchyAlignedPositions.pair_difference q L b n j j i l,
        add_sub_add_left_eq_sub,←smul_sub]
    dsimp only [position]
    rw [he,norm_smul,Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hDy i) (hDy l))) hd.le).trans_eq (by ring)
  have hCoeff1:Scales.Gamma q L j*(4224*a^2/ell^3)=270336*(d/τ)*η^2:=by
    dsimp only [a,ell,τ,Scales.a,Scales.tau,d]
    field_simp [(Scales.d_pos q L j).ne',(Scales.Gamma_pos q L j).ne']
    ring
  have hCoeff2:Scales.Gamma q L j*(384*a^2/ell^4)=98304*η^2/τ:=by
    dsimp only [a,ell,τ,Scales.a,Scales.tau,d]
    field_simp [(Scales.d_pos q L j).ne',(Scales.Gamma_pos q L j).ne']
    ring
  let pairCap:=(270336+196608*Cy)*(d/τ)*η^2*E
  have hPair (i l:Fin 4):|Scales.Gamma q L j*ε l| *
      ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l)≤pairCap:=by
    rw [abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hε l,mul_one,mul_add,
      ←mul_assoc,←mul_assoc,hCoeff1,hCoeff2]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (hD l) (by positivity))
      (mul_le_mul_of_nonneg_left (hPos i l) (by positivity))).trans_eq (by dsimp only [pairCap];ring)
  have hPairSum (i:Fin 4):
      (∑l∈Finset.univ.erase i,|Scales.Gamma q L j*ε l| *
        ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l))≤3*pairCap:=by
    calc
      _≤∑_l∈Finset.univ.erase i,pairCap:=Finset.sum_le_sum fun l _=>hPair i l
      _=3*pairCap:=by simp
  have hBase (i:Fin 4):B i≤C*η^2*((d/τ)*M*E+d*η^2*A i):=
    mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hD i) (by positivity)) le_rfl) (by positivity)
  have hSum:(∑i:Fin 4,L384 i)≤
      4*(C*η^2*((d/τ)*M*E))+C*d*η^4*(∑i:Fin 4,A i)+12*pairCap:=by
    calc
      _≤∑i:Fin 4,(C*η^2*((d/τ)*M*E+d*η^2*A i)+3*pairCap):=
        Finset.sum_le_sum fun i _=>add_le_add (hBase i) (hPairSum i)
      _=4*(C*η^2*((d/τ)*M*E))+C*d*η^4*(∑i:Fin 4,A i)+12*pairCap:=by
        simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,←Finset.mul_sum]
        ring
  have hMain:(τn/d)*(∑i:Fin 4,L384 i)≤
      (4*C*M+3244032+2359296*Cy)*(τn/τ)*η^2*E+C*τn*η^4*(∑i:Fin 4,A i):=by
    apply (mul_le_mul_of_nonneg_left hSum (div_pos hτn hd).le).trans_eq
    dsimp only [pairCap]
    field_simp [hd.ne',hτ.ne']
    ring
  refine ⟨hMain,?_⟩
  have hAbs:0≤Cabs:=by
    dsimp only [Cabs,HierarchyCentroidAverage.hessianConstant]
    positivity
  exact (add_le_add hMain (mul_le_mul_of_nonneg_left hP (by positivity))).trans_eq (by ring)

/-- OUTPUT only: closed regularity of the retained physical-zero parameter paths. -/
def ClosedParameterData (q L T:ℝ) (n:ℕ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Fin (n+1)→Fin 2→ℝ→ℝ):Prop:=
  ∀j:Fin (n+1),
    let P:=fun h=>actualParameters q L (μ h) j (Φ j h)
    (∀h,AbsolutelyContinuousOnInterval (P h) 0 T ∧ ContinuousOn (P h) (Icc (0:ℝ) T)) ∧
    AbsolutelyContinuousOnInterval (fun t=>P 1 t-P 0 t) 0 T ∧
    ContinuousOn (fun t=>P 1 t-P 0 t) (Icc (0:ℝ) T) ∧
    AbsolutelyContinuousOnInterval (fun t=>‖P 1 t-P 0 t‖) 0 T ∧
    ContinuousOn (fun t=>‖P 1 t-P 0 t‖) (Icc (0:ℝ) T)

/-- OUTPUT only: all three actual common-field coarse projected rows. -/
def CommonProjectionData (Csh Cph q L T κ Λ τStar Cy:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀j:Fin n,∀t∈Icc (0:ℝ) T,(∀k:Fin n,t/Scales.tau q L k≤τStar)→
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let τn:=Scales.tau q L n
    let A:=τn*Scales.h L^Scales.beta q
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
    let b:=fun h k i=>center (μ h k i t)
    let c:=fun h k=>HierarchyAlignedPositions.center b h k
    let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h j
    let K:Finset (Fin n):=Finset.univ.filter (fun k:Fin n=>(k:ℕ)≠(j:ℕ))
    let U:=fun h x=>∑k∈K,HierarchyVelocitySplitting.configuration q L ε (fun k i=>μ h k i t) k x
    let F:=fun h z=>(τ/d) • (U h (c h j+d • z)-U h (c h j))
    ‖(τn/τ) • (SourceShapeProjection.projected (p 1) (F 1)-
      SourceShapeProjection.projected (p 0) (F 0))‖≤Csh*(32+135168*(6+4*Cy))*A*E ∧
    |(τn/τ) • (SourcePhaseProjection.projected (p 1) (F 1)-
      SourcePhaseProjection.projected (p 0) (F 0))|≤Cph*(32+135168*(6+4*Cy))*A*E ∧
    ‖(τn/τ) • (SourceOffsetProjection.projected (Y 1) (F 1)-
      SourceOffsetProjection.projected (Y 0) (F 0))‖≤(64*Cy+540672*(6+4*Cy))*A*E

/-- OUTPUT only: the actual coarse A/U/V patch payment, with full gradient retained. -/
def CoarseShapePatchData (q L T κ Λ R M C τStar Cy Caction:ℝ)
    (N:Fin 2→ℕ) (ε:Fin 4→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀j:Fin n,∀t∈Icc (0:ℝ) T,(∀k:Fin n,t/Scales.tau q L k≤τStar)→
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let τn:=Scales.tau q L n
    let η:=Scales.eta q L j
    let b:=fun h i u=>center (μ h j i u)
    let Γ:=fun l=>Scales.Gamma q L j*ε l
    let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun k l=>μ h k l u)
    let remote:=fun h u=>HierarchyExteriorFiniteGradient.field q L (N h) j ε (fun k l=>μ h k l u)
    let point:=fun h i u=>∑l∈Finset.univ.erase i,(Γ l) • kernel (b h i u-b h l u)
    let r:=fun h i u=>(∫x:Plane,μ h j i u x • Vp h i u x)-
      (remote h u (b h i u)+point h i u)
    let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i) t
    let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
    let eObs:=fun h:Fin 2=>fun i:Fin 4=>(τn/d) • r h i t
    let P:=fun h=>SourceShapePatchComparison.action (p h) (eObs h)
    ‖P 1-P 0‖≤Caction*((4*C*M+3244032+2359296*Cy+Cabs)*(τn/τ)*η^2*E+
      C*τn*η^4*(∑i:Fin 4,A i))

private theorem coarse_patch_payment {q L T κ Λ R M C τStar Cy Cphase Ccompare Caction:ℝ}
    {n:ℕ} (hCy:0≤Cy) (hM:0≤M) (hC:0≤C) (hAction:1≤Caction)
    (N:Fin 2→ℕ) (ε:Fin 4→ℝ) (hε:∀l,|ε l|=1)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hPatch:∀j:Fin n,GlobalShapePatchData q L T κ Λ R M C (1/2) τStar Caction N ε μ j (G j))
    (hBox:∀t∈Icc (0:ℝ) T,∀h (j:Fin n),
      (actualParameters q L (μ h) j (Φ j.castSucc h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ j.castSucc h) t).2.2‖≤1/16)
    (hChart:∀t∈Icc (0:ℝ) T,∀h (j:Fin n),CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
        inverseTuple (actualParameters q L (μ h) j (Φ j.castSucc h) t)):
    CoarseShapePatchData q L T κ Λ R M C τStar Cy Caction N ε μ n Φ G:=by
  intro j t ht hClock
  dsimp only
  let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
  have hProjection:=(hPatch j t ht (hClock j)).2.2 p
    (fun h=>(hBox t ht h j).1) (fun h=>(hBox t ht h j).2)
    (fun h=>hChart t ht h j) (Scales.tau q L n) (Scales.tau_pos q L n)
  have hScalar:=(coarse_l384_payment (R:=R) hCy hM hC N ε hε μ Φ G hActual j t ht hClock).2
  have hEll:(1/2:ℝ)*Scales.d q L j/2=Scales.d q L j/4:=by ring
  have hh:=hProjection.2.2.2
  simp only [hEll] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hScalar (zero_le_one.trans hAction))

def SelectedCommonProjectionsCapability (Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ) (N:ℕ)
    (p:Parameters q L B N) (u:ℝ→VortexState) {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64))→
    ∃Φ:Fin ((n:ℕ)+1)→Fin 2→ℝ→ℝ,
      (∀j:Fin ((n:ℕ)+1),GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ (Φ j)) ∧
      (∀j:Fin ((n:ℕ)+1),∀tin S:ℝ,∀Ψ:Fin 2→ℝ→ℝ,
        GivenCoefficientPairData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ Ψ→
        ∀h t,0≤t→t≤T→t≤tin+Scales.tau q L j*S→Φ j h t=Ψ h t) ∧
      (∀t∈Icc (0:ℝ) T,∀h (j:Fin ((n:ℕ)+1)),
        (∀i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
          Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
          center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
        (actualParameters q L (μ h) j (Φ j h) t).1∈smallSaddleBox ∧
        ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖≤1/16 ∧
        CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
          FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t)) ∧
      ∃G:Fin (n:ℕ)→Fin 4→Fin 2→ℝ→Space ℤ,
        GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower Ccompare (by norm_num)
          (fun _=>N) strength Ω μ n G ∧
        ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
        coordinateMaximum q L (1/4) Λ μ n Φ G 0=0 ∧
        ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G ∧
        GraphSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        GraphMaximumSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        AllPrefixLowerFieldData q L T (1/4) Λ τStar strength μ n G ∧
        CoordinateCommonReceiverData q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        ActualParameterJetsData q L T n N Ω μ Φ ∧
        ClosedParameterData q L T n μ Φ ∧
        CommonProjectionData Csh Cph q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        (∀j:Fin (n:ℕ),GlobalShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph (1/2) τStar Caction (fun _=>N) strength μ j (G j)) ∧
        CoarseShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Caction (fun _=>N) strength μ n Φ G


private theorem strengthen {Csh Cph Caction q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ Cshape:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hap:0<ap) (hCy:1≤Cy) (hCgraph:1≤Cgraph) (hAction:1≤Caction)
    (hSh:CommonShapeProjectionCapability Csh) (hPh:CommonPhaseProjectionCapability Cph)
    (hGlobal:GlobalShapePatchCapability Caction)
    (hOld:SelectedCommonLowerJetsCapability Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedCommonProjectionsCapability Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  classical
  dsimp only [SelectedCommonProjectionsCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  apply (hOld ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  have hBoxAll (h:Fin 2) (j:ℕ) (hj:j≤n) (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))∈
        SourceQuietChartClosure.sourceBox:=by
    let k:Fin ((n:ℕ)+1):=⟨j,Nat.lt_succ_of_le hj⟩
    have hp:=(hΦ.2.2.1 t ht h k).2
    exact ⟨actualParameters q L (μ h) j (Φ k h) t,hp.1,hp.2.1,hp.2.2⟩
  have hClosed:ClosedParameterData q L T n μ Φ:=by
    intro j
    exact pair_closed hT.le (fun h=>(hΦ.1 j).1 h)
      (fun h=>hBoxAll h j (Nat.le_of_lt_succ j.isLt))
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  apply hΦ.2.2.2.imp
  intro G hG
  have hFields:=hG.2.2.2.2.2.2.2.1
  have hActual:=hG.2.1
  have hBoxes (t:ℝ) (ht:t∈Icc (0:ℝ) T) (h:Fin 2) (j:Fin n):
      (actualParameters q L (μ h) j (Φ j.castSucc h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ j.castSucc h) t).2.2‖≤1/16:=
    ⟨(hΦ.2.2.1 t ht h j.castSucc).2.1,(hΦ.2.2.1 t ht h j.castSucc).2.2.1⟩
  have hProjection:CommonProjectionData Csh Cph q L T (1/4) Λ τStar Cy strength μ n Φ G:=by
    intro j t ht hClock
    dsimp only
    have hj:(j:ℕ)≤n:=Nat.le_of_lt j.isLt
    let jf:Fin ((n:ℕ)+1):=⟨j,Nat.lt_succ_of_le hj⟩
    have he:jf=j.castSucc:=Fin.ext rfl
    have hShape:=hSh strength μ Φ G hFields hActual j hj t ht hClock
      (fun h=>(hBoxes t ht h j).1) (fun h=>(hBoxes t ht h j).2)
    have hPhase:=hPh strength μ Φ G hFields hActual j hj t ht hClock
      (fun h=>(hBoxes t ht h j).1) (fun h=>(hBoxes t ht h j).2)
    have hS:=(hShape.2.2.2.2.2 j.isLt)
    have hP:=(hPhase.2.2.2.2.2 j.isLt)
    refine ⟨?_,?_,offset_projection_payment (zero_le_one.trans hCy) strength μ Φ G hActual
      hFields hBoxes j t ht hClock⟩
    · rw [←he]
      simpa only [SourceShapeProjection.projected_smul,smul_sub] using hS
    · rw [←he]
      simpa only [projected_smul,smul_sub] using hP
  have hPatchAll (j:Fin (n:ℕ)):=hGlobal (fun _=>N) strength μ (G j)
    (hG.1.1.1.2.2.2.2.2.1 j) (hG.1.1.1.2.2.2.2.2.2.1 j)
  have hM:0≤7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+
      (1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)):=by positivity
  have hCoarse:=coarse_patch_payment (zero_le_one.trans hCy) hM (zero_le_one.trans hCgraph)
    hAction (fun _=>N) strength (fun i=>by fin_cases i <;> norm_num [strength]) μ Φ G hActual
    hPatchAll hBoxes (fun t ht h j=>(hΦ.2.2.1 t ht h j.castSucc).2.2.2)
  exact ⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2.1,
    hG.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2,hClosed,hProjection,hPatchAll,hCoarse⟩

private theorem forget {Csh Cph Caction q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ Cshape:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hNew:SelectedCommonProjectionsCapability Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedCommonLowerJetsCapability Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  dsimp only [SelectedCommonLowerJetsCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  apply (hNew ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  exact hΦ.2.2.2.imp (fun G hG=>⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2.1,hG.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.1⟩)

theorem exists_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃Csh:ℝ,0<Csh ∧ ∃Cph:ℝ,0<Cph ∧ ∃Caction:ℝ,1≤Caction ∧
    ∃CbStable:ℝ,1≤CbStable ∧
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
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      QuietStableData q L Cvar CbStable N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedLowerGraphMaximumCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPrefixLowerFieldCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonLowerJetsCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonProjectionsCapability Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT :=by
  obtain ⟨Csh,hCsh,hSh⟩:=exists_common_shape_projection
  obtain ⟨Cph,hCph,hPh⟩:=exists_common_phase_projection
  obtain ⟨Caction,hCaction,hGlobal⟩:=exists_global_shape_patch
  refine ⟨Csh,hCsh,Cph,hCph,Caction,hCaction,?_⟩
  apply (HierarchyQuietSelectedCommonLowerJetsC1.exists_constants
    hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase).imp
  intro CbStable h0
  refine ⟨h0.1,?_⟩
  apply h0.2.imp
  intro CshapePatch h1
  refine ⟨h1.1,?_⟩
  apply h1.2.imp
  intro Cshape h2
  refine ⟨h2.1,?_⟩
  apply h2.2.imp
  intro Cy h3
  refine ⟨h3.1,?_⟩
  apply h3.2.imp
  intro CphaseLower h4
  refine ⟨h4.1,h4.2.1,?_⟩
  apply h4.2.2.imp
  intro Cproj h5
  refine ⟨h5.1,?_⟩
  apply h5.2.imp
  intro Cp h6
  refine ⟨h6.1,?_⟩
  apply h6.2.imp
  intro Cchart h7
  refine ⟨h7.1,?_⟩
  apply h7.2.imp
  intro Cpatch h8
  refine ⟨h8.1,?_⟩
  apply h8.2.imp
  intro ηGraph h9
  refine ⟨h9.1,?_⟩
  apply h9.2.imp
  intro τStar h10
  refine ⟨h10.1,?_⟩
  apply h10.2.imp
  intro Λ h11
  refine ⟨h11.1,?_⟩
  apply h11.2.imp
  intro Cgraph h12
  refine ⟨h12.1,?_⟩
  apply h12.2.imp
  intro J h13
  refine ⟨h13.1,h13.2.1,?_⟩
  apply h13.2.2.imp
  intro Cupper h14
  refine ⟨h14.1,?_⟩
  apply h14.2.imp
  intro Cupperproj h15
  refine ⟨h15.1,?_⟩
  apply h15.2.imp
  intro Cscaled h16
  refine ⟨h16.1,?_⟩
  apply h16.2.imp
  intro Cquad h17
  refine ⟨h17.1,?_⟩
  apply h17.2.imp
  intro Clinear h18
  refine ⟨h18.1,?_⟩
  apply h18.2.imp
  intro Cres h19
  refine ⟨h19.1,?_⟩
  apply h19.2.imp
  intro Cphase h20
  refine ⟨h20.1,?_⟩
  apply h20.2.imp
  intro sEnt h21
  refine ⟨h21.1,?_⟩
  apply h21.2.imp
  intro ηQuiet h22
  refine ⟨h22.1,h22.2.1,?_⟩
  apply h22.2.2.imp
  intro Cquiet h23
  refine ⟨h23.1,h23.2.1,h23.2.2.1,?_⟩
  apply h23.2.2.2.imp
  intro Rpair h24
  refine ⟨h24.1,h24.2.1,h24.2.2.1,?_⟩
  apply h24.2.2.2.imp
  intro δPair h25
  refine ⟨h25.1,h25.2.1,?_⟩
  apply h25.2.2.imp
  intro ηPair h26
  refine ⟨h26.1,h26.2.1,h26.2.2.1,?_⟩
  apply h26.2.2.2.imp
  intro Cpair h27
  refine ⟨h27.1,?_⟩
  apply h27.2.imp
  intro K h28
  refine ⟨h28.1,?_⟩
  apply h28.2.imp
  intro a h29
  refine ⟨h29.1,?_⟩
  apply h29.2.imp
  intro u h30
  apply h30.imp
  intro C₀ h31
  refine ⟨h31.1,h31.2.1,?_⟩
  apply h31.2.2.imp
  intro Cstar h32
  refine ⟨h32.1,?_⟩
  apply h32.2.imp
  intro Ltop h33
  refine ⟨h33.1,h33.2.1,h33.2.2.1,?_⟩
  apply h33.2.2.2.imp
  intro Cr h34
  refine ⟨h34.1,?_⟩
  apply h34.2.imp
  intro Ccoef h35
  refine ⟨h35.1,?_⟩
  intro Lrequest
  apply (h35.2 Lrequest).imp
  intro L hLData
  have hNumeric:=hLData.2.1
  have hFamilies:=hLData.2.2.2.2.2.2.2.2.2
  refine ⟨hLData.1,hNumeric,hLData.2.2.1,hLData.2.2.2.1,hLData.2.2.2.2.1,
    hLData.2.2.2.2.2.1,hLData.2.2.2.2.2.2.1,hLData.2.2.2.2.2.2.2.1,
    hLData.2.2.2.2.2.2.2.2.1,?_⟩
  intro N
  apply (hFamilies N).imp
  intro eQ hQ
  apply hQ.imp
  intro pquiet hQData
  have hQuiet:=hQData.1
  refine ⟨hQuiet,?_⟩
  apply hQData.2.imp
  intro eT hFam
  have hTop:=hFam.1
  have hLower:=hFam.2.1
  have hInitial:=hFam.2.2.1
  have hAdjacent:=hFam.2.2.2.1
  have hAlignment:=hFam.2.2.2.2.1
  have hComparison:=hFam.2.2.2.2.2.1
  have hPhase:=hFam.2.2.2.2.2.2.1
  have hResidual:=hFam.2.2.2.2.2.2.2.1
  have hRelative:=hFam.2.2.2.2.2.2.2.2.1
  have hGrowth:=hFam.2.2.2.2.2.2.2.2.2.1
  have hScaled:=hFam.2.2.2.2.2.2.2.2.2.2.1
  have hNeutral:=hFam.2.2.2.2.2.2.2.2.2.2.2.1
  have hUpper:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBudget:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPatch:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPaths:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCurrent:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoordinate:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLowerShape:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGraphSlope:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCurrentPatch:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQuietStable:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGraphMaximum:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPrefix:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCommon:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNew:=strengthen hap h3.1 h12.1 hCaction hSh hPh hGlobal hCommon
  exact ⟨hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,hResidual,hRelative,hGrowth,
    hScaled,hNeutral,hUpper,hBudget,hPatch,hPaths,hCurrent,hCoordinate,hLowerShape,hGraphSlope,
    hCurrentPatch,hQuietStable,hGraphMaximum,hPrefix,forget hNew,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedCommonProjectionsC1

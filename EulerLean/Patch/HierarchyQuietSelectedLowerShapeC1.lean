import EulerLean.Patch.HierarchyQuietSelectedLowerCoordinateC1
import EulerLean.Vortex.SourceShapeProjection

/-! Same selected histories and graphs: angle-free actual lower A/U/V comparison.
The literal weighted budget is retained before its coordinate-maximum payment.
Original physical-zero ages and per-observer graph quantifiers are unchanged. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedLowerShapeC1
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

/-- OUTPUT only: genuine moments and frozen-mean normalization before the
angle-free three-coordinate lower-field comparison at THESE Phi and G. -/
def ActualLowerShapeData (q L T κ Λ τStar Cy Cshape:ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀t∈Icc (0:ℝ) T,(∀j:Fin n,t/Scales.tau q L j≤τStar)→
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
    (∀h i,Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h n i t) x • x) volume ∧
      center (density d 1 (μ h n i t))=d⁻¹ • b h n i) ∧
    (∀h,m h=d⁻¹ • c h n) ∧
    time 0 τ (t/τ)=t ∧
    (∀h,F h=HierarchyNormalizedRemoteSplit.centered 0 τ d
      (HierarchyNormalizedRemoteSplit.lower q L n strength (μ h)) (t/τ) (m h)) ∧
    ‖SourceShapeProjection.projected (p 1) (F 1)-SourceShapeProjection.projected (p 0) (F 0)‖≤
      Cshape*(32*A*‖p 1-p 0‖+B) ∧
    ‖SourceShapeProjection.projected (p 1) (F 1)-SourceShapeProjection.projected (p 0) (F 0)‖≤
      Cshape*(32*A*‖p 1-p 0‖+135168*A*(5+4*Cy)*E) ∧
    ‖SourceShapeProjection.projected (p 1) (F 1)-SourceShapeProjection.projected (p 0) (F 0)‖≤
      Cshape*(32+135168*(5+4*Cy))*A*(‖p 1-p 0‖+E)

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


/-- OUTPUT only: the ENTIRE old selected query and the new row share THESE Phi/G. -/
def SelectedLowerShapeCapability (Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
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
        ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G

private theorem strengthen {q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ Cshape:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hCshape:0<Cshape) (hCy:1≤Cy)
    (hBound:∀(p q:FullChartSmooth.Parameters)(H K:Plane→Plane)(M D:ℝ),
      p.1∈smallSaddleBox→q.1∈smallSaddleBox→‖p.2.2‖≤1/16→‖q.2.2‖≤1/16→
      (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ H x)→
      (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ H x‖≤M)→
      (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (H-K) x)→
      (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (H-K) x‖≤D)→
      ‖SourceShapeProjection.projected p H-SourceShapeProjection.projected q K‖≤Cshape*(M*‖p-q‖+D))
    (hOld:SelectedLowerCoordinateCapability q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedLowerShapeCapability Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  dsimp only [SelectedLowerShapeCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  apply (hOld ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  apply hΦ.2.2.2.imp
  intro G hG
  refine ⟨hG.1,hG.2.1,hG.2.2,?_⟩
  apply actual_shape hCshape hCy hBound hG.1 hG.2.1
  intro t ht h j
  exact ⟨(hΦ.2.2.1 t ht h j).2.1,(hΦ.2.2.1 t ht h j).2.2.1⟩

private theorem forget {q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ Cshape:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hNew:SelectedLowerShapeCapability Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedLowerCoordinateCapability q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  dsimp only [SelectedLowerCoordinateCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  apply (hNew ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  exact hΦ.2.2.2.imp (fun G hG=>⟨hG.1,hG.2.1,hG.2.2.1⟩)

theorem exists_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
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
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT :=by
  obtain ⟨Cshape,hCshape,hBound⟩:=SourceShapeProjection.exists_bound
  refine ⟨Cshape,hCshape,?_⟩
  obtain ⟨Cy,hCy,CphaseLower,hCphaseLower,hCompare,Cproj,hCproj,Cp,hCp,Cchart,hCchart,Cpatch,hCpatch,
    ηGraph,hηGraph,τStar,hτStar,Λ,hΛ,Cgraph,hCgraph,J,hJ,hTime,
    Cupper,hCupper,Cupperproj,hCupperproj,Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,
    Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,hPatchPos,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,hChooser⟩:=HierarchyQuietSelectedLowerCoordinateC1.exists_constants
      hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨Cy,hCy,CphaseLower,hCphaseLower,hCompare,Cproj,hCproj,Cp,hCp,Cchart,hCchart,Cpatch,hCpatch,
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
    hResidual,hRelative,hGrowth,hScaled,hNeutral,hUpper,hBudget,hPatch,hPaths,hCurrent,hCoordinate⟩:=hFamilies N
  have hNew:=strengthen hCshape hCy hBound hCoordinate
  exact ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,hScaled,hNeutral,hUpper,hBudget,hPatch,hPaths,hCurrent,forget hNew,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedLowerShapeC1

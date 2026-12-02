import EulerLean.Patch.BootstrapCoarserPhysicalSlope

/-!
# Projected comparison terms in the coarser parameter estimate

Source pp. 47–52. Combine the three actual exterior sources and the
translated finite-patch error for a retained boundary graph at positive
physical time. Both the derivative norm and its right slope use the same
observer clock and the same physical tail moments.
-/
set_option autoImplicit false
noncomputable section

namespace EulerLean.Patch.BootstrapCoarserParameterProjection
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex FullChartSmooth ConfigurationField
open CanonicalSpatialRescaling SourceNormalizationJetsC1 TransportMoment ClusterCorrectedTransport
open HierarchyAlignedPositions HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyMatchedLowerPointRemainderC1 WeightedWienerSpace CircularMultiplier
open scoped ENNReal Topology

open SelectedFullyPaidCoarseSlopeHelper
open private SelectedNthMeanBallGradientHelper.NthProjectionCapability SelectedNthMeanBallGradientHelper.nth_given_static
  SelectedUpperMeanBallGradientHelper.upper_projections_at
  SelectedNthMeanBallGradientHelper.parameters_le_maximum
  SelectedFullyPaidCoarseSlopeHelper.common_group_at
  SelectedFullyPaidCoarseSlopeHelper.patch_group_at
  SelectedFullyPaidCoarseSlopeHelper.sum_payments_scalar_identity from EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1

theorem at_time
    {Cs Cp Cc:ℝ} (hCs:0<Cs) (hCp:0<Cp) (hCc:1≤Cc)
    (hStaticNth:SelectedNthMeanBallGradientHelper.NthStaticBounds Cs Cp Cc)
    {q L δ T t tinObs sObs Clinear Ccentral CqShape CqPhase:ℝ}
    (hStatic:CoarseFullRhsNormCapability Ccentral CqShape CqPhase)
    (hCcentral:0≤Ccentral) (hClinear:0≤Clinear) (hCqShape:0≤CqShape) (hCqPhase:0≤CqPhase)
    {κ Λ R M C τStar Cy CphaseLower Ccompare Csh Cph Caction Cpatch:ℝ}
    (hCy:0≤Cy) (hM:0≤M) (hC:0≤C)
    (hq:3≤q) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:0<δ) (hδmax:δ≤1/64) {n N:ℕ} (j:Fin n) (hnN:n≤N)
    {H:Fin 2→ℝ} (Ω:Fin 2→ℝ→Plane→ℝ) {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h) (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h m,m≤N→∀i,Flow.ExactTransportOn (H h) (μ h m i) (μ₀ h m i) (X h))
    (h1:∀h m,m≤N→∀i,MemLp (μ₀ h m i) 1 volume)
    (hTop:∀h m,m≤N→∀i,MemLp (μ₀ h m i) ⊤ volume)
    (hpos:∀h m,m≤N→∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ h m i y)
    (hmass:∀h m,m≤N→∀i,(∫y:Plane,μ₀ h m i y)=1)
    (ht:t∈Ioo (0:ℝ) T) (htH:∀h,t∈Icc (0:ℝ) (H h))
    (hObs:time tinObs (Scales.tau q L n) sObs=t) (Z:Fin 2→Plane)
    (hcarrier:∀h m,m≤N→∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ h m i t y=0)
    (hBall:2*Scales.d q L j≤δ*Scales.R L j)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hLinear:∀p∈smallSaddleBox,∀z∈smallSaddleBox,
      |SourcePhaseRateDifference.coefficientA p z|+|SourcePhaseRateDifference.coefficientU p z|+
      |SourcePhaseRateDifference.coefficientV p z|≤Clinear)
    (hFull:ObservedFullData q L t tinObs sObs j n N Ω μ (Φ j.castSucc))
    (hParam:∀h,(actualParameters q L (μ h) j (Φ j.castSucc h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ j.castSucc h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
        inverseTuple (actualParameters q L (μ h) j (Φ j.castSucc h) t))
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy CphaseLower Ccompare μ n Φ G)
    (hCommon:CommonProjectionData Csh Cph q L T κ Λ τStar Cy strength μ n Φ G)
    (hShapePatch:CoarseShapePatchData q L T κ Λ R M C τStar Cy Caction (fun _=>N) strength μ n Φ G)
    (hPhasePatch:CoarsePhasePatchData q L T κ Λ R M C τStar Cy Cpatch (fun _=>N) strength μ n Φ G)
    (hPoint:PointRemainderData q L T κ Λ R M C (1/2) τStar (fun _=>N) strength μ j (G j))
    (hClock:∀k:Fin n,t/Scales.tau q L k≤τStar):
    (let path:=fun h z=>actualParameters q L (μ h) j (Φ j.castSucc h) (time tinObs (Scales.tau q L n) z)
      let paid:=paidBudget q L κ Λ t R M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear n N j μ Φ G
      ‖deriv (fun z=>path 1 z-path 0 z) sObs‖≤paid ∧ ∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,
        (‖path 1 (sObs+h)-path 0 (sObs+h)‖-‖path 1 sObs-path 0 sObs‖)/h<paid+ε):=by
  dsimp only
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let τn:=Scales.tau q L n
  let rho:=τn/τ
  let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
  let b:=fun h k i=>center (μ h k i t)
  let cp:=fun h=>SourceRigidResidual.mean (b h j)
  let y:=fun h i=>center (density d 1 (μ h j i t))
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let yc:=fun h i=>y h i-m h
  let Yn:=fun h=>normalizedPosition q L b h j
  let A:=τn*Scales.h L^Scales.beta q
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let K:=Ccentral+3*Clinear+(33/256)*(CqShape+CqPhase)
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let V:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let Uc:=fun h=>HierarchyCommonObserverRemoteSplit.commonLower q L n j strength (μ h) t
  let Un:=fun h=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) n
  let Uu:=fun h=>HierarchyNormalizedRemoteSplit.upper q L N n strength (μ h) t
  let F:=fun U:Fin 2→Plane→Plane=>fun h z=>(τn/d) • (U h (cp h+d • z)-U h (cp h))
  let group:=fun U:Fin 2→Plane→Plane=>
    ‖SourceShapeProjection.projected (p 1) (U 1)-SourceShapeProjection.projected (p 0) (U 0)‖+
    |SourcePhaseProjection.projected (p 1) (U 1)-SourcePhaseProjection.projected (p 0) (U 0)|+
    ‖SourceOffsetProjection.projected (yc 1) (U 1)-SourceOffsetProjection.projected (yc 0) (U 0)‖
  let bp:=fun h i u=>center (μ h j i u)
  let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L N j i strength (fun k l=>μ h k l u)
  let remote:=fun h u=>HierarchyExteriorFiniteGradient.field q L N j strength (fun k l=>μ h k l u)
  let point:=fun h i u=>∑l∈Finset.univ.erase i,(Scales.Gamma q L j*strength l) • kernel (bp h i u-bp h l u)
  let r:=fun h i=>(∫x:Plane,μ h j i t x • Vp h i t x)-(remote h t (bp h i t)+point h i t)
  let eObs:=fun h i=>(τn/d) • r h i
  let patch:=‖HierarchySourceShapeResidualC1.patch (p 1) (eObs 1)-HierarchySourceShapeResidualC1.patch (p 0) (eObs 0)‖+
    |HierarchySourcePhaseResidualC1.patch (p 1) (eObs 1)-HierarchySourcePhaseResidualC1.patch (p 0) (eObs 0)|+
    ‖SourceOffsetProjection.Loff (eObs 1-eObs 0)‖
  let Ai:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i) (bp 0 i) (bp 1 i) t
  let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
  let cost:=(4*C*M+3244032+2359296*Cy+Cabs)*rho*(Scales.eta q L j)^2*E+
    C*τn*(Scales.eta q L j)^4*(∑i:Fin 4,Ai i)
  let ω:=fun h k=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L k*strength i) (fun i=>μ h k i t)
  let I:=fun h k=>∫w:Plane,ω h k w • w
  let B:=fun h k=>‖GeneralPairs.d₁ (b h k)‖*(‖GeneralPairs.m₁ (b h k)-SourceRigidResidual.mean (b h k)‖+‖GeneralPairs.d₁ (b h k)‖)+
    ‖GeneralPairs.d₂ (b h k)‖*(‖GeneralPairs.m₂ (b h k)-SourceRigidResidual.mean (b h k)‖+‖GeneralPairs.d₂ (b h k)‖)+
    ∑i:Fin 4,variance (μ h k i t)
  let J:=Finset.Ico (n+1) (N+1)
  let tail:=fun h=>16*(τn/(Scales.R L n)^3)*(∑k∈J,‖I h k‖)+
    96*(τn/(Scales.R L n)^4)*(∑k∈J,Scales.Gamma q L k*B h k)
  let Bphys:=rho*K*‖p 1-p 0‖+group (F Uc)+group (F Un)+group (F Uu)+patch
  have hNthCap:SelectedNthMeanBallGradientHelper.NthProjectionCapability Cs Cp Cc:=
    SelectedNthMeanBallGradientHelper.nth_given_static hCs hCp hCc hStaticNth
  have hNth:=hNthCap (κ:=κ) (Λ:=Λ) hq hL hScale hδ hδmax j (fun _=>hnN) hflow μ μ₀ htr h1 hTop hpos hmass
    t htH Z hcarrier hBall Φ G hParam
  have hUpper:=SelectedUpperMeanBallGradientHelper.upper_projections_at (κ:=κ) (Λ:=Λ) hCs.le hCp.le (zero_le_one.trans hCc)
    hStaticNth hq hL hScale hδ.le hδmax j (fun _=>hnN) hflow μ μ₀ htr h1 hTop hpos hmass
    t htH Z hcarrier hBall Φ G hParam
  have hBase:=BootstrapCoarserPhysicalSlope.at_time hStatic j Ω μ ht hObs (Φ j.castSucc)
    (fun mode i=>(hUpper.1 mode i).1) hLinear hFull hParam (G j) (hClock j) hPoint
  have hMom:=hUpper.1
  have hMean:=hUpper.2.1
  have hY (h:Fin 2):yc h=Yn h:=by
    funext i
    change center (density d 1 (μ h j i t))-m h=d⁻¹ • (b h j i-cp h)
    have hi:center (density d 1 (μ h j i t))=d⁻¹ • b h j i:=(hMom h i).2.2
    have hm:m h=d⁻¹ • cp h:=hMean h
    rw [hi,hm,smul_sub]
  have hP:‖p 1-p 0‖≤E:=SelectedNthMeanBallGradientHelper.parameters_le_maximum μ Φ G t j
  have hK:0≤K:=by dsimp only [K];positivity
  have hRho:0≤rho:=div_nonneg (Scales.tau_pos q L n).le (Scales.tau_pos q L j).le
  have hInternal:rho*K*‖p 1-p 0‖≤rho*K*E:=
    mul_le_mul_of_nonneg_left hP (mul_nonneg hRho hK)
  have hCommonPaid:group (F Uc)≤
      ((Csh+Cph)*(32+135168*(6+4*Cy))+64*Cy+540672*(6+4*Cy))*A*E:=by
    have hh:=SelectedFullyPaidCoarseSlopeHelper.common_group_at μ Φ G hCommon j t ⟨ht.1.le,ht.2.le⟩ hClock
    dsimp only [group]
    rw [hY 1,hY 0]
    exact hh
  have hNthPaid:group (F Un)≤(320*(Cs+Cp)+128*Cc+1024)*A*E+
      (16*(Cs+Cp)+64)*Scales.positionRatio q L n^3*Q+
      (1408*(Cs+Cp)+5632)*(Scales.eta q L n)^2*V:=by
    exact (add_le_add (add_le_add hNth.2.2.2.2.2.2.1 hNth.2.2.2.2.2.2.2.1)
      hNth.2.2.2.2.2.2.2.2).trans_eq (by ring)
  have hUpperPaid:group (F Uu)≤64*(Cs+Cp+2*Cc)*A*E+(Cs+Cp+4)*(tail 0+tail 1):=
    hUpper.2.2.2.2.2.2.2.2.2
  have hPatchPaid:patch≤(Caction+Cpatch+2)*cost:=SelectedFullyPaidCoarseSlopeHelper.patch_group_at hCy hM hC μ Φ G hActual
    hShapePatch hPhasePatch j hPoint t ⟨ht.1.le,ht.2.le⟩ hClock
  have hPay:Bphys≤paidBudget q L κ Λ t R M C Cy Csh Cph Caction Cpatch Cs Cp Cc
      Ccentral CqShape CqPhase Clinear n N j μ Φ G:=by
    exact (add_le_add (add_le_add (add_le_add (add_le_add hInternal hCommonPaid) hNthPaid) hUpperPaid)
      hPatchPaid).trans_eq (SelectedFullyPaidCoarseSlopeHelper.sum_payments_scalar_identity (rho*K*E)
        ((Csh+Cph)*(32+135168*(6+4*Cy))+64*Cy+540672*(6+4*Cy))
        (320*(Cs+Cp)+128*Cc+1024) (64*(Cs+Cp+2*Cc)) A E
        ((16*(Cs+Cp)+64)*Scales.positionRatio q L n^3*Q)
        ((1408*(Cs+Cp)+5632)*(Scales.eta q L n)^2*V)
        ((Cs+Cp+4)*(tail 0+tail 1)) ((Caction+Cpatch+2)*cost))
  -- The retained native packet identifies its actual parameters and normalized positions.
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h j)
  let yn:=fun h i=>centers (ν h) i (t/τ)
  let γ:=fun h=>CenteredChart.axesCLM (yn h)
  let pn:Fin 2→Parameters:=fun h=>
    ((Intrinsic.A (γ h).1.1 (γ h).1.2,ActualSaddle.U (γ h).1.1 (γ h).1.2,
      ActualSaddle.V (γ h).1.1 (γ h).1.2),(Φ j.castSucc h (time 0 τ (t/τ)),(γ h).2))
  let ycn:=fun h i=>yn h i-Vortex.centroid (yn h 0) (yn h 1) (yn h 2) (yn h 3)
  have hTime:time 0 τ (t/τ)=t:=by rw [time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L j).ne']
  have hpn (h:Fin 2):pn h=p h:=by
    dsimp only [pn,γ,yn,ν,p,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,actualParameters]
    rw [hTime]
  have hyn (h:Fin 2):ycn h=yc h:=by
    funext i
    dsimp only [ycn,yn,ν,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers]
    rw [hTime]
  let BnativePhysical:=rho*K*‖p 1-p 0‖+
    (‖SourceShapeProjection.projected (pn 1) (F Uc 1)-SourceShapeProjection.projected (pn 0) (F Uc 0)‖+
      |SourcePhaseProjection.projected (pn 1) (F Uc 1)-SourcePhaseProjection.projected (pn 0) (F Uc 0)|+
      ‖SourceOffsetProjection.projected (ycn 1) (F Uc 1)-SourceOffsetProjection.projected (ycn 0) (F Uc 0)‖)+
    (‖SourceShapeProjection.projected (pn 1) (F Un 1)-SourceShapeProjection.projected (pn 0) (F Un 0)‖+
      |SourcePhaseProjection.projected (pn 1) (F Un 1)-SourcePhaseProjection.projected (pn 0) (F Un 0)|+
      ‖SourceOffsetProjection.projected (ycn 1) (F Un 1)-SourceOffsetProjection.projected (ycn 0) (F Un 0)‖)+
    (‖SourceShapeProjection.projected (pn 1) (F Uu 1)-SourceShapeProjection.projected (pn 0) (F Uu 0)‖+
      |SourcePhaseProjection.projected (pn 1) (F Uu 1)-SourcePhaseProjection.projected (pn 0) (F Uu 0)|+
      ‖SourceOffsetProjection.projected (ycn 1) (F Uu 1)-SourceOffsetProjection.projected (ycn 0) (F Uu 0)‖)+
    (‖HierarchySourceShapeResidualC1.patch (pn 1) (eObs 1)-HierarchySourceShapeResidualC1.patch (pn 0) (eObs 0)‖+
      |HierarchySourcePhaseResidualC1.patch (pn 1) (eObs 1)-HierarchySourcePhaseResidualC1.patch (pn 0) (eObs 0)|+
      ‖SourceOffsetProjection.Loff (eObs 1-eObs 0)‖)
  have hBudget:BnativePhysical=Bphys:=by dsimp only [BnativePhysical];rw [hpn 1,hpn 0,hyn 1,hyn 0]
  let path:=fun h z=>actualParameters q L (μ h) j (Φ j.castSucc h) (time tinObs τn z)
  have hDeriv:‖deriv (fun z=>path 1 z-path 0 z) sObs‖≤BnativePhysical:=hBase.2.2.2.2.1
  have hSlope:∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,
      (‖path 1 (sObs+h)-path 0 (sObs+h)‖-‖path 1 sObs-path 0 sObs‖)/h<BnativePhysical+ε:=hBase.2.2.2.2.2
  rw [hBudget] at hDeriv hSlope
  refine ⟨hDeriv.trans hPay,?_⟩
  intro ε hε
  filter_upwards [hSlope ε hε] with h hh
  exact hh.trans_le (add_le_add hPay le_rfl)

end EulerLean.Patch.BootstrapCoarserParameterProjection

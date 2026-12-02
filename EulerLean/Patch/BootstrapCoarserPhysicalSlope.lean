import EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1

/-!
# Physical parameter slope of the two observed coarse patches

Source pp. 47–48, (5.17). Project the shape, lifted phase, and offset jet
of the actual two histories onto the observer clock. The phase column
coefficients are bounded on the chart box for every initial phase.
-/
set_option autoImplicit false
noncomputable section

namespace EulerLean.Patch.BootstrapCoarserPhysicalSlope
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open CanonicalSpatialRescaling CorrectedEnergyStatic Vortex ConfigurationField FullChartSmooth
open HierarchyNormalizedRemoteSplit HierarchyCommonObserverRemoteSplit
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedCoarseComparisonC1
open HierarchyMatchedLowerPointRemainderC1
open scoped ENNReal Topology
open HierarchyQuietSelectedCoarseSlopeC1
open private SelectedObservedProjectionGroupClockHelper.paired_group_clock
  HierarchyQuietSelectedCoarseSlopeC1.native_patch_group_clock_at from EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1

theorem at_time
    {q L T t tinObs sObs Clinear Ccentral CqShape CqPhase:ℝ}
    (hStatic:CoarseFullRhsNormCapability Ccentral CqShape CqPhase)
    {κ Λ R M C τStar:ℝ}
    {n N:ℕ} (j:Fin n) (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (ht:t∈Ioo (0:ℝ) T) (hObs:time tinObs (Scales.tau q L n) sObs=t)
    (Φ:Fin 2→ℝ→ℝ)
    (hFirst:∀h i,Integrable (fun x:Plane=>μ h j i t x • x) volume)
    (hLinear:∀p∈smallSaddleBox,∀z∈smallSaddleBox,
      |SourcePhaseRateDifference.coefficientA p z|+|SourcePhaseRateDifference.coefficientU p z|+
      |SourcePhaseRateDifference.coefficientV p z|≤Clinear)
    (hFull:ObservedFullData q L t tinObs sObs j n N Ω μ Φ)
    (hParam:∀h,(actualParameters q L (μ h) j (Φ h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
        inverseTuple (actualParameters q L (μ h) j (Φ h) t))
    (G:Fin 4→Fin 2→ℝ→WeightedWienerSpace.Space ℤ)
    (hClock:t/Scales.tau q L j≤τStar)
    (hPoint:PointRemainderData q L T κ Λ R M C (1/2) τStar (fun _=>N) strength μ j G) :
    ObservedPhysicalSlopeData q L t tinObs sObs Ccentral CqShape CqPhase Clinear j n N Ω μ Φ:=by
  dsimp only [ObservedPhysicalSlopeData]
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h j)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s i=>centers (ν h) i s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  let Θ:=fun h s=>Φ h (time 0 τ s)
  let p:Fin 2→Parameters:=fun h=>
    ((Intrinsic.A (γ h u).1.1 (γ h u).1.2,ActualSaddle.U (γ h u).1.1 (γ h u).1.2,
      ActualSaddle.V (γ h u).1.1 (γ h u).1.2),(Θ h u,(γ h u).2))
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let yc:=fun h i=>y h u i-m h
  let Hc:=fun h=>centered 0 τ d (commonLower q L n j strength (μ h)) u (m h)
  let Hn:=fun h=>if j<n then centered 0 τ d
    (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) n x) u (m h) else 0
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Q:Fin 2→SourceShapeProjection.Shape:=fun h=>
    (0,coordinateRate (p h).1*(p h).1.2.1,-coordinateRate (p h).1*(p h).1.2.2)+
      SourceQuadraticShapeDifference.coordinateError (p h)+
      SourceShapeProjection.projected (p h) (Hc h)+SourceShapeProjection.projected (p h) (Hn h)+
      SourceShapeProjection.projected (p h) (Hu h)+HierarchySourceShapeResidualC1.patch (p h) (e h)
  let Xr:=fun h=>SourceOffsetProjection.projected (yc h) (Hc h)+
    SourceOffsetProjection.projected (yc h) (Hn h)+SourceOffsetProjection.projected (yc h) (Hu h)+
    SourceOffsetProjection.Loff (e h)
  let phaseResidual:=(SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0))+
    (SourcePhaseProjection.projected (p 1) (Hc 1)-SourcePhaseProjection.projected (p 0) (Hc 0))+
    (SourcePhaseProjection.projected (p 1) (Hn 1)-SourcePhaseProjection.projected (p 0) (Hn 0))+
    (SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0))+
    (HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0))
  let phaseColumns:=SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1)+
    SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*((p 1).1.2.1-(p 0).1.2.1)+
    SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)
  let phaseRate:=phaseColumns+phaseResidual
  let rho:=Scales.tau q L n/τ
  let fullRhs:Parameters:=(Q 1-Q 0,(phaseRate,Xr 1-Xr 0))
  let path:=fun h z=>actualParameters q L (μ h) j (Φ h) (time tinObs (Scales.tau q L n) z)
  let group:=fun H:Fin 2→Plane→Plane=>
    ‖SourceShapeProjection.projected (p 1) (H 1)-SourceShapeProjection.projected (p 0) (H 0)‖+
    |SourcePhaseProjection.projected (p 1) (H 1)-SourcePhaseProjection.projected (p 0) (H 0)|+
    ‖SourceOffsetProjection.projected (yc 1) (H 1)-SourceOffsetProjection.projected (yc 0) (H 0)‖
  let K:=Ccentral+3*Clinear+(33/256)*(CqShape+CqPhase)
  let actualDelta:=actualParameters q L (μ 1) j (Φ 1) t-actualParameters q L (μ 0) j (Φ 0) t
  let b:=fun h i=>center (μ h j i t)
  let cp:=fun h=>SourceRigidResidual.mean (b h)
  let Vc:=fun h=>commonLower q L n j strength (μ h)
  let Vnth:=fun h t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) n x
  let Vu:=fun h=>upper q L N n strength (μ h)
  let F:=fun V:Fin 2→ℝ→Plane→Plane=>fun h (z:Plane)=>
    (Scales.tau q L n/d) • (V h t (cp h+d • z)-V h t (cp h))
  let Vp:=fun h i=>HierarchyVelocitySplitting.nonself q L N j i strength (fun k l=>μ h k l t)
  let remote:=fun h=>HierarchyExteriorFiniteGradient.field q L N j strength (fun k l=>μ h k l t)
  let point:=fun h i=>∑l∈Finset.univ.erase i,(Scales.Gamma q L j*strength l) • kernel (b h i-b h l)
  let r:=fun h i=>(∫x:Plane,μ h j i t x • Vp h i x)-(remote h (b h i)+point h i)
  let eObs:=fun h i=>(Scales.tau q L n/d) • r h i
  let patchGroup:=fun E:Fin 2→Configuration=>
    ‖HierarchySourceShapeResidualC1.patch (p 1) (E 1)-HierarchySourceShapeResidualC1.patch (p 0) (E 0)‖+
    |HierarchySourcePhaseResidualC1.patch (p 1) (E 1)-HierarchySourcePhaseResidualC1.patch (p 0) (E 0)|+
    ‖SourceOffsetProjection.Loff (E 1-E 0)‖
  let B:=rho*K*‖actualDelta‖+group (F Vc)+group (F Vnth)+group (F Vu)+patchGroup eObs
  let Bnative:=K*‖actualDelta‖+group Hc+group Hn+group Hu+
    ‖HierarchySourceShapeResidualC1.patch (p 1) (e 1)-HierarchySourceShapeResidualC1.patch (p 0) (e 0)‖+
    |HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)|+
    ‖SourceOffsetProjection.Loff (e 1-e 0)‖
  have hτ:0<τ:=Scales.tau_pos q L j
  have hτn:0<Scales.tau q L n:=Scales.tau_pos q L n
  have hd:0<d:=Scales.d_pos q L j
  have hRho:0≤rho:=(div_pos hτn hτ).le
  have hTime:time 0 τ u=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hTimeLiteral:time 0 (Scales.tau q L j) (t/Scales.tau q L j)=t:=hTime
  have hMean (h:Fin 2):m h=SourceRigidResidual.mean (fun i=>center (density d 1 (μ h j i t))):=by
    dsimp only [m,y,ν,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers]
    rw [hTimeLiteral]
    rfl
  have hGroup (V:Fin 2→ℝ→Plane→Plane):
      rho*group (fun h=>centered 0 τ d (V h) u (m h))=group (F V):=by
    have hh:=SelectedObservedProjectionGroupClockHelper.paired_group_clock hd hτ hτn.le
      (fun h i=>μ h j i t) hFirst V t p yc
    simpa only [hMean] using hh.2.2.2.2.2
  have hGc:rho*group Hc=group (F Vc):=hGroup Vc
  have hGn:rho*group Hn=group (F Vnth):=by
    simpa only [Hn,if_pos j.isLt] using hGroup Vnth
  have hGu:rho*group Hu=group (F Vu):=hGroup Vu
  have hGp:rho*patchGroup e=patchGroup eObs:=by
    exact HierarchyQuietSelectedCoarseSlopeC1.native_patch_group_clock_at (fun _=>N) Ω μ G ht hClock hτn hFull.1 hPoint p
  have hRegroup:Bnative=K*‖actualDelta‖+group Hc+group Hn+group Hu+patchGroup e:=by
    dsimp only [Bnative,patchGroup]
    ring
  have hBudget:rho*Bnative=B:=by
    dsimp only [B]
    rw [hRegroup,mul_add,mul_add,mul_add,mul_add,hGc,hGn,hGu,hGp]
    ring
  have hId (h:Fin 2):p h=actualParameters q L (μ h) j (Φ h) t:=by
    dsimp only [p,γ,y,ν,Θ,ClusterCorrectedTransport.centers,SourceNormalizationExteriorC1.components,actualParameters]
    rw [hTime]
  have hSmall (h:Fin 2):(p h).1∈smallSaddleBox ∧ ‖(p h).2.2‖≤1/16:=by
    rw [hId h]
    exact ⟨(hParam h).1,(hParam h).2.1⟩
  have hChart (h:Fin 2):CenteredChart.axesCLM (y h u)=inverseTuple (p h):=by
    change CenteredChart.axesCLM (fun i=>center (density d 1 (μ h j i (time 0 τ u))))=inverseTuple (p h)
    rw [hTime,hId h]
    exact (hParam h).2.2
  have hYc (h:Fin 2):yc h=inverseConfiguration (p h):=by
    have hRec:=OffsetErrors.configuration_reconstruction (y h u)
    rw [hChart h] at hRec
    change (fun i=>m h+inverseConfiguration (p h) i)=y h u at hRec
    funext i
    have hi:=congrFun hRec i
    dsimp only [yc]
    rw [←hi,add_sub_cancel_left]
  have hDelta:‖p 1-p 0‖=‖actualDelta‖:=by rw [hId 1,hId 0]
  have hLin:=hLinear (p 1).1 (hSmall 1).1 (p 0).1 (hSmall 0).1
  have hRhs:‖fullRhs‖≤Bnative:=by
    have hh:=hStatic Clinear p (fun h=>(hSmall h).1) (fun h=>(hSmall h).2)
      (SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1)
      (SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1)
      (SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1)
      (by linarith only [hLin,abs_nonneg (SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1),
        abs_nonneg (SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1)])
      (by linarith only [hLin,abs_nonneg (SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1),
        abs_nonneg (SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1)])
      (by linarith only [hLin,abs_nonneg (SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1),
        abs_nonneg (SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1)]) Hc Hn Hu e
    dsimp only [fullRhs,Q,Xr,phaseRate,phaseColumns,phaseResidual,Bnative,K,group]
    simpa only [SourceCoarseShapeRate.central,←hYc 1,←hYc 0,add_assoc,hDelta] using hh
  have hJet:HasDerivAt (fun z=>path 1 z-path 0 z) (rho • fullRhs) sObs:=hFull.2.2.2.2.1
  have hVectorNorm:‖rho • fullRhs‖≤B:=by
    rw [norm_smul,Real.norm_of_nonneg hRho]
    exact (mul_le_mul_of_nonneg_left hRhs hRho).trans_eq hBudget
  have hAt:path 1 sObs-path 0 sObs=actualDelta:=by
    dsimp only [path,actualDelta]
    rw [hObs]
  refine ⟨hAt,hYc,hVectorNorm,hJet,by rw [hJet.deriv];exact hVectorNorm,?_⟩
  intro ε hε
  let dP:=fun z=>path 1 z-path 0 z
  have hShift:HasDerivAt (fun h=>dP (sObs+h)) (rho • fullRhs) 0:=by
    have hAt:HasDerivAt dP (rho • fullRhs) (sObs+id (0:ℝ)):=by
      simpa only [id_eq,add_zero] using hJet
    simpa only [Function.comp_def,id_eq,add_zero,one_smul] using
      hAt.scomp 0 ((hasDerivAt_id (0:ℝ)).const_add sObs)
  have hSlope:=hShift.hasDerivWithinAt.limsup_slope_norm_le (s:=Ioi (0:ℝ))
    (hVectorNorm.trans_lt (lt_add_of_pos_right _ hε))
  filter_upwards [hSlope,self_mem_nhdsWithin] with h hh hpos
  change 0<h at hpos
  change (‖dP (sObs+h)‖-‖dP sObs‖)/h<B+ε
  rw [div_eq_mul_inv,mul_comm]
  simpa only [sub_zero,add_zero,Real.norm_eq_abs,abs_of_pos hpos] using hh

end EulerLean.Patch.BootstrapCoarserPhysicalSlope

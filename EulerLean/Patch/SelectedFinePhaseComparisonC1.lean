import EulerLean.Patch.SelectedFineTriangularSameCapC1

/-! Fine phase comparison, fixed source53--55.
Only SAME previously produced phase/parameter/graph packets are consumed.
The literal OWN upper projection and actual variance factor remain unabsorbed.
No phase path, constant, family, graph, threshold or factory is chosen here. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedFinePhaseComparisonHelper
open Set Filter MeasureTheory Euler Vortex FullChartSmooth ConfigurationField
open SourceNormalizationJetsC1 ClusterCorrectedTransport CanonicalSpatialRescaling
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedLowerShapeC1
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyNormalizedRemoteSplit
open SelectedFineTriangularWeightedRemainderHelper SourceQuadraticOffsetDifference
open WeightedWienerSpace TransportMoment CorrectedEnergyStatic
open scoped ENNReal Topology

private theorem phase_add (p:Parameters) (H K:Plane→Plane):
    SourcePhaseProjection.projected p (H+K)=
      SourcePhaseProjection.projected p H+SourcePhaseProjection.projected p K:=by
  unfold SourcePhaseProjection.projected
  rw [show (fun i=>(H+K) (inverseConfiguration p i))=
      (fun i=>H (inverseConfiguration p i))+(fun i=>K (inverseConfiguration p i)) from rfl,
    map_add,SourcePhaseProjection.angular_add]

private theorem phase_center (p:Parameters) (H:Plane→Plane):
    SourcePhaseProjection.projected p (fun x=>H x-H 0)=SourcePhaseProjection.projected p H:=by
  have hConst:CenteredChart.axesCLM (fun _:Fin 4=>H 0)=0:=by
    change (((H 0-H 0)/(2:Plane),(H 0-H 0)/(2:Plane)),(H 0+H 0-H 0-H 0)/(2:Plane))=0
    simp
  unfold SourcePhaseProjection.projected
  rw [show (fun i=>H (inverseConfiguration p i)-H 0)=
      (fun i=>H (inverseConfiguration p i))-(fun _=>H 0) from rfl,map_sub,hConst,sub_zero]

private theorem axis_bounds (p:Parameters) (hp:p.1∈smallSaddleBox):
    (1:ℝ)/4≤‖(inverseTuple p).1.1‖ ∧ (1:ℝ)/4≤‖(inverseTuple p).1.2‖:=by
  have hA:|p.1.1-1|≤1/16:=abs_le.mpr ⟨by linarith only [hp.1.1],by linarith only [hp.1.2]⟩
  have hU:|p.1.2.1|≤1/16:=abs_le.mpr ⟨by linarith only [hp.2.1.1],hp.2.1.2⟩
  have hV:|p.1.2.2|≤1/16:=abs_le.mpr ⟨by linarith only [hp.2.2.1],hp.2.2.2⟩
  obtain ⟨_,_,hz,hw,_,_⟩:=ChartBounds.fromSaddle_pair_bounds p.1.1 p.1.2.1 p.1.2.2 p.2.1 hA hU hV
  simp only [norm_mul,Complex.norm_ofNat] at hz hw
  exact ⟨by change (1:ℝ)/4≤‖(Reconstruction.fromSaddle _ _ _ _).1‖;linarith only [hz],
    by change (1:ℝ)/4≤‖(Reconstruction.fromSaddle _ _ _ _).2‖;linarith only [hw]⟩

def FinePhaseJetData (q L t tinObs sObs:ℝ) (n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let age:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let m:=fun h=>Vortex.centroid (y h age 0) (y h age 1) (y h age 2) (y h age 3)
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let P:=fun h z=>actualParameters q L (μ h) n (Φ (Fin.last n) h) (time tinObs τ z)
  let e:=fun h i=>deriv (centroid (ν h i)) age-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) age i
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) age (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) age (m h)
  let Rq:=SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0)
  let Rl:=SourcePhaseProjection.projected (p 1) (Hl 1)-SourcePhaseProjection.projected (p 0) (Hl 0)
  let Ru:=SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0)
  let Rp:=HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)
  let ΔΘ:=fun z=>(P 1 z).2.1-(P 0 z).2.1
  let columns:=SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1)+
    SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*((p 1).1.2.1-(p 0).1.2.1)+
    SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)
  (∀h:Fin 2,HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 age n N (Ω h) (μ h)) ∧
  (∀h (i:Fin 4),Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
    Integrable (fun x:Plane=>ν h i age x • x) volume) ∧
  HasDerivAt ΔΘ (columns+(Rq+Rl+Ru+Rp)) sObs ∧
  deriv ΔΘ sObs=columns+(Rq+Rl+Ru+Rp)

private theorem fine_phase_jet_at {q L T t tinObs sObs:ℝ} {n N:ℕ}
    (hn:n≤N) (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (hJets:ActualParameterJetsData q L T n N Ω μ Φ)
    (ht:t∈Ioo (0:ℝ) T) (hObs:time tinObs (Scales.tau q L n) sObs=t)
    (hParam:∀h:Fin 2,
      (actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
        inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t)):
    ActualParameterJetsData q L T n N Ω μ Φ ∧ FinePhaseJetData q L t tinObs sObs n N Ω μ Φ:=by
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let age:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let γ:=fun h z=>CenteredChart.axesCLM (y h z)
  let v:=fun h i=>centroidRate (ν h i) (un h) age
  let m:=fun h=>Vortex.centroid (y h age 0) (y h age 1) (y h age 2) (y h age 3)
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let P:=fun h z=>actualParameters q L (μ h) n (Φ (Fin.last n) h) (time tinObs τ z)
  let e:=fun h i=>deriv (centroid (ν h i)) age-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) age i
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) age (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) age (m h)
  let H:=fun h x=>Vn h age (m h+x)
  let Rq:=SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0)
  let Rl:=SourcePhaseProjection.projected (p 1) (Hl 1)-SourcePhaseProjection.projected (p 0) (Hl 0)
  let Ru:=SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0)
  let Rp:=HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)
  let columns:=SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1)+
    SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*((p 1).1.2.1-(p 0).1.2.1)+
    SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)
  have hτ:0<τ:=Scales.tau_pos q L n
  have hTime:time 0 τ age=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hQuery (h:Fin 2):HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 age n N (Ω h) (μ h):=
    (hJets (Fin.last n) t ht).1 h
  have hFirst (h:Fin 2) (i:Fin 4):Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>ν h i age x • x) volume:=by
    have hi:=(hQuery h).1.2 i
    have hh:Integrable (fun x:Plane=>μ h n i (time 0 τ age) x • x) volume ∧
        Integrable (fun x:Plane=>ν h i age x • x) volume:=⟨hi.1,hi.2.1⟩
    rw [hTime] at hh
    exact hh
  have hAxes (h:Fin 2):γ h age=inverseTuple (p h):=by
    change CenteredChart.axesCLM (fun i=>center (density d 1 (μ h n i (time 0 τ age))))=_
    rw [hTime]
    exact (hParam h).2.2
  have hNative (h:Fin 2):HasDerivAt (y h) (v h) age:=by
    apply hasDerivAt_pi.mpr
    intro i
    exact (hQuery h).1.2 i |>.2.2.2.2.2.2.1
  have hV (h:Fin 2):v h=(field (y h age)+(fun i=>Vn h age (y h age i)))+e h:=
    (hNative h).unique (hQuery h).2.1
  have hObserved (h:Fin 2):HasDerivAt (fun z=>(P h z).2.1)
      (SourcePhaseProjection.angular (inverseTuple (p h)) (CenteredChart.axesCLM (v h))) sObs:=by
    have hh:HasDerivAt (fun z=>(P h z).2.1)
        ((τ/τ) • (((deriv (fun z=>(γ h z).1.1) age/(γ h age).1.1).im+
          (deriv (fun z=>(γ h z).1.2) age/(γ h age).1.2).im)/2)) sObs:=
      ((ContinuousLinearMap.fst ℝ ℝ Plane).comp
        (ContinuousLinearMap.snd ℝ SourceShapeProjection.Shape (ℝ×Plane))).hasFDerivAt.comp_hasDerivAt sObs
        (((hJets (Fin.last n) t ht).2 tinObs sObs hObs).1 h).1
    have hγ:HasDerivAt (γ h) (CenteredChart.axesCLM (v h)) age:=
      CenteredChart.axesCLM.hasFDerivAt.comp_hasDerivAt age (hNative h)
    have hzD:HasDerivAt (fun z=>(γ h z).1.1) (CenteredChart.axesCLM (v h)).1.1 age:=
      ((ContinuousLinearMap.fst ℝ Plane Plane).comp
        (ContinuousLinearMap.fst ℝ (Plane×Plane) Plane)).hasFDerivAt.comp_hasDerivAt age hγ
    have hwD:HasDerivAt (fun z=>(γ h z).1.2) (CenteredChart.axesCLM (v h)).1.2 age:=
      ((ContinuousLinearMap.snd ℝ Plane Plane).comp
        (ContinuousLinearMap.fst ℝ (Plane×Plane) Plane)).hasFDerivAt.comp_hasDerivAt age hγ
    have hz:=hzD.deriv
    have hw:=hwD.deriv
    simpa only [div_self hτ.ne',one_smul,hz,hw,hAxes h,SourcePhaseProjection.angular] using hh
  have hRec (h:Fin 2):(fun i=>m h+inverseConfiguration (p h) i)=y h age:=by
    have hh:=OffsetErrors.configuration_reconstruction (y h age)
    change (fun i=>m h+CenteredGeometry.points (γ h age).2 (γ h age).1.1 (γ h age).1.2 i)=y h age at hh
    rw [hAxes h] at hh
    exact hh
  have hField (h:Fin 2):field (y h age)=field (inverseConfiguration (p h)):=by
    rw [OffsetErrors.field_eq_internal_field]
    change field (CenteredGeometry.points (γ h age).2 (γ h age).1.1 (γ h age).1.2)=_
    rw [hAxes h]
    rfl
  have hEval (h:Fin 2):(fun i=>Vn h age (y h age i))=fun i=>H h (inverseConfiguration (p h) i):=by
    funext i
    exact congrArg (Vn h age) (congrFun (hRec h) i).symm
  have hSplit (h:Fin 2) (x:Plane):H h x-H h 0=Hl h x+Hu h x:=by
    have hPhys (z:Plane):Vn h age z=(τ/d) •
        (lower q L n strength (μ h) t (d • z)+upper q L N n strength (μ h) t (d • z)):=by
      have hv:=(hQuery h).1.1 z
      change Vn h age z=(τ/d) • HierarchyExteriorFiniteGradient.field q L N n strength
        (fun k i=>μ h k i (time 0 τ age)) (d • z) at hv
      rw [hTime,physical_split q L hn strength (μ h) t (d • z)] at hv
      exact hv
    change Vn h age (m h+x)-Vn h age (m h+0)=_
    rw [add_zero,hPhys,hPhys]
    simp only [Hl,Hu,centered,hTime,smul_add,smul_sub]
    exact (sub_add_sub_comm _ _ _ _).symm
  have hProj (h:Fin 2):SourcePhaseProjection.projected (p h) (H h)=
      SourcePhaseProjection.projected (p h) (Hl h)+SourcePhaseProjection.projected (p h) (Hu h):=by
    calc
      _=SourcePhaseProjection.projected (p h) (fun x=>H h x-H h 0):=(phase_center (p h) (H h)).symm
      _=SourcePhaseProjection.projected (p h) (Hl h+Hu h):=by congr 1;exact funext (hSplit h)
      _=_:=phase_add _ _ _
  have hPhase (h:Fin 2):HasDerivAt (fun z=>(P h z).2.1)
      (coordinatePhaseRate (p h).1+SourceQuadraticPhaseDifference.phaseError (p h)+
        SourcePhaseProjection.projected (p h) (Hl h)+SourcePhaseProjection.projected (p h) (Hu h)+
        HierarchySourcePhaseResidualC1.patch (p h) (e h)) sObs:=by
    apply (hObserved h).congr_deriv
    rw [hV h,map_add,map_add,SourcePhaseProjection.angular_add,SourcePhaseProjection.angular_add,
      hField h,hEval h]
    have hInternal:=SourceQuadraticPhaseDifference.phaseError_eq_actual (p h) (hParam h).1
    have hInt:SourcePhaseProjection.angular (inverseTuple (p h))
        (CenteredChart.axesCLM (field (inverseConfiguration (p h))))=
        coordinatePhaseRate (p h).1+SourceQuadraticPhaseDifference.phaseError (p h):=by linarith only [hInternal]
    rw [hInt]
    change coordinatePhaseRate (p h).1+SourceQuadraticPhaseDifference.phaseError (p h)+
        SourcePhaseProjection.projected (p h) (H h)+HierarchySourcePhaseResidualC1.patch (p h) (e h)=_
    rw [hProj h]
    ring
  have hDiff:HasDerivAt (fun z=>(P 1 z).2.1-(P 0 z).2.1)
      (columns+(Rq+Rl+Ru+Rp)) sObs:=by
    apply ((hPhase 1).sub (hPhase 0)).congr_deriv
    have hc:=SourcePhaseRateDifference.column_difference (hParam 1).1 (hParam 0).1
    dsimp only [columns,Rq,Rl,Ru,Rp]
    linear_combination hc
  exact ⟨hJets,hQuery,hFirst,hDiff,hDiff.deriv⟩

def FinePhaseRemainderData (CqPhase CphaseLower Cevt Cy q L κ Λ t:ℝ)
    (n N:ℕ) (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let age:=t/τ
  let α:=Scales.positionRatio q L n
  let η:=Scales.eta q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let m:=fun h=>Vortex.centroid (y h age 0) (y h age 1) (y h age 2) (y h age 3)
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let e:=fun h i=>deriv (centroid (ν h i)) age-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) age i
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) age (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) age (m h)
  let Rq:=SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0)
  let Rl:=SourcePhaseProjection.projected (p 1) (Hl 1)-SourcePhaseProjection.projected (p 0) (Hl 0)
  let Ru:=SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0)
  let Rp:=HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)
  let Ef:=‖p 1-p 0‖
  let El:=coordinateMaximum q L κ Λ μ n Φ G t
  let A:=τ*Scales.h L^Scales.beta q
  let B:=Cevt*α^2
  let ξ:=α⁻¹ • ((p 1).2.2-(p 0).2.2)
  let Vf:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let Q:=(‖(p 1).2.2‖+‖(p 0).2.2‖)*‖(p 1).2.2-(p 0).2.2‖+
    ‖(p 0).2.2‖^2*‖shapeCoordinates (p 1)-shapeCoordinates (p 0)‖
  let Fq:=2*CqPhase*(α^2*(B*age*‖ξ‖+‖ξ‖^2)+Cevt*A*age*Ef)
  let Fl:=CphaseLower*(32*A*Ef+135168*A*(5+4*Cy)*El)
  let Fp:=33792*‖CenteredChart.axesCLM‖*η^2*Vf
  |Rq|≤CqPhase*Q ∧ |Rq|≤Fq ∧ |Rl|≤Fl ∧ |Rp|≤Fp ∧
    |Rq+Rl+Ru+Rp|≤Fq+Fl+|Ru|+Fp

theorem fine_phase_comparison_at
    {Ccentral CqShape CqPhase Cshape CphaseLower Ccompare Cscaled Cevt q L T κ Λ τStar Cy r t tinObs sObs:ℝ}
    (hCq:0≤CqPhase) (hL:0≤L)
    (hStatic:CoarseInternalQuadraticCapability Ccentral CqShape CqPhase)
    {n N:ℕ} (hn:n≤N) (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hJets:ActualParameterJetsData q L T n N Ω μ Φ)
    (hScaled:ScaledQueryData q L 0 (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)))
    (hLower:ActualLowerShapeData q L T κ Λ τStar Cy Cshape μ n Φ G)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy CphaseLower Ccompare μ n Φ G)
    (hPatch:ActualFinePatchSizeData q L r t n Ω μ)
    (ht:t∈Ioo (0:ℝ) T) (hObs:time tinObs (Scales.tau q L n) sObs=t)
    (hClock:∀j:Fin n,t/Scales.tau q L j≤τStar)
    (hParam:∀h:Fin 2,
      (actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
        inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t)):
    ActualParameterJetsData q L T n N Ω μ Φ ∧
    ScaledQueryData q L 0 (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)) ∧
    ActualLowerShapeData q L T κ Λ τStar Cy Cshape μ n Φ G ∧
    ActualCoordinateData q L T κ Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
    ActualFinePatchSizeData q L r t n Ω μ ∧
    FinePhaseJetData q L t tinObs sObs n N Ω μ Φ ∧
    FinePhaseRemainderData CqPhase CphaseLower Cevt Cy q L κ Λ t n N Ω μ Φ G:=by
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let age:=t/τ
  let α:=Scales.positionRatio q L n
  let η:=Scales.eta q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let m:=fun h=>Vortex.centroid (y h age 0) (y h age 1) (y h age 2) (y h age 3)
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let e:=fun h i=>deriv (centroid (ν h i)) age-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) age i
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) age (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) age (m h)
  let Rq:=SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0)
  let Rl:=SourcePhaseProjection.projected (p 1) (Hl 1)-SourcePhaseProjection.projected (p 0) (Hl 0)
  let Ru:=SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0)
  let Rp:=HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)
  let Ef:=‖p 1-p 0‖
  let El:=coordinateMaximum q L κ Λ μ n Φ G t
  let A:=τ*Scales.h L^Scales.beta q
  let B:=Cevt*α^2
  let ξ:=α⁻¹ • ((p 1).2.2-(p 0).2.2)
  let Vf:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let Q:=(‖(p 1).2.2‖+‖(p 0).2.2‖)*‖(p 1).2.2-(p 0).2.2‖+
    ‖(p 0).2.2‖^2*‖shapeCoordinates (p 1)-shapeCoordinates (p 0)‖
  let X:=α^2*(B*age*‖ξ‖+‖ξ‖^2)
  let Y:=Cevt*A*age*Ef
  let Fq:=2*CqPhase*(X+Y)
  let Fl:=CphaseLower*(32*A*Ef+135168*A*(5+4*Cy)*El)
  let Fp:=33792*‖CenteredChart.axesCLM‖*η^2*Vf
  have hJet:=fine_phase_jet_at hn Ω μ Φ hJets ht hObs hParam
  have hτ:0<τ:=Scales.tau_pos q L n
  have hα:0<α:=Scales.positionRatio_pos q L n
  have hTime:time 0 τ age=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hLo:=hLower t (Ioo_subset_Icc_self ht) hClock
  -- Actual physical AND normalized first rows precede mean identification.
  have hFirst:=hLo.1
  let mNow:=fun h=>Vortex.centroid
    (center (density d 1 (μ h n 0 t))) (center (density d 1 (μ h n 1 t)))
    (center (density d 1 (μ h n 2 t))) (center (density d 1 (μ h n 3 t)))
  have hMean (h:Fin 2):m h=mNow h:=by
    change Vortex.centroid
      (center (density d 1 (μ h n 0 (time 0 τ age))))
      (center (density d 1 (μ h n 1 (time 0 τ age))))
      (center (density d 1 (μ h n 2 (time 0 τ age))))
      (center (density d 1 (μ h n 3 (time 0 τ age))))=_
    rw [hTime]
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h j=>HierarchyAlignedPositions.center b h j
  let F:=fun h z=>(τ/d) •
    (lower q L n strength (μ h) t (c h n+d • z)-lower q L n strength (μ h) t (c h n))
  have hFrozen (h:Fin 2):F h=Hl h:=by
    have he:=hLo.2.2.2.1 h
    change F h=centered 0 τ d (lower q L n strength (μ h)) age (mNow h) at he
    rw [←hMean h] at he
    exact he
  have hLowerBound:|Rl|≤Fl:=by
    have hh:=(hActual t (Ioo_subset_Icc_self ht) hClock).2.1
    change |SourcePhaseProjection.projected (p 1) (F 1)-SourcePhaseProjection.projected (p 0) (F 0)|≤Fl at hh
    rw [hFrozen 1,hFrozen 0] at hh
    exact hh
  have hu:age∈Icc (-(0/τ)) (T/τ):=by
    simpa only [zero_div,neg_zero,mem_Icc,age] using And.intro (div_nonneg ht.1.le hτ.le)
      ((div_le_div_iff_of_pos_right hτ).mpr ht.2.le)
  have hs:=hScaled age hu
  have hTimeLiteral:time 0 (Scales.tau q L n) age=t:=hTime
  simp only [hTimeLiteral,zero_div,zero_add] at hs
  have hScaleData:(p 1).2.2-(p 0).2.2=α • ξ ∧ ‖(p 0).2.2‖≤α*B*age ∧
      0≤age ∧ 0≤B ∧ B≤Cevt*A ∧ α^2*B*age≤1:=
    ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2.1⟩
  rcases hScaleData with ⟨hDelta,hQuiet,hAge,hB,hBA,hSmall⟩
  have hStat:=hStatic (p 1) (p 0) 1 (hParam 1).1 (hParam 0).1 (hParam 1).2.1 (hParam 0).2.1 zero_le_one
  have hShapeDiff:‖shapeCoordinates (p 1)-shapeCoordinates (p 0)‖≤Ef:=hStat.2.1
  have hQuadratic:|Rq|≤CqPhase*Q:=hStat.2.2.2.2.2.2.1
  have hAevt:0≤Cevt*A:=hB.trans hBA
  have hNormDelta:‖(p 1).2.2-(p 0).2.2‖=α*‖ξ‖:=by
    rw [hDelta,norm_smul,Real.norm_of_nonneg hα.le]
  have hChiOne:‖(p 1).2.2‖≤α*‖ξ‖+α*B*age:=by
    have hh:=norm_le_norm_sub_add (p 1).2.2 (p 0).2.2
    rw [hNormDelta] at hh
    exact hh.trans (add_le_add le_rfl hQuiet)
  have hSum:‖(p 1).2.2‖+‖(p 0).2.2‖≤α*‖ξ‖+2*(α*B*age):=by
    linarith only [hChiOne,hQuiet]
  have hFirstQ:(‖(p 1).2.2‖+‖(p 0).2.2‖)*‖(p 1).2.2-(p 0).2.2‖≤2*X:=by
    rw [hNormDelta]
    apply (mul_le_mul_of_nonneg_right hSum (mul_nonneg hα.le (norm_nonneg _))).trans
    dsimp only [X]
    nlinarith only [mul_nonneg (sq_nonneg α) (sq_nonneg ‖ξ‖)]
  have hQuietSq:‖(p 0).2.2‖^2≤(α*B*age)^2:=by
    nlinarith only [mul_le_mul hQuiet hQuiet (norm_nonneg _) (by positivity:0≤α*B*age)]
  have hPay:(α*B*age)^2≤Cevt*A*age:=by
    calc
      _=(α^2*B*age)*(B*age):=by ring
      _≤1*(B*age):=mul_le_mul_of_nonneg_right hSmall (mul_nonneg hB hAge)
      _=B*age:=one_mul _
      _≤_:=mul_le_mul_of_nonneg_right hBA hAge
  have hSecondQ:‖(p 0).2.2‖^2*‖shapeCoordinates (p 1)-shapeCoordinates (p 0)‖≤Y:=
    mul_le_mul (hQuietSq.trans hPay) hShapeDiff (norm_nonneg _) (mul_nonneg hAevt hAge)
  have hQuadPaid:|Rq|≤Fq:=by
    apply hQuadratic.trans
    apply (mul_le_mul_of_nonneg_left (add_le_add hFirstQ hSecondQ) hCq).trans
    change CqPhase*(2*X+Y)≤2*CqPhase*(X+Y)
    have hY:0≤Y:=mul_nonneg (mul_nonneg hAevt hAge) (norm_nonneg _)
    nlinarith only [mul_nonneg hCq hY]
  let Hn:=fun h=>SourceExteriorNormIdentification.hessianNorm (2*r) (centers (ν h)) (Vn h) age
  let Av:=fun h=>∑i:Fin 4,variance (ν h i age)
  have hH:Scales.h L≤1:=by rw [Scales.h,Real.exp_le_one_iff];exact neg_nonpos.mpr hL
  have hCube:(Scales.h L)^3≤1:=pow_le_one₀ (Scales.h_pos L).le hH
  have hError (h:Fin 2):‖e h‖≤8448*Av h:=by
    have hr:=hPatch.1 h
    have hCap:Hn h≤256:=(hr.2.1).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hCube (by norm_num:(0:ℝ)≤256))
    calc
      _≤(8192+Hn h)*Av h:=hr.2.2.2
      _≤(8192+256)*Av h:=mul_le_mul_of_nonneg_right (add_le_add le_rfl hCap) hr.2.2.1
      _=8448*Av h:=by norm_num
  have hPatchOne (h:Fin 2):|HierarchySourcePhaseResidualC1.patch (p h) (e h)|≤
      33792*‖CenteredChart.axesCLM‖*Av h:=by
    have hAxes:=axis_bounds (p h) (hParam h).1
    calc
      _≤4*‖CenteredChart.axesCLM (e h)‖:=
        SourcePhaseProjection.angular_bound _ _ hAxes.1 hAxes.2
      _≤4*(‖CenteredChart.axesCLM‖*‖e h‖):=
        mul_le_mul_of_nonneg_left (CenteredChart.axesCLM.le_opNorm _) (by norm_num)
      _=4*‖CenteredChart.axesCLM‖*‖e h‖:=by ring
      _≤4*‖CenteredChart.axesCLM‖*(8448*Av h):=
        mul_le_mul_of_nonneg_left (hError h) (by positivity)
      _=33792*‖CenteredChart.axesCLM‖*Av h:=by ring
  have hPatchPaid:|Rp|≤Fp:=by
    have hVar:Av 1+Av 0=η^2*Vf:=hPatch.2
    calc
      _≤|HierarchySourcePhaseResidualC1.patch (p 1) (e 1)|+
          |HierarchySourcePhaseResidualC1.patch (p 0) (e 0)|:=abs_sub _ _
      _≤33792*‖CenteredChart.axesCLM‖*Av 1+33792*‖CenteredChart.axesCLM‖*Av 0:=
        add_le_add (hPatchOne 1) (hPatchOne 0)
      _=33792*‖CenteredChart.axesCLM‖*(Av 1+Av 0):=by ring
      _=Fp:=by rw [hVar];dsimp only [Fp];ring
  refine ⟨hJets,hScaled,hLower,hActual,hPatch,hJet.2,?_⟩
  change |Rq|≤CqPhase*Q ∧ |Rq|≤Fq ∧ |Rl|≤Fl ∧ |Rp|≤Fp ∧
    |Rq+Rl+Ru+Rp|≤Fq+Fl+|Ru|+Fp
  refine ⟨hQuadratic,hQuadPaid,hLowerBound,hPatchPaid,?_⟩
  calc
    _≤|Rq+Rl+Ru|+|Rp|:=abs_add_le _ _
    _≤(|Rq+Rl|+|Ru|)+|Rp|:=add_le_add (abs_add_le _ _) le_rfl
    _≤(|Rq|+|Rl|+|Ru|)+|Rp|:=add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _≤_:=add_le_add (add_le_add (add_le_add hQuadPaid hLowerBound) le_rfl) hPatchPaid

end EulerLean.Patch.SelectedFinePhaseComparisonHelper

import EulerLean.Patch.HierarchyQuietSelectedFineSharpPatchC1
import EulerLean.Vortex.SourceStableRateDifference

/-! Actual signed fine A/U/V comparison, source53--54.
The packets below are internally produced original-data outputs.  No new
selected family, phase, graph, flow law or weighted budget is chosen here.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedFineTriangularComparisonHelper
open Set Filter MeasureTheory Euler Vortex FullChartSmooth ConfigurationField
open SourceNormalizationJetsC1 ClusterCorrectedTransport CanonicalSpatialRescaling
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyNormalizedRemoteSplit SourceQuadraticShapeDifference
open TransportMoment CorrectedEnergyStatic
open scoped ENNReal Topology

private theorem internal_shape_rate_eq (p:Parameters) (hp:p.1∈smallSaddleBox):
    SourceShapeProjection.jacobian p (CenteredChart.axesCLM (field (inverseConfiguration p)))=
      SourceCoarseShapeRate.central p.1+coordinateError p:=by
  have hθ:|p.2.1-p.2.1|≤Real.pi/8:=by simp;positivity
  have hDom:inverseTuple p∈ForwardChart.domain p.2.1:=
    LocalChart.physical_subset_forwardDomain p.2.1
      (LocalChart.inverseTuple_mem_physicalDomain p.2.1 p
        (LocalChart.source_box_mem_parameterDomain p.2.1 p hp hθ))
  have hCoord:=SourceShapePathRegularity.coordinates_eq p hp (q:=inverseTuple p) rfl
  have hCentral:(OffsetErrors.centralShapeVelocity (inverseTuple p)).1=
      SourceCoarseShapeRate.central p.1:=by
    simp only [OffsetErrors.centralShapeVelocity,hCoord.1,hCoord.2.1,hCoord.2.2,
      SourceCoarseShapeRate.central]
  rw [SourceShapeProjection.jacobian_eq_forward p.2.1 p hDom]
  change _=SourceCoarseShapeRate.central p.1+(SourceQuadraticOffsetDifference.shapeError p.2.1 p).1
  simp only [SourceQuadraticOffsetDifference.shapeError,Prod.fst_sub,hCentral]
  exact ((add_comm _ _).trans (sub_add_cancel _ _)).symm

/-- OUTPUT only: four signed residual constituents and the genuine three jets. -/
def FineTriangularData (q L _T t tinObs sObs:ℝ) (n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let P:=fun h z=>actualParameters q L (μ h) n (Φ (Fin.last n) h) (time tinObs τ z)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) u (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let Rq:=coordinateError (p 1)-coordinateError (p 0)
  let Rl:=SourceShapeProjection.projected (p 1) (Hl 1)-SourceShapeProjection.projected (p 0) (Hl 0)
  let Ru:=SourceShapeProjection.projected (p 1) (Hu 1)-SourceShapeProjection.projected (p 0) (Hu 0)
  let Rp:=HierarchySourceShapeResidualC1.patch (p 1) (e 1)-HierarchySourceShapeResidualC1.patch (p 0) (e 0)
  let R:=Rq+Rl+Ru+Rp
  let ΔA:=fun z=>(P 1 z).1.1-(P 0 z).1.1
  let ΔU:=fun z=>(P 1 z).1.2.1-(P 0 z).1.2.1
  let ΔV:=fun z=>(P 1 z).1.2.2-(P 0 z).1.2.2
  let BA:=SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1
  let BU:=SourceSaddleRateDifference.coefficientU (p 1).1 (p 0).1
  let BV:=SourceSaddleRateDifference.coefficientV (p 1).1 (p 0).1
  (∀h:Fin 2,HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 u n N (Ω h) (μ h)) ∧
  HasDerivAt ΔA R.1 sObs ∧
  HasDerivAt ΔU
    (SourceSaddleRateDifference.effectiveRate (p 1).1 (p 0).1*ΔU sObs+
      (p 0).1.2.1*(BV*ΔV sObs+BA*ΔA sObs)+R.2.1) sObs ∧
  HasDerivAt ΔV
    (-SourceStableRateDifference.stableRate (p 1).1 (p 0).1*ΔV sObs-
      (p 0).1.2.2*(BU*ΔU sObs+BA*ΔA sObs)+R.2.2) sObs

theorem fine_triangular_comparison_at {q L T t tinObs sObs:ℝ} {n N:ℕ}
    (hn:n≤N) (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (hJets:ActualParameterJetsData q L T n N Ω μ Φ)
    (ht:t∈Ioo (0:ℝ) T) (hObs:time tinObs (Scales.tau q L n) sObs=t)
    (hParam:∀h:Fin 2,
      (actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>CorrectedEnergyStatic.center (density (Scales.d q L n) 1 (μ h n i t)))=
        inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t)):
    ActualParameterJetsData q L T n N Ω μ Φ ∧ FineTriangularData q L T t tinObs sObs n N Ω μ Φ:=by
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let γ:=fun h z=>CenteredChart.axesCLM (y h z)
  let v:=fun h i=>centroidRate (ν h i) (un h) u
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let P:=fun h z=>actualParameters q L (μ h) n (Φ (Fin.last n) h) (time tinObs τ z)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) u (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let H:=fun h x=>Vn h u (m h+x)
  let Rq:=coordinateError (p 1)-coordinateError (p 0)
  let Rl:=SourceShapeProjection.projected (p 1) (Hl 1)-SourceShapeProjection.projected (p 0) (Hl 0)
  let Ru:=SourceShapeProjection.projected (p 1) (Hu 1)-SourceShapeProjection.projected (p 0) (Hu 0)
  let Rp:=HierarchySourceShapeResidualC1.patch (p 1) (e 1)-HierarchySourceShapeResidualC1.patch (p 0) (e 0)
  let R:=Rq+Rl+Ru+Rp
  let central:=fun h=>SourceCoarseShapeRate.central (p h).1
  have hτ:0<τ:=Scales.tau_pos q L n
  have hTime:time 0 τ u=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hQuery (h:Fin 2):HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 u n N (Ω h) (μ h):=
    (hJets (Fin.last n) t ht).1 h
  -- Genuine physical and normalized first rows precede axes reconstruction.
  have hFirst (h:Fin 2) (i:Fin 4):
      Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>ν h i u x • x) volume:=by
    have hi:=(hQuery h).1.2 i
    have hh:Integrable (fun x:Plane=>μ h n i (time 0 τ u) x • x) volume ∧
        Integrable (fun x:Plane=>ν h i u x • x) volume:=⟨hi.1,hi.2.1⟩
    rw [hTime] at hh
    exact hh
  have hAxes (h:Fin 2):γ h u=inverseTuple (p h):=by
    change CenteredChart.axesCLM (fun i=>center (density d 1 (μ h n i (time 0 τ u))))=_
    rw [hTime]
    exact (hParam h).2.2
  have hNative (h:Fin 2):HasDerivAt (y h) (v h) u:=by
    apply hasDerivAt_pi.mpr
    intro i
    exact (hQuery h).1.2 i |>.2.2.2.2.2.2.1
  have hV (h:Fin 2):v h=(field (y h u)+(fun i=>Vn h u (y h u i)))+e h:=
    (hNative h).unique (hQuery h).2.1
  have hObserved (h:Fin 2):HasDerivAt (fun z=>(P h z).1)
      (SourceShapeProjection.jacobian (p h) (CenteredChart.axesCLM (v h))) sObs:=by
    have hh:HasDerivAt (fun z=>(P h z).1)
        ((τ/τ) • (fderiv ℝ SourceShapeProjection.shapeMap (γ h u)) (CenteredChart.axesCLM (v h))) sObs:=
      (ContinuousLinearMap.fst ℝ SourceShapeProjection.Shape (ℝ×Plane)).hasFDerivAt.comp_hasDerivAt sObs
        (((hJets (Fin.last n) t ht).2 tinObs sObs hObs).1 h).1
    have hh':HasDerivAt (fun z=>(P h z).1)
        ((fderiv ℝ SourceShapeProjection.shapeMap (γ h u)) (CenteredChart.axesCLM (v h))) sObs:=by
      simpa only [div_self hτ.ne',one_smul] using hh
    rw [hAxes h] at hh'
    exact hh'
  have hRec (h:Fin 2):(fun i=>m h+inverseConfiguration (p h) i)=y h u:=by
    have hh:=OffsetErrors.configuration_reconstruction (y h u)
    change (fun i=>m h+CenteredGeometry.points (γ h u).2 (γ h u).1.1 (γ h u).1.2 i)=y h u at hh
    rw [hAxes h] at hh
    exact hh
  have hField (h:Fin 2):field (y h u)=field (inverseConfiguration (p h)):=by
    rw [OffsetErrors.field_eq_internal_field]
    change field (CenteredGeometry.points (γ h u).2 (γ h u).1.1 (γ h u).1.2)=_
    rw [hAxes h]
    rfl
  have hEval (h:Fin 2):(fun i=>Vn h u (y h u i))=fun i=>H h (inverseConfiguration (p h) i):=by
    funext i
    exact congrArg (Vn h u) (congrFun (hRec h) i).symm
  have hSplit (h:Fin 2) (x:Plane):H h x-H h 0=Hl h x+Hu h x:=by
    have hPhys (z:Plane):Vn h u z=(τ/d) •
        (lower q L n strength (μ h) t (d • z)+upper q L N n strength (μ h) t (d • z)):=by
      have hv:=(hQuery h).1.1 z
      change Vn h u z=(τ/d) • HierarchyExteriorFiniteGradient.field q L N n strength
        (fun k i=>μ h k i (time 0 τ u)) (d • z) at hv
      rw [hTime,physical_split q L hn strength (μ h) t (d • z)] at hv
      exact hv
    change Vn h u (m h+x)-Vn h u (m h+0)=_
    rw [add_zero,hPhys,hPhys]
    simp only [Hl,Hu,centered,hTime,smul_add,smul_sub]
    exact (sub_add_sub_comm _ _ _ _).symm
  have hProj (h:Fin 2):SourceShapeProjection.projected (p h) (H h)=
      SourceShapeProjection.projected (p h) (Hl h)+SourceShapeProjection.projected (p h) (Hu h):=by
    calc
      _=SourceShapeProjection.projected (p h) (fun x=>H h x-H h 0):=
        (SourceShapeProjection.projected_center (p h) (H h)).symm
      _=SourceShapeProjection.projected (p h) (Hl h+Hu h):=by
        congr 1
        exact funext (hSplit h)
      _=_:=SourceShapeProjection.projected_add _ _ _
  have hShape (h:Fin 2):HasDerivAt (fun z=>(P h z).1)
      (central h+coordinateError (p h)+SourceShapeProjection.projected (p h) (Hl h)+
        SourceShapeProjection.projected (p h) (Hu h)+HierarchySourceShapeResidualC1.patch (p h) (e h)) sObs:=by
    apply (hObserved h).congr_deriv
    rw [hV h,map_add,map_add,map_add,map_add,hField h,hEval h]
    rw [internal_shape_rate_eq (p h) (hParam h).1]
    change central h+coordinateError (p h)+SourceShapeProjection.projected (p h) (H h)+
      HierarchySourceShapeResidualC1.patch (p h) (e h)=
      central h+coordinateError (p h)+SourceShapeProjection.projected (p h) (Hl h)+
      SourceShapeProjection.projected (p h) (Hu h)+HierarchySourceShapeResidualC1.patch (p h) (e h)
    rw [hProj h]
    simp only [add_assoc]
  have hDifference:HasDerivAt (fun z=>(P 1 z).1-(P 0 z).1)
      (central 1-central 0+R) sObs:=by
    apply ((hShape 1).sub (hShape 0)).congr_deriv
    change _=central 1-central 0+(Rq+Rl+Ru+Rp)
    dsimp only [Rq,Rl,Ru,Rp]
    abel
  have hPoint (h:Fin 2):P h sObs=p h:=by
    change actualParameters q L (μ h) n (Φ (Fin.last n) h) (time tinObs τ sObs)=_
    rw [hObs]
  refine ⟨hJets,?_⟩
  change (∀h,HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 u n N (Ω h) (μ h)) ∧ _
  refine ⟨hQuery,?_,?_,?_⟩
  · have ha:HasDerivAt (fun z=>(P 1 z).1.1-(P 0 z).1.1) ((central 1-central 0+R).1) sObs:=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).hasFDerivAt.comp_hasDerivAt sObs hDifference
    apply ha.congr_deriv
    change 0-0+R.1=R.1
    simp
  · have hu:HasDerivAt (fun z=>(P 1 z).1.2.1-(P 0 z).1.2.1) ((central 1-central 0+R).2.1) sObs:=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))).hasFDerivAt.comp_hasDerivAt sObs hDifference
    apply hu.congr_deriv
    have he:=SourceSaddleRateDifference.expanding_difference (hParam 1).1 (hParam 0).1
    change (coordinateRate (p 1).1*(p 1).1.2.1-coordinateRate (p 0).1*(p 0).1.2.1)+R.2.1=
      SourceSaddleRateDifference.effectiveRate (p 1).1 (p 0).1*((P 1 sObs).1.2.1-(P 0 sObs).1.2.1)+
      (p 0).1.2.1*(SourceSaddleRateDifference.coefficientV (p 1).1 (p 0).1*((P 1 sObs).1.2.2-(P 0 sObs).1.2.2)+
      SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1*((P 1 sObs).1.1-(P 0 sObs).1.1))+R.2.1
    rw [hPoint 1,hPoint 0,he]
  · have hv:HasDerivAt (fun z=>(P 1 z).1.2.2-(P 0 z).1.2.2) ((central 1-central 0+R).2.2) sObs:=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))).hasFDerivAt.comp_hasDerivAt sObs hDifference
    apply hv.congr_deriv
    have he:=SourceStableRateDifference.stable_difference (hParam 1).1 (hParam 0).1
    change (-coordinateRate (p 1).1*(p 1).1.2.2-(-coordinateRate (p 0).1*(p 0).1.2.2))+R.2.2=
      -SourceStableRateDifference.stableRate (p 1).1 (p 0).1*((P 1 sObs).1.2.2-(P 0 sObs).1.2.2)-
      (p 0).1.2.2*(SourceSaddleRateDifference.coefficientU (p 1).1 (p 0).1*((P 1 sObs).1.2.1-(P 0 sObs).1.2.1)+
      SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1*((P 1 sObs).1.1-(P 0 sObs).1.1))+R.2.2
    rw [hPoint 1,hPoint 0]
    calc
      _=(-coordinateRate (p 1).1*(p 1).1.2.2+coordinateRate (p 0).1*(p 0).1.2.2)+R.2.2:=by ring
      _=_:=congrArg (fun x=>x+R.2.2) he

end EulerLean.Patch.SelectedFineTriangularComparisonHelper

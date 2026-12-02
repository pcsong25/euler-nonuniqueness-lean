import EulerLean.Patch.SelectedFineTriangularComparisonC1

/-! Weighted fine remainder consumer, source53--54.
All actual size premises are literal projections of the ALREADY PROVED
selected24th packet.  They are intermediate proof inputs, not new ordinary
Euler/Main hypotheses.  A future closed wrapper must extract them from
the SAME selected packet.  No factory or phase is chosen in this file.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedFineTriangularWeightedRemainderHelper
open Set Filter MeasureTheory Euler Vortex FullChartSmooth ConfigurationField
open SourceNormalizationJetsC1 ClusterCorrectedTransport CanonicalSpatialRescaling
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedLowerShapeC1
open HierarchyQuietSelectedCoarseComparisonC1 SelectedFineTriangularComparisonHelper
open HierarchyNormalizedRemoteSplit SourceQuadraticShapeDifference SourceQuadraticOffsetDifference
open WeightedWienerSpace TransportMoment CorrectedEnergyStatic
open scoped ENNReal Topology

def ShapeJacobianBounds (Cf:ℝ):Prop:=
  ∀p:Parameters,p.1∈smallSaddleBox→‖p.2.2‖≤1/16→
    ContDiffAt ℝ (⊤:ℕ∞) SourceShapeProjection.shapeMap (inverseTuple p) ∧
    ‖fderiv ℝ SourceShapeProjection.shapeMap (inverseTuple p)‖+
      ‖fderiv ℝ (fderiv ℝ SourceShapeProjection.shapeMap) (inverseTuple p)‖≤Cf

/-- This ONE static choice precedes every actual configuration and future factory. -/
theorem exists_shape_jacobian_bounds:∃Cf:ℝ,0<Cf ∧ ShapeJacobianBounds Cf:=by
  exact SourceShapeProjection.exists_shape_derivative_bound

/-- ONLY literal retained24th e/H/variance rows.  No variance CAP is present. -/
def ActualFinePatchSizeData (q L r t:ℝ) (n:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let H:=fun h=>SourceExteriorNormIdentification.hessianNorm (2*r) (centers (ν h)) (Vn h) u
  let A:=fun h=>∑i:Fin 4,variance (ν h i u)
  let V:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  (∀h,0≤H h ∧ H h≤256*(Scales.h L)^3 ∧ 0≤A h ∧ ‖e h‖≤(8192+H h)*A h) ∧
  A 1+A 0=(Scales.eta q L n)^2*V

/-- OUTPUT only: each constituent bound precedes the signed-residual triangle. -/
def FineWeightedRemainderData (Cf CqShape Cshape Cevt Cy q L κ Λ t:ℝ)
    (n N:ℕ) (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let α:=Scales.positionRatio q L n
  let η:=Scales.eta q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) u (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let Rq:=coordinateError (p 1)-coordinateError (p 0)
  let Rl:=SourceShapeProjection.projected (p 1) (Hl 1)-SourceShapeProjection.projected (p 0) (Hl 0)
  let Ru:=SourceShapeProjection.projected (p 1) (Hu 1)-SourceShapeProjection.projected (p 0) (Hu 0)
  let Rp:=HierarchySourceShapeResidualC1.patch (p 1) (e 1)-HierarchySourceShapeResidualC1.patch (p 0) (e 0)
  let R:=Rq+Rl+Ru+Rp
  let Ef:=‖p 1-p 0‖
  let El:=coordinateMaximum q L κ Λ μ n Φ G t
  let A:=τ*Scales.h L^Scales.beta q
  let B:=Cevt*α^2
  let ξ:=α⁻¹ • ((p 1).2.2-(p 0).2.2)
  let Vf:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let Cerr:=Cf*‖CenteredChart.axesCLM‖
  let Q:=(‖(p 1).2.2‖+‖(p 0).2.2‖)*‖(p 1).2.2-(p 0).2.2‖+
    ‖(p 0).2.2‖^2*‖shapeCoordinates (p 1)-shapeCoordinates (p 0)‖
  let Fq:=2*CqShape*(α^2*(B*u*‖ξ‖+‖ξ‖^2)+Cevt*A*u*Ef)
  let Fl:=Cshape*(32*A*Ef+135168*A*(5+4*Cy)*El)
  ‖Rq‖≤CqShape*Q ∧ ‖Rq‖≤Fq ∧ ‖Rl‖≤Fl ∧
  ‖Rp‖≤8448*Cerr*η^2*Vf ∧ ‖R‖≤Fq+Fl+‖Ru‖+8448*Cerr*η^2*Vf

theorem weighted_remainder_at
    {Cf Ccentral CqShape CqPhase Cshape Cscaled Cevt q L T κ Λ τStar Cy r t tinObs sObs:ℝ}
    (hCf:0<Cf) (hJac:ShapeJacobianBounds Cf) (hCq:0≤CqShape) (hL:0≤L)
    (hStatic:CoarseInternalQuadraticCapability Ccentral CqShape CqPhase)
    {n N:ℕ} (hn:n≤N) (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hJets:ActualParameterJetsData q L T n N Ω μ Φ)
    (hScaled:ScaledQueryData q L 0 (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)))
    (hLower:ActualLowerShapeData q L T κ Λ τStar Cy Cshape μ n Φ G)
    (hPatch:ActualFinePatchSizeData q L r t n Ω μ)
    (ht:t∈Ioo (0:ℝ) T) (hObs:time tinObs (Scales.tau q L n) sObs=t)
    (hClock:∀j:Fin n,t/Scales.tau q L j≤τStar)
    (hParam:∀h:Fin 2,
      (actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
        inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t)):
    ShapeJacobianBounds Cf ∧ ActualParameterJetsData q L T n N Ω μ Φ ∧
    ScaledQueryData q L 0 (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)) ∧
    ActualLowerShapeData q L T κ Λ τStar Cy Cshape μ n Φ G ∧
    ActualFinePatchSizeData q L r t n Ω μ ∧
    FineTriangularData q L T t tinObs sObs n N Ω μ Φ ∧
    FineWeightedRemainderData Cf CqShape Cshape Cevt Cy q L κ Λ t n N Ω μ Φ G:=by
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let α:=Scales.positionRatio q L n
  let η:=Scales.eta q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) u (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let Rq:=coordinateError (p 1)-coordinateError (p 0)
  let Rl:=SourceShapeProjection.projected (p 1) (Hl 1)-SourceShapeProjection.projected (p 0) (Hl 0)
  let Ru:=SourceShapeProjection.projected (p 1) (Hu 1)-SourceShapeProjection.projected (p 0) (Hu 0)
  let Rp:=HierarchySourceShapeResidualC1.patch (p 1) (e 1)-HierarchySourceShapeResidualC1.patch (p 0) (e 0)
  let Ef:=‖p 1-p 0‖
  let El:=coordinateMaximum q L κ Λ μ n Φ G t
  let A:=τ*Scales.h L^Scales.beta q
  let B:=Cevt*α^2
  let ξ:=α⁻¹ • ((p 1).2.2-(p 0).2.2)
  let Vf:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let Cerr:=Cf*‖CenteredChart.axesCLM‖
  let Q:=(‖(p 1).2.2‖+‖(p 0).2.2‖)*‖(p 1).2.2-(p 0).2.2‖+
    ‖(p 0).2.2‖^2*‖shapeCoordinates (p 1)-shapeCoordinates (p 0)‖
  let X:=α^2*(B*u*‖ξ‖+‖ξ‖^2)
  let Y:=Cevt*A*u*Ef
  let Fq:=2*CqShape*(X+Y)
  let Fl:=Cshape*(32*A*Ef+135168*A*(5+4*Cy)*El)
  have hτ:0<τ:=Scales.tau_pos q L n
  have hα:0<α:=Scales.positionRatio_pos q L n
  have hTime:time 0 τ u=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hPoint:=fine_triangular_comparison_at hn Ω μ Φ hJets ht hObs hParam
  have hLo:=hLower t (Ioo_subset_Icc_self ht) hClock
  -- Retained BOTH first rows precede physical/normalized unsigned-mean matching.
  have hFirst:=hLo.1
  let mNow:=fun h=>Vortex.centroid
    (center (density d 1 (μ h n 0 t))) (center (density d 1 (μ h n 1 t)))
    (center (density d 1 (μ h n 2 t))) (center (density d 1 (μ h n 3 t)))
  have hMean (h:Fin 2):m h=mNow h:=by
    change Vortex.centroid
      (center (density d 1 (μ h n 0 (time 0 τ u))))
      (center (density d 1 (μ h n 1 (time 0 τ u))))
      (center (density d 1 (μ h n 2 (time 0 τ u))))
      (center (density d 1 (μ h n 3 (time 0 τ u))))=_
    rw [hTime]
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h j=>HierarchyAlignedPositions.center b h j
  let F:=fun h z=>(τ/d) •
    (lower q L n strength (μ h) t (c h n+d • z)-lower q L n strength (μ h) t (c h n))
  have hFrozen (h:Fin 2):F h=Hl h:=by
    have he:=hLo.2.2.2.1 h
    change F h=centered 0 τ d (lower q L n strength (μ h)) u (mNow h) at he
    rw [←hMean h] at he
    exact he
  have hLowerBound:‖Rl‖≤Fl:=by
    have hh:=hLo.2.2.2.2.2.1
    change ‖SourceShapeProjection.projected (p 1) (F 1)-SourceShapeProjection.projected (p 0) (F 0)‖≤Fl at hh
    rw [hFrozen 1,hFrozen 0] at hh
    exact hh
  have hu:u∈Icc (-(0/τ)) (T/τ):=by
    simpa only [zero_div,neg_zero,mem_Icc,u] using And.intro (div_nonneg ht.1.le hτ.le)
      ((div_le_div_iff_of_pos_right hτ).mpr ht.2.le)
  have hs:=hScaled u hu
  have hTime':time 0 (Scales.tau q L n) u=t:=hTime
  simp only [hTime',zero_div,zero_add] at hs
  have hScaleData:(p 1).2.2-(p 0).2.2=α • ξ ∧ ‖(p 0).2.2‖≤α*B*u ∧
      0≤u ∧ 0≤B ∧ B≤Cevt*A ∧ α^2*B*u≤1:=
    ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2.1⟩
  rcases hScaleData with ⟨hDelta,hQuiet,hAge,hB,hBA,hSmall⟩
  have hStat:=hStatic (p 1) (p 0) 1 (hParam 1).1 (hParam 0).1 (hParam 1).2.1 (hParam 0).2.1 zero_le_one
  have hShapeDiff:‖shapeCoordinates (p 1)-shapeCoordinates (p 0)‖≤Ef:=hStat.2.1
  have hQuadratic:‖Rq‖≤CqShape*Q:=hStat.2.2.2.2.2.1
  have hAevt:0≤Cevt*A:=hB.trans hBA
  have hNormDelta:‖(p 1).2.2-(p 0).2.2‖=α*‖ξ‖:=by
    rw [hDelta,norm_smul,Real.norm_of_nonneg hα.le]
  have hChiOne:‖(p 1).2.2‖≤α*‖ξ‖+α*B*u:=by
    have hh:=norm_le_norm_sub_add (p 1).2.2 (p 0).2.2
    rw [hNormDelta] at hh
    exact hh.trans (add_le_add le_rfl hQuiet)
  have hSum:‖(p 1).2.2‖+‖(p 0).2.2‖≤α*‖ξ‖+2*(α*B*u):=by
    linarith only [hChiOne,hQuiet]
  have hFirstQ:(‖(p 1).2.2‖+‖(p 0).2.2‖)*‖(p 1).2.2-(p 0).2.2‖≤2*X:=by
    rw [hNormDelta]
    apply (mul_le_mul_of_nonneg_right hSum (mul_nonneg hα.le (norm_nonneg _))).trans
    dsimp only [X]
    nlinarith only [mul_nonneg (sq_nonneg α) (sq_nonneg ‖ξ‖)]
  have hQuietSq:‖(p 0).2.2‖^2≤(α*B*u)^2:=by
    nlinarith only [mul_le_mul hQuiet hQuiet (norm_nonneg _) (by positivity:0≤α*B*u)]
  have hPay:(α*B*u)^2≤Cevt*A*u:=by
    calc
      _=(α^2*B*u)*(B*u):=by ring
      _≤1*(B*u):=mul_le_mul_of_nonneg_right hSmall (mul_nonneg hB hAge)
      _=B*u:=one_mul _
      _≤_:=mul_le_mul_of_nonneg_right hBA hAge
  have hSecondQ:‖(p 0).2.2‖^2*‖shapeCoordinates (p 1)-shapeCoordinates (p 0)‖≤Y:=
    mul_le_mul (hQuietSq.trans hPay) hShapeDiff (norm_nonneg _) (mul_nonneg hAevt hAge)
  have hQuadPaid:‖Rq‖≤Fq:=by
    apply hQuadratic.trans
    apply (mul_le_mul_of_nonneg_left (add_le_add hFirstQ hSecondQ) hCq).trans
    change CqShape*(2*X+Y)≤2*CqShape*(X+Y)
    have hY:0≤Y:=mul_nonneg (mul_nonneg hAevt hAge) (norm_nonneg _)
    nlinarith only [mul_nonneg hCq hY]
  let H:=fun h=>SourceExteriorNormIdentification.hessianNorm (2*r) (centers (ν h)) (Vn h) u
  let Av:=fun h=>∑i:Fin 4,variance (ν h i u)
  have hH:Scales.h L≤1:=by rw [Scales.h,Real.exp_le_one_iff];exact neg_nonpos.mpr hL
  have hCube:(Scales.h L)^3≤1:=pow_le_one₀ (Scales.h_pos L).le hH
  have hError (h:Fin 2):‖e h‖≤8448*Av h:=by
    have hr:=hPatch.1 h
    have hCap:H h≤256:=(hr.2.1).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hCube (by norm_num:(0:ℝ)≤256))
    calc
      _≤(8192+H h)*Av h:=hr.2.2.2
      _≤(8192+256)*Av h:=mul_le_mul_of_nonneg_right (add_le_add le_rfl hCap) hr.2.2.1
      _=8448*Av h:=by norm_num
  have hCerr:0≤Cerr:=mul_nonneg hCf.le (norm_nonneg _)
  have hJacNorm (h:Fin 2):‖SourceShapeProjection.jacobian (p h)‖≤Cf:=
    (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ SourceShapeProjection.shapeMap)
      (inverseTuple (p h))))).trans (hJac (p h) (hParam h).1 (hParam h).2.1).2
  have hPatchOne (h:Fin 2):‖HierarchySourceShapeResidualC1.patch (p h) (e h)‖≤8448*Cerr*Av h:=by
    change ‖SourceShapeProjection.jacobian (p h) (CenteredChart.axesCLM (e h))‖≤_
    calc
      _≤‖SourceShapeProjection.jacobian (p h)‖*‖CenteredChart.axesCLM (e h)‖:=
        (SourceShapeProjection.jacobian (p h)).le_opNorm _
      _≤Cf*(‖CenteredChart.axesCLM‖*‖e h‖):=
        mul_le_mul (hJacNorm h) (CenteredChart.axesCLM.le_opNorm _) (norm_nonneg _) hCf.le
      _=Cerr*‖e h‖:=by dsimp only [Cerr];ring
      _≤Cerr*(8448*Av h):=mul_le_mul_of_nonneg_left (hError h) hCerr
      _=8448*Cerr*Av h:=by ring
  have hPatchPaid:‖Rp‖≤8448*Cerr*η^2*Vf:=by
    have hVar:Av 1+Av 0=η^2*Vf:=hPatch.2
    calc
      _≤‖HierarchySourceShapeResidualC1.patch (p 1) (e 1)‖+
          ‖HierarchySourceShapeResidualC1.patch (p 0) (e 0)‖:=norm_sub_le _ _
      _≤8448*Cerr*Av 1+8448*Cerr*Av 0:=add_le_add (hPatchOne 1) (hPatchOne 0)
      _=8448*Cerr*(Av 1+Av 0):=by ring
      _=8448*Cerr*η^2*Vf:=by rw [hVar];ring
  refine ⟨hJac,hJets,hScaled,hLower,hPatch,hPoint.2,?_⟩
  change ‖Rq‖≤CqShape*Q ∧ ‖Rq‖≤Fq ∧ ‖Rl‖≤Fl ∧
    ‖Rp‖≤8448*Cerr*η^2*Vf ∧ ‖Rq+Rl+Ru+Rp‖≤Fq+Fl+‖Ru‖+8448*Cerr*η^2*Vf
  refine ⟨hQuadratic,hQuadPaid,hLowerBound,hPatchPaid,?_⟩
  calc
    _≤‖Rq+Rl+Ru‖+‖Rp‖:=norm_add_le _ _
    _≤(‖Rq+Rl‖+‖Ru‖)+‖Rp‖:=add_le_add (norm_add_le _ _) le_rfl
    _≤(‖Rq‖+‖Rl‖+‖Ru‖)+‖Rp‖:=add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _≤_:=add_le_add (add_le_add (add_le_add hQuadPaid hLowerBound) le_rfl) hPatchPaid

end EulerLean.Patch.SelectedFineTriangularWeightedRemainderHelper

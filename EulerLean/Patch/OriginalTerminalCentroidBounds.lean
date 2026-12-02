import EulerLean.Patch.OriginalQuietQuantitativeSupport
import EulerLean.Patch.OriginalRetainedSectionGeometry
import EulerLean.Patch.ActualReceiverShapeBounds

/-! The terminal centroid bounds on one retained member of the original
finite Euler family. The quiet analytic improvement is supplied by the
genuine quiet concentration requery; all triggered estimates come from
the retained actual section. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalTerminalCentroidBounds
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open CanonicalSpatialRescaling SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open OriginalAmplificationState OriginalAmplificationAdvance OriginalAmplificationTrace
open OriginalRetainedSectionGeometry OriginalAmplificationMeasuredArc OriginalSectionTimeContinuity
open OriginalDescendingPositiveSection OriginalDonorHistoryWindow MaterialCombinedGeometricStop
open MaterialGeometricFirstExit OriginalMaterialDonorQuery OriginalFirstReceiverCrossing
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedAngularPatchC1
open HierarchyQuietSelectedStableRateC1
open scoped ENNReal Topology

/-- Actual density dilation gives the physical offset quotient and
physical centroid separation. No pointwise choice of density representative. -/
private theorem physical_geometry {d:ℝ} (hd:0<d) (μ:Fin 4→Plane→ℝ)
    (hTop:∀i,MemLp (μ i) ⊤ volume)
    (hCarrier:∀i,∃b:Plane,∃R:ℝ,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall b R→μ i x=0)
    (hBox:CenteredChart.axesCLM (fun i=>center (density d 1 (μ i)))∈SourceQuietChartClosure.sourceBox) :
    ‖(CenteredChart.axesCLM (fun i=>center (μ i))).2‖/d=
      ‖(CenteredChart.axesCLM (fun i=>center (density d 1 (μ i)))).2‖ ∧
    ∀i j:Fin 4,i≠j→d/2≤‖center (μ i)-center (μ j)‖ := by
  let y:=fun i=>center (density d 1 (μ i))
  have hM (i:Fin 4):y i=d⁻¹ • center (μ i):=by
    obtain ⟨b,R,hCar⟩:=hCarrier i
    exact (SourceProbabilityMoments.centroid hd (hTop i) hCar).2.2
  have hAxes:CenteredChart.axesCLM y=d⁻¹ • CenteredChart.axesCLM (fun i=>center (μ i)):=by
    rw [show y=d⁻¹ • (fun i=>center (μ i)) from funext hM]
    exact map_smul _ _ _
  constructor
  · change ‖(CenteredChart.axesCLM (fun i=>center (μ i))).2‖/d=‖(CenteredChart.axesCLM y).2‖
    rw [hAxes,Prod.smul_snd,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    ring
  · obtain ⟨_,_,hA,hU,hV,hξ,θ,hChart⟩:=SourceQuietChartPaths.coordinates hBox
    have hRec:=OffsetErrors.configuration_reconstruction y
    have hP (i:Fin 4):center (μ i)=d • y i:=by
      rw [hM,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    intro i j hij
    have hi:=congrFun hRec i
    have hj:=congrFun hRec j
    rw [hChart] at hi hj
    let A:=Intrinsic.A (CenteredChart.axesCLM y).1.1 (CenteredChart.axesCLM y).1.2
    let U:=ContinuousUnstableObservable.value (CenteredChart.axesCLM y).1
    let V:=CanonicalQuietStopMonitorsC1.stableValue (CenteredChart.axesCLM y).1
    let ξ:=(CenteredChart.axesCLM y).2
    have he:y i-y j=CenteredGeometry.configuration A U V θ ξ i-
        CenteredGeometry.configuration A U V θ ξ j:=by
      rw [←hi,←hj]
      exact add_sub_add_left_eq_sub _ _ _
    have hGap:(1/2:ℝ)≤‖y i-y j‖:=by
      rw [he]
      exact (CenteredGeometry.source_box_geometry A U V θ ξ hA hU hV hξ).2.2 i j hij
    rw [hP,hP,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
    exact (by simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hGap hd.le)

/-- One scale threshold precedes N and the retained original shot. The
quiet A/offset input is the strict projection of quiet140, not weak source-box geometry. -/
theorem eventually_on_retained (b:Settings) (hGeom:OriginalDonorScaleChoice.Admissible b.q b.rn b.ap b.δ)
    (hC:1≤b.C) (hh:0<b.hStar) (hEnt:∀i:Fin 2,0≤b.ent i) (hArc:0≤b.P.Tplus) :
    ∀ᶠL:ℝ in atTop,
    let s:=atScale b L
    ∀ {N:ℕ}{hq₀:1<s.q}(f:FiniteFamily s N hq₀),0<N→
    ∀ {ε η:ℝ}(degrees:Finset ℕ),QuietNumericalData s.q L s.B ε s.δ s.rn η (2*s.C) degrees→
    QuietData s.q L s.B s.δ s.rn s.C N f.quiet f.p→
    TriggeredHierarchyEulerParameterFamily.TagData f.p (s.u 0) f.triggered→
    LowerMatchingData s.q L s.B N f.p s.u f.quiet f.triggered→
    QuietPatchBudgetData s.q L s.δ s.rn (2*s.C) N (f.quiet f.p).vorticity
      (QuietHierarchyInitialCarrier.tag f.quiet f.p)→
    ∀Cb:ℝ,QuietStableData s.q L (2*s.C) Cb N (QuietHierarchyInitialCarrier.tag f.quiet f.p)→
    (∀t∈Icc (0:ℝ) 1,
      |action s.q L 0 (QuietHierarchyInitialCarrier.tag f.quiet f.p) t-1|<1/32 ∧
      ‖offset s.q L 0 (QuietHierarchyInitialCarrier.tag f.quiet f.p) t‖<1/32)→
    ∀(shoot:ℝ→ℝ){r:ℕ}{x:ℝ},Retained f shoot r x→
      s.Cs*OriginalSectionSchedule.duration s.q L 0 N<1/4→
    let t:=positiveTime f shoot 0 x
    t∈Ioo (0:ℝ) (1/4) ∧ physicalDifference s.q L 0 (f.tags (shoot x)) t=s.hStar ∧
    ∀mode:Fin 2,
      |unstable s.q L 0 (f.tags (shoot x) mode) t|≤2*s.hStar ∧
      |stable s.q L 0 (f.tags (shoot x) mode) t|≤2*s.hStar ∧
      |action s.q L 0 (f.tags (shoot x) mode) t-1|≤1/4 ∧
      ‖(CenteredChart.axesCLM (fun i=>center (f.tags (shoot x) mode 0 i t))).2‖/d s.q L 0≤1/32 ∧
      ∀i j:Fin 4,i≠j→d s.q L 0/2≤‖center (f.tags (shoot x) mode 0 i t)-center (f.tags (shoot x) mode 0 j t)‖ := by
  let CV:=|HierarchySourceStableBoundC1.stableConstant (2*b.C)|
  filter_upwards [ReferenceBox.eventually_all_small (B:=|b.B|+CV) hGeom.exponent
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) hh] with L hSmall
  let s:=atScale b L
  dsimp only
  intro N hq₀ f hN ε η degrees hNum hQ hTag hLower hBudget Cb hStable hQuietStrict shoot r x hTrace hSch
  let n:Fin (N+1):=⟨0,Nat.zero_lt_succ N⟩
  let μ:=f.tags (shoot x)
  let t:=positiveTime f shoot 0 x
  have hTerm:=terminal_at f shoot hTrace hArc hSch
  have ht:t∈Ioo (0:ℝ) (1/4):=hTerm.2.1
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1.le,ht.2.le.trans (by norm_num)⟩
  have hD:physicalDifference s.q L 0 μ t=s.hStar:=hTerm.2.2.1
  obtain ⟨J,hx,hState⟩:=hTrace 0 (Nat.zero_le r)
  obtain ⟨_,_,_,_,_,hte,_,_,hSec,hPast⟩:=hState.2.2.2.2.2 x hx
  obtain ⟨_,hEntry,_,_,hHit,hEarlier,hW,_,_,hMacro⟩:=hPast
  obtain ⟨v,hv,hLevel,_,_,hPrior,_,hCur,_⟩:=hSec
  let te:=exitTime s.q L 0 (J.donors x 0)
  let T:=time te (tau s.q L 0) v
  have hT0:0≤T:=add_nonneg hte (mul_nonneg (tau_pos s.q L 0).le ((hEnt _).trans hv.1.le))
  have hTt:T=t:=by
    apply le_antisymm
    · by_contra! h
      exact ((le_abs_self (physicalDifference s.q L 0 μ t)).trans_lt (hPrior t ⟨hEntry.le,h⟩)).ne hHit
    · by_contra! h
      exact ((le_abs_self (physicalDifference s.q L 0 μ T)).trans_lt (hEarlier T ⟨hT0,h⟩)).ne hLevel
  have hFull:=SelectedCurrentStrictGeometry.on_original_tags hGeom.macro_pos hGeom.radius_pos hC
    hte ((hEnt _).trans hv.1.le) f.p (s.u 0) f.triggered hTag (shoot x) n
    ((f.quiet f.p).vorticity) (QuietHierarchyInitialCarrier.tag f.quiet f.p)
    (by change T≤1;rw [hTt];exact ht1.2) (by change 0<T;rw [hTt];exact ht.1) hCur
  have hStrict:=hFull.2.2.2.2 t (by change t∈Icc (0:ℝ) T;rw [hTt];exact ⟨ht.1.le,le_rfl⟩)
  have hFaces (z:ℝ)(hz:z∈Icc (0:ℝ) t):=hW z hz (0:Fin (0+1))
  have hShapes:=ActualReceiverShapeBounds.on_original_history hGeom.exponent hGeom.macro_pos hGeom.macro_le
    hGeom.radius_pos (by linarith only [hGeom.radius_le,hGeom.separation_le]) hC ht.1 ht1.2
    degrees hNum hQ hTag hLower (shoot x) n hN hMacro
    (fun z hz=>(hFaces z hz).2.2.2) (fun z hz=>(hFaces z hz).1)
    (fun z hz=>(hFaces z hz).2.2.1)
  have hBounds:=hShapes.2.2 t ⟨ht.1.le,le_rfl⟩
  have hw:0≤ReferenceBox.width s.q L 0:=add_nonneg
    (mul_nonneg (tau_pos s.q L 0).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hCoeff (a:ℝ)(ha:a≤|b.B|+CV):a*ReferenceBox.width s.q L 0≤s.hStar:=
    (mul_le_mul_of_nonneg_right ha hw).trans (hSmall.2 0).le
  have hVU:|stable s.q L 0 (μ 1) t|≤s.hStar:=hBounds.2.1.trans (hCoeff CV (by linarith only [abs_nonneg b.B]))
  have hUQ:|unstable s.q L 0 (μ 0) t|≤s.hStar:=hBounds.2.2.trans (hCoeff |b.B| (by linarith only [abs_nonneg (HierarchySourceStableBoundC1.stableConstant (2*b.C))]))
  have hVQ:|stable s.q L 0 (μ 0) t|≤s.hStar:=by
    have hV:=(hStable 0 (Nat.zero_le N) t ht1).1
    have hEq:stable s.q L 0 (μ 0) t=ActualSaddle.V (axes s.q L 0 (μ 0) t).1.1 (axes s.q L 0 (μ 0) t).1.2:=
      (SourceQuietChartPaths.coordinates (interior_subset (hQ.2.2.2.2.2.2.2.2.2.2 t ht1 n).1)).2.1
    rw [hEq]
    exact hV.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hw).trans (hCoeff CV (by linarith only [abs_nonneg b.B])))
  have hUT:|unstable s.q L 0 (μ 1) t|≤2*s.hStar:=by
    have hTri:=abs_sub_le (unstable s.q L 0 (μ 1) t) (unstable s.q L 0 (μ 0) t) 0
    change unstable s.q L 0 (μ 1) t-unstable s.q L 0 (μ 0) t=s.hStar at hD
    have hh0:0≤s.hStar:=hh.le
    rw [sub_zero,sub_zero,hD,abs_of_nonneg hh0] at hTri
    linarith only [hTri,hUQ]
  have hBoxes (mode:Fin 2):axes s.q L 0 (μ mode) t∈SourceQuietChartClosure.sourceBox:=by
    fin_cases mode
    · exact interior_subset (hQ.2.2.2.2.2.2.2.2.2.2 t ht1 n).1
    · exact (hFaces t ⟨ht.1.le,le_rfl⟩).2.2.2
  have hPhysical (mode:Fin 2):
      ‖(CenteredChart.axesCLM (fun i=>center (μ mode 0 i t))).2‖/d s.q L 0=‖offset s.q L 0 (μ mode) t‖ ∧
      ∀i j:Fin 4,i≠j→d s.q L 0/2≤‖center (μ mode 0 i t)-center (μ mode 0 j t)‖:=by
    let ν:=fun i=>μ mode 0 i t
    have hQF:=QuietHierarchyFiniteTagDataC1.properties hQ.2.1 hQ.2.2.2.2.2.2.2.2.1 f.p
    have hReal (i:Fin 4):MemLp (ν i) ⊤ volume ∧ ∃b:Plane,∃R:ℝ,
        ∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall b R→ν i y=0:=by
      fin_cases mode
      · have hTop:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hQF.1 (hQF.2.2.2.2.2.1 0 i)
          (hQF.2.2.2.2.2.2.1 0 (Nat.zero_le N) i).2.1 t ht1).1
        refine ⟨hTop,TransportedCanonicalReference.reference 1 (f.quiet f.p).vorticity t+(R L 0:Plane),s.δ*R L 0,?_⟩
        simpa [time,ν,μ,FiniteFamily.tags] using
          (hBudget n t 0 (by simpa only [time,mul_zero,add_zero] using ht1)).2.1 0 (Nat.zero_le N) i
      · obtain ⟨hTop,R,_,hCar⟩:=OriginalTimewiseCoreSupport.original_carrier f.p (s.u 0) hTag (shoot x) 0 (Nat.zero_le N) t ht1 i
        exact ⟨hTop,_,R,hCar⟩
    exact physical_geometry (d_pos s.q L 0) ν (fun i=>(hReal i).1) (fun i=>(hReal i).2) (hBoxes mode)
  refine ⟨ht,hTerm.2.2.1,?_⟩
  intro mode
  have hAξ:|action s.q L 0 (μ mode) t-1|<1/32 ∧ ‖offset s.q L 0 (μ mode) t‖<1/32:=by
    fin_cases mode
    · exact hQuietStrict t ht1
    · exact ⟨hStrict.2.2.2.2.2.2.1,hStrict.2.2.2.2.2.2.2.2⟩
  have hhS:0≤s.hStar:=hh.le
  have hUV:|unstable s.q L 0 (μ mode) t|≤2*s.hStar ∧ |stable s.q L 0 (μ mode) t|≤2*s.hStar:=by
    fin_cases mode
    · exact ⟨hUQ.trans (by linarith only [hhS]),hVQ.trans (by linarith only [hhS])⟩
    · exact ⟨hUT,hVU.trans (by linarith only [hhS])⟩
  refine ⟨hUV.1,hUV.2,hAξ.1.le.trans (by norm_num),?_,(hPhysical mode).2⟩
  exact ((hPhysical mode).1).trans_le hAξ.2.le

end EulerLean.Patch.OriginalTerminalCentroidBounds

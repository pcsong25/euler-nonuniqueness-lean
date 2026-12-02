import EulerLean.Patch.OriginalFiniteObservableGeometry

/-! Actual physical hypotheses for the fixed observable, on the one
original shot retained through the signed section. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFiniteObservableRows
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open CanonicalSpatialRescaling SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open OriginalAmplificationState OriginalAmplificationAdvance OriginalAmplificationTrace
open OriginalAmplificationMeasuredArc OriginalRetainedSectionGeometry OriginalSectionTimeContinuity
open OriginalFiniteObservableGeometry OriginalTimewiseCoreSupport MaterialGeometricFirstExit
open OriginalMaterialDonorQuery MaterialCombinedGeometricStop
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedAngularPatchC1
open HierarchyQuietSelectedStableRateC1
open scoped ENNReal Topology

/-- OUTPUT on actual tags, with literal physical axes and signed orientation. -/
def Geometry (q L hStar Cgap:ℝ) (N:ℕ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (T:ℝ) : Prop :=
  let d₀:=d q L 0
  let b:=fun mode=>fun i=>center (μ mode 0 i T)
  let z:=fun mode=>ShapeStatistic.positiveAxis d₀ (b mode)
  let w:=fun mode=>ShapeStatistic.negativeAxis d₀ (b mode)
  T∈Ioo (0:ℝ) (1/4) ∧
    (∀mode:Fin 2,|Intrinsic.A (z mode) (w mode)-1|≤1/4 ∧
      |ActualSaddle.U (z mode) (w mode)|≤1/8 ∧ |ActualSaddle.V (z mode) (w mode)|≤1/8 ∧
      ∀i j:Fin 4,i≠j→d₀/2≤‖b mode i-b mode j‖) ∧
    ActualSaddle.U (z 1) (w 1)-ActualSaddle.U (z 0) (w 0)=hStar ∧
    ShapeStatistic.statistic d₀ (b 0)≤hStar/4 ∧
    (∀i:Fin 4,b 1 i∈Metric.closedBall (1:Plane) (1/4)) ∧
    (∀mode:Fin 2,∀t∈Icc (0:ℝ) T,∀i:Fin 4,
      (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ mode 0 i t))
        (ShapeStatisticSeparation.isolationRadius (1/2) d₀ hStar Cgap/8)→μ mode 0 i t x=0) ∧
      SourceEssentialSupport.essentialSupport (μ mode 0 i t)⊆Metric.closedBall (center (μ mode 0 i t))
        (ShapeStatisticSeparation.isolationRadius (1/2) d₀ hStar Cgap/8)) ∧
    ∀mode:Fin 2,∀t∈Icc (0:ℝ) T,∀j≤N,0<j→∀i:Fin 4,
      SourceEssentialSupport.essentialSupport (μ mode j i t)⊆Metric.closedBall (0:Plane) (1/4) ∧
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (0:Plane) (1/4)→μ mode j i t x=0

private theorem probability_at {u X Y:ℝ→Plane→Plane} {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ}
    (hF:Flow.IsInvertibleRegularLagrangianFlowOn 1 u X Y)
    (hTr:Flow.ExactTransportOn 1 μ μ₀ X)
    (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume)
    (hPos:∀ᵐx∂(volume:Measure Plane),0≤μ₀ x) (hMass:(∫x:Plane,μ₀ x)=1)
    (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
    MemLp (μ t) 1 volume ∧ MemLp (μ t) ⊤ volume ∧
      (∀ᵐx∂(volume:Measure Plane),0≤μ t x) ∧ (∫x:Plane,μ t x)=1 := by
  have hp:=ActiveTransportTransfer.properties_of_original_transport (hF.inverse_at t ht)
    (hTr t ht) (memLp_one_iff_integrable.mp h1) hPos
  exact ⟨(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hF hTr h1 t ht).1,
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hF hTr hTop t ht).1,hp.2.1,hp.2.2.trans hMass⟩

/-- All fixed-observable geometric hypotheses are derived on the SAME
retained original solutions. Cgap is chosen before this hierarchy threshold. -/
theorem eventually_on_retained (b:Settings) (hGeom:OriginalDonorScaleChoice.Admissible b.q b.rn b.ap b.δ)
    (hC:1≤b.C) (hh:0<b.hStar) (hhMax:b.hStar≤1/16)
    (hEnt:∀i:Fin 2,0≤b.ent i) (hArc:0≤b.P.Tplus)
    (hc:b.c≤1/4) (hB:b.B≤HierarchyQuietUnstableFacesC1.referenceConstant (2*b.C))
    (Cgap:ℝ) (hGap:0<Cgap) :
    ∀ᶠL:ℝ in atTop,
    let s:=atScale b L
    ∀ {C₀ ε η:ℝ}(degrees:Finset ℕ),QuietNumericalData s.q L s.B ε s.δ s.rn η (2*s.C) degrees→
    HierarchyAllQuietOtherStopsC1.GenericOtherStopsData s.q L C₀ s.c s.δ s.rn s.C→
    ∀ {N:ℕ}{hq₀:1<s.q}(f:FiniteFamily s N hq₀),0<N→
    QuietData s.q L s.B s.δ s.rn s.C N f.quiet f.p→
    TriggeredHierarchyEulerParameterFamily.TagData f.p (s.u 0) f.triggered→
    LowerMatchingData s.q L s.B N f.p s.u f.quiet f.triggered→
    QuietPatchBudgetData s.q L s.δ s.rn (2*s.C) N (f.quiet f.p).vorticity
      (QuietHierarchyInitialCarrier.tag f.quiet f.p)→
    ∀Cb:ℝ,QuietStableData s.q L (2*s.C) Cb N (QuietHierarchyInitialCarrier.tag f.quiet f.p)→
    ∀(shoot:ℝ→ℝ){r:ℕ}{x:ℝ},Retained f shoot r x→
      s.Cs*OriginalSectionSchedule.duration s.q L 0 N<1/4→
    Geometry s.q L s.hStar Cgap N (f.tags (shoot x)) (positiveTime f shoot 0 x) := by
  let CV:=|HierarchySourceStableBoundC1.stableConstant (2*b.C)|
  filter_upwards [OriginalTerminalCentroidBounds.eventually_on_retained b hGeom hC hh hEnt hArc,
    eventually_paid (C:=b.C) hGeom.exponent hGeom.macro_le (by linarith only [hC])
      (by norm_num : (0:ℝ)<1/2) hh hGap,
    ReferenceBox.eventually_all_small (B:=|b.B|+CV) (ε:=b.hStar/4) hGeom.exponent
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (div_pos hh (by norm_num))]
    with L hTerminal hPaid hWidth
  let s:=atScale b L
  dsimp only
  intro C₀ ε η degrees hNum hGeneric N hq₀ f hN hQ hTag hLower hBudget Cb hStable shoot r x hTrace hSch
  let n:Fin (N+1):=⟨0,Nat.zero_lt_succ N⟩
  let μ:=f.tags (shoot x)
  let T:=positiveTime f shoot 0 x
  have hr32:s.rn≤1/32:=by change b.rn≤1/32;linarith only [hGeom.radius_le,hGeom.separation_le]
  have hQuiet:=OriginalQuietQuantitativeSupport.on_original_quiet hr32 hc hB degrees hNum hQ hBudget hGeneric
  have hTerm:=hTerminal f hN degrees hNum hQ hTag hLower hBudget Cb hStable
    (fun t ht=>⟨(hQuiet.2 n t ht).2.1,(hQuiet.2 n t ht).2.2.2⟩) shoot hTrace hSch
  have hT:T∈Ioo (0:ℝ) (1/4):=hTerm.1
  have hUnit:T≤1:=hT.2.le.trans (by norm_num)
  have hT1:T∈Icc (0:ℝ) 1:=⟨hT.1.le,hUnit⟩
  have hTest:=tested_at_zero f shoot hTrace hGeom.radius_pos.le
  have hRefs:=OriginalAmplificationReference.both f hGeom.exponent hNum.1 hNum.2.1
    hGeom.macro_pos.le hGeom.macro_le hUnit hQ hTag hTest
  have hRef (mode:Fin 2):OriginalAmplificationReference.Bounds s.q L s.δ T N
      (f.vorticities (shoot x) mode) (μ mode):=by
    fin_cases mode
    · exact ⟨hRefs.1.1,fun t ht=>hRefs.1.2 t ⟨ht.1,ht.2.trans hUnit⟩⟩
    · exact hRefs.2
  have hQF:=QuietHierarchyFiniteTagDataC1.properties hQ.2.1 hQ.2.2.2.2.2.2.2.2.1 f.p
  have hTF:=TriggeredHierarchyFiniteTagDataC1.properties f.p (s.u 0) hTag (shoot x)
  have hNow (mode:Fin 2)(t:ℝ)(ht:t∈Icc (0:ℝ) T)(j:ℕ)(hj:j≤N)(i:Fin 4):
      MemLp (μ mode j i t) 1 volume ∧ MemLp (μ mode j i t) ⊤ volume ∧
      (∀ᵐy∂(volume:Measure Plane),0≤μ mode j i t y) ∧ (∫y:Plane,μ mode j i t y)=1:=by
    have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hUnit⟩
    fin_cases mode
    · have hp:=hQF.2.2.2.2.2.2.1 j hj i
      exact probability_at hQF.1 (hQF.2.2.2.2.2.1 j i) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 t ht1
    · have hp:=hTF.2.2.2.2.2.2.1 j hj i
      exact probability_at hTF.1 (hTF.2.2.2.2.2.1 j i) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 t ht1
  have hCar (mode:Fin 2)(t:ℝ)(ht:t∈Icc (0:ℝ) T)(j:ℕ)(hj:j≤N)(i:Fin 4):
      ∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall
        (TransportedCanonicalReference.reference 1 (f.vorticities (shoot x) mode) t+(R L j:Plane))
        (s.δ*R L j)→μ mode j i t y=0:=by
    exact (SourceEssentialSupport.ae_zero_outside (hNow mode t ht j hj i).1.aestronglyMeasurable
      (hNow mode t ht j hj i).2.2.1).mono (fun y hy hout=>hy
        (fun hin=>hout (((hRef mode).2 t ht).2.2 j hj i hin)))
  have hLocal (mode:Fin 2):=localization hPaid.1.le hGeom.macro_pos.le hUnit hPaid.2.1 hPaid.2.2.1
    (hRef mode) (hNow mode)
  have hRaw:=terminal_at f shoot hTrace hArc hSch
  have hBox (mode:Fin 2):axes s.q L 0 (μ mode) T∈SourceQuietChartClosure.sourceBox:=by
    fin_cases mode
    · exact interior_subset (hQ.2.2.2.2.2.2.2.2.2.2 T ⟨hT.1.le,hUnit⟩ n).1
    · exact interior_subset ((hRaw.2.2.2.2 (0:Fin (0+1))).2.2.2)
  have hCoords (mode:Fin 2):=physical_coordinates (μ mode) T
    (fun i=>(hNow mode T ⟨hT.1.le,le_rfl⟩ 0 (Nat.zero_le N) i).2.1)
    (fun i=>⟨_,_,hCar mode T ⟨hT.1.le,le_rfl⟩ 0 (Nat.zero_le N) i⟩) (hBox mode)
  have hw:0≤ReferenceBox.width s.q L 0:=add_nonneg
    (mul_nonneg (tau_pos s.q L 0).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hCoeff (a:ℝ)(ha:a≤|b.B|+CV):a*ReferenceBox.width s.q L 0≤s.hStar/4:=
    (mul_le_mul_of_nonneg_right ha hw).trans (hWidth.2 0).le
  have hUQ:|unstable s.q L 0 (μ 0) T|≤s.hStar/4:=by
    have hm:QuietHierarchyEulerParameterFamily.normalizedCenters f.quiet f.p T n=
        (fun i=>center (density (d s.q L 0) 1 (μ 0 0 i T))):=by
      funext i
      have hM:=((hBudget n T 0 (by simpa only [time,mul_zero,add_zero] using hT1)).1 i).2.2.1
      change _=center (density (d s.q L 0) 1 (μ 0 0 i T))
      have hM':center (density (d s.q L 0) 1 (μ 0 0 i T))=(d s.q L 0)⁻¹ •center (μ 0 0 i T):=by
        simpa [time,SourceNormalizationExteriorC1.components,n,μ,FiniteFamily.tags] using hM
      rw [hM']
      simp only [QuietHierarchyEulerParameterFamily.normalizedCenters,QuietHierarchyEulerParameterFamily.radii,
        CorrectedEnergyStatic.center,μ,FiniteFamily.tags,ite_true,QuietHierarchyInitialCarrier.tag,dif_pos (Nat.zero_le N),n]
      rfl
    have hU:=hQ.2.2.2.2.2.2.2.2.2.1 T ⟨hT.1.le,hUnit⟩ n
    change |ContinuousUnstableObservable.value (CenteredChart.axesCLM
      (QuietHierarchyEulerParameterFamily.normalizedCenters f.quiet f.p T n)).1|≤_ at hU
    rw [hm] at hU
    exact hU.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hw).trans
      (hCoeff |b.B| (by linarith only [abs_nonneg (HierarchySourceStableBoundC1.stableConstant (2*b.C))])))
  have hVQ:|stable s.q L 0 (μ 0) T|≤s.hStar/4:=by
    have hV:=(hStable 0 (Nat.zero_le N) T ⟨hT.1.le,hUnit⟩).1
    have hEq:stable s.q L 0 (μ 0) T=ActualSaddle.V (axes s.q L 0 (μ 0) T).1.1 (axes s.q L 0 (μ 0) T).1.2:=
      (SourceQuietChartPaths.coordinates (hBox 0)).2.1
    rw [hEq]
    exact hV.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hw).trans
      (hCoeff CV (by linarith only [abs_nonneg b.B])))
  obtain ⟨J,hx,hState⟩:=hTrace 0 (Nat.zero_le r)
  have hCurrent:=current f shoot (Nat.zero_le N) hx hState (hEnt _) hTag
  have hCore (mode:Fin 2)(t:ℝ)(ht:t∈Icc (0:ℝ) T)(i:Fin 4):
      CoreAt s.q L (s.C*(2:ℝ)^(2/5:ℝ)) 0 (μ mode 0 i t):=by
    fin_cases mode
    · exact (hQuiet.2 n t ⟨ht.1,ht.2.trans hUnit⟩).1 i
    · exact hCurrent t ht i
  have hMax:2*s.hStar≤1/8:=by change 2*b.hStar≤1/8;linarith only [hhMax]
  unfold Geometry
  dsimp only
  refine ⟨hT,?_,?_,?_,(hLocal 1 T ⟨hT.1.le,le_rfl⟩).1,?_,?_⟩
  · intro mode
    rw [(hCoords mode).2.2.1,(hCoords mode).2.2.2.1,(hCoords mode).2.2.2.2.1]
    have h:=(hTerm.2.2 mode)
    exact ⟨h.2.2.1,h.1.trans hMax,h.2.1.trans hMax,h.2.2.2.2⟩
  · rw [(hCoords 1).2.2.2.1,(hCoords 0).2.2.2.1]
    exact hTerm.2.1
  · rw [(hCoords 0).2.2.2.2.2]
    exact max_le hUQ hVQ
  · intro mode t ht i
    have hc:=hCore mode t ht i
    have hRad:=hPaid.2.2.2 0
    refine ⟨?_,hc.2.trans (Metric.closedBall_subset_closedBall hRad)⟩
    exact hc.1.mono (fun y hy hout=>hy (fun hin=>hout (Metric.closedBall_subset_closedBall hRad hin)))
  · intro mode t ht j hj hj0 i
    exact (hLocal mode t ht).2 j hj hj0 i

end EulerLean.Patch.OriginalFiniteObservableRows

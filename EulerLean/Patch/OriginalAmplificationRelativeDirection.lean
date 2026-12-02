import EulerLean.Patch.OriginalAmplificationActualDirection
import EulerLean.Patch.OriginalMeasuredRelativePhaseFamily

/-! The phase of the next receiver on the original measured family.
Its quiet witness, both physical clocks and the angle of the centroid
line all belong to that same Euler evolution and original parameter. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalAmplificationRelativeDirection
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open OriginalAmplificationState OriginalAmplificationAdvance OriginalAmplificationMeasuredArc
open OriginalAmplificationActualDirection OriginalFixedOrdinaryArcFamily OriginalReceiverStoppedCharts
open OriginalMeasuredDirection OriginalMeasuredRelativePhaseFamily MaterialReceiverSectionPhase
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialComparisonC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedAngularPatchC1 HierarchyQuietSelectedStableRateC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchySourceCurrentWeightedDefectC1 SourceNormalizationJetsC1
open scoped Topology ENNReal

/-- Convert the unit-interval physical quiet witness to the globally
anchored quiet chart used by the finite shooting construction. -/
theorem quiet_lift_of_witness {q L δ C Cres:ℝ} {k N:ℕ} {φ:ℝ→ℝ} {Ω:ℝ→Plane→ℝ}
    {μ:ℕ→Fin 4→ℝ→Plane→ℝ} (h:PhaseWitnessData q L δ 0 (1/tau q L k) C Cres k N Ω μ φ)
    (hBox:∀t∈Icc (0:ℝ) 1,axes q L k μ t∈SourceQuietChartClosure.sourceBox) : QuietLift q L k μ φ :=by
  let τ:=tau q L k
  have hτ:0<τ:=tau_pos _ _ _
  have hEnd:(0:ℝ)+τ*(1/τ)=1:=by rw [zero_add,mul_one_div_cancel hτ.ne']
  obtain ⟨_,_,_,hac,hc,_,hz,_,_,_,_,_,_,_,_,hInv,_⟩:=h
  change AbsolutelyContinuousOnInterval φ 0 (0+τ*(1/τ)) at hac
  change ContinuousOn φ (Icc 0 (0+τ*(1/τ))) at hc
  rw [hEnd] at hac hc
  refine ⟨hac,hc,hz,?_⟩
  intro t ht
  have hTime:time 0 τ (t/τ)=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hNative:t/τ∈Icc (-(0/τ)) (1/τ):=by
    simpa only [zero_div,neg_zero,Set.mem_Icc] using And.intro (div_nonneg ht.1 hτ.le) (div_le_div_of_nonneg_right ht.2 hτ.le)
  have hv:=hInv (t/τ) hNative
  let γ:=axes q L k μ t
  let γn:=CenteredChart.axesCLM (fun i=>ClusterCorrectedTransport.centers
      (SourceNormalizationExteriorC1.components 0 τ (d q L k) (μ k)) i (t/τ))
  change γn=FullChartSmooth.inverseTuple
    ((Intrinsic.A γn.1.1 γn.1.2,ActualSaddle.U γn.1.1 γn.1.2,ActualSaddle.V γn.1.1 γn.1.2),(φ (time 0 τ (t/τ)),γn.2)) at hv
  have hγ:γn=γ:=by
    simp only [γn,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,hTime,γ,axes]
  rw [hγ,hTime] at hv
  have hCoord:=SourceQuietChartPaths.coordinates (hBox t ht)
  change γ=FullChartSmooth.inverseTuple ((Intrinsic.A γ.1.1 γ.1.2,ContinuousUnstableObservable.value γ.1,
    CanonicalQuietStopMonitorsC1.stableValue γ.1),(φ t,γ.2))
  rw [hCoord.1,hCoord.2.1]
  exact hv

def Matched {s:Settings} {N:ℕ} {hq₀:1<s.q} (f:FiniteFamily s N hq₀) (ψ:ℝ→ℝ) (k:ℕ)
    (sout φ θRef:ℝ→ℝ) : Prop :=
  let n:=k+1
  let tout:=fun x=>time (positiveTime f ψ n x) (tau s.q s.L n) (sout x)
  let rel:=fun x=>relative (f.tags (ψ x) 1) k (tout x) (θRef x) φ
  QuietLift s.q s.L k (QuietHierarchyInitialCarrier.tag f.quiet f.p) φ ∧
  Continuous θRef ∧ Continuous rel ∧
    (∀x,|rel x-(outgoingConstant s.P.Ta s.hStar s.P.rotation+Real.pi/4-tout x/tau s.q s.L n-tout x/tau s.q s.L k)|≤1/256) ∧
    Represents (k:=k) f ψ θRef

theorem eventually_matched (b:Settings) {a Cb Cevt:ℝ}
    (hGeom:OriginalDonorScaleChoice.Admissible b.q b.rn b.ap b.δ) (hC:1≤b.C) (hh:0<b.hStar)
    (hh₁:b.hStar≤1/32) (he:0≤b.ent 0) (hP:ReferenceData b.hStar b.K b.ap b.rn a b.u b.P) :
    ∃ bound>0,∀ᶠ L:ℝ in atTop,let s:=atScale b L
    ∀ {N k:ℕ} {hq₀:1<s.q} (f:FiniteFamily s N hq₀),k+1<N →
    ∀ {ε η arcTarget:ℝ} (degrees:Finset ℕ),QuietNumericalData s.q L s.B ε s.δ s.rn η (2*s.C) degrees →
    QuietData s.q L s.B s.δ s.rn s.C N f.quiet f.p →
    TriggeredHierarchyEulerParameterFamily.TagData f.p (s.u 0) f.triggered →
    LowerMatchingData s.q L s.B N f.p s.u f.quiet f.triggered →
    InitialMeanData s.q L s.B N f.p s.u f.triggered →
    InitialComparisonData s.q L s.B N f.p s.u f.quiet f.triggered →
    QuietPatchBudgetData s.q L s.δ s.rn (2*s.C) N (f.quiet f.p).vorticity (QuietHierarchyInitialCarrier.tag f.quiet f.p) →
    QuietStableData s.q L (2*s.C) Cb N (QuietHierarchyInitialCarrier.tag f.quiet f.p) →
    QuietOffsetGrowthData s.q L Cevt N (QuietHierarchyInitialCarrier.tag f.quiet f.p) →
    ∀ ψ sout:ℝ→ℝ,arcTarget≤bound → s.Cs*OriginalSectionSchedule.duration s.q L (k+1) N≤1 →
    ArcFamily f ψ k arcTarget sout → ∃ φ θRef:ℝ→ℝ,Matched f ψ k sout φ θRef :=by
  obtain ⟨_,_,hTa,_,hLong,_,hbTa,hEnd,_,_,_,_,_,_,hTime,hState,_⟩:=hP
  have hPlus:0≤b.P.Tplus:=(hTa.trans hLong).le
  have hCs:0≤b.Cs:=OriginalReceiverSectionSchedule.coefficient_nonneg he hPlus
  obtain ⟨_,_,_,_,_,_,_,_,hGet⟩:=on_measured_family
  obtain ⟨lim,hlim,hRun⟩:=hGet (B:=b.B) (c:=b.c) (Cfr:=b.Cfr) (sEnt:=b.sEnt) (K:=b.K) (Cevt:=Cevt) (Cb:=Cb)
    hGeom.exponent hGeom.macro_pos hGeom.macro_le hGeom.radius_pos hGeom.radius_le hGeom.separation_pos hGeom.separation_le
    hC (⟨by linarith only [hh],by linarith only [hh₁]⟩:b.hStar∈Icc (-(1:ℝ)/16) (1/16)) hCs b.P hPlus hEnd.le hState hTime.le
  refine ⟨lim,hlim,?_⟩
  filter_upwards [hRun] with L hNow
  let s:=atScale b L
  dsimp only
  intro N k hq₀ f hk ε η arcTarget degrees hNum hQ hTag hLower hMean hComp hBudget hStable hGrowth ψ sout hlim' hUnit hArc
  let n:=k+1
  let ta:=positiveTime f ψ n
  obtain ⟨hψ,hta,hsout,_,hRows⟩:=hArc
  obtain ⟨φ,θ,hQuiet,_,_,hRef,hRel,hLaw⟩:=hNow degrees hNum hk f.p s.u f.quiet f.triggered hQ hTag hLower
    hMean hComp hBudget hStable hGrowth ψ ta sout hψ hta hsout (by
      intro x
      obtain ⟨ht,hH,hD,hW,_,hFull,hSo,hRad,_,_,_,hCost,hEntry,_⟩:=hRows x
      exact ⟨ht,hH.trans hUnit,⟨(sub_nonneg.mpr hbTa.le).trans hSo.1.le,hSo.2.le⟩,hCost,hRad,hD,hW,
        OriginalMeasuredPhaseInputs.arc_mono hlim' hFull,hEntry⟩)
  refine ⟨φ,fun x=>outgoingAngle (θ x) (ta x/tau s.q L n) s.P.rotation,?_,hRef,hRel,fun x=>(hLaw x).1,fun x=>(hLaw x).2⟩
  exact quiet_lift_of_witness hQuiet (fun t ht=>interior_subset
    (hQ.2.2.2.2.2.2.2.2.2.2 t ht ⟨k,Nat.lt_succ_of_le (Nat.lt_of_succ_lt hk).le⟩).1)

end EulerLean.Patch.OriginalAmplificationRelativeDirection

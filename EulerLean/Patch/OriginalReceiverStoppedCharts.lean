import EulerLean.Patch.ActualReceiverShapeBounds
import EulerLean.Patch.HierarchyQuietSourcePhasesC1
import EulerLean.Patch.MaterialAdjacentLineFromTags
import EulerLean.Scales.SourceMeanConfinementSmall

/-! Receiver shape paths and the quiet lifted phase are taken from the
original four-disk histories on the same physical stop. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalReceiverStoppedCharts
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchySourceCurrentWeightedDefectC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- A physical-time quiet lift from the original circular disks,
fixed on all of [0,1] before choosing a donor or an entry section. -/
def QuietLift (q L : ℝ) (k : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (φ : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval φ 0 1 ∧ ContinuousOn φ (Icc (0:ℝ) 1) ∧ φ 0=0 ∧
  ∀ t ∈ Icc (0:ℝ) 1, axes q L k μ t=FullChartSmooth.inverseTuple
    (ActualReceiverShapeBounds.state q L k μ t,(φ t,offset q L k μ t))

theorem quiet_lift {q L B δ rn C : ℝ} {N : ℕ} {hq₀ : 1 < q}
    {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p : Parameters q L B N} (hQuiet : QuietData q L B δ rn C N eQ p)
    (hWidth : ∀ j : ℕ, B*ReferenceBox.width q L j < 1/16) (k : Fin (N+1)) :
    ∃ φ : ℝ → ℝ, QuietLift q L k (QuietHierarchyInitialCarrier.tag eQ p) φ := by
  let μ := QuietHierarchyInitialCarrier.tag eQ p
  let μ₀ := QuietHierarchyInitialCarrier.initialTag q L B p
  have hk := Nat.le_of_lt_succ k.isLt
  obtain ⟨hF,hΩ,h1,hTop,_,hTr,hP,_⟩ := QuietHierarchyFiniteTagDataC1.properties
    hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 p
  have hInit : axes q L k μ 0=FullChartSmooth.inverseTuple ((1,p.val k,0),(0,0)) := by
    simpa only [axes,μ,QuietHierarchyInitialCarrier.tag,dif_pos hk,QuietHierarchyEulerParameterFamily.radii] using
      (QuietHierarchyInitialDataC1.actual_initial_chart hQuiet.2.1 hWidth p k).2.1
  have hBox (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : axes q L k μ t ∈ SourceQuietChartClosure.sourceBox :=
    interior_subset (hQuiet.2.2.2.2.2.2.2.2.2.2 t ht k).1
  have hPhase := CanonicalQuietSourcePhaseC1.source_data (T:=1) (tin:=0) (τ:=1) (S:=1)
    zero_lt_one (d_pos q L k) zero_lt_one zero_lt_one le_rfl (by norm_num) hF hΩ h1 hTop
    (μ k) (μ₀ k) (hTr k) (fun i => (hP k hk i).1) (fun i => (hP k hk i).2.1)
    (fun i => (hP k hk i).2.2.2.2.1) (fun i => (hP k hk i).2.2.2.2.2)
    (p.val k) ((p.property k).trans (hWidth k).le) (by simpa only [time,one_mul,zero_add,axes] using hInit)
    (fun s hs => by simpa only [time,one_mul,zero_add,axes] using hBox s hs)
  simp only [time,one_mul,zero_add] at hPhase
  obtain ⟨_,_,_,φ,hAC,hC,hZero,_,_,hChart,_⟩ := hPhase
  refine ⟨φ,hAC,hC,hZero,?_⟩
  intro t ht
  obtain ⟨hU,hV,_⟩ := SourceQuietChartPaths.coordinates (hBox t ht)
  change axes q L k μ t=FullChartSmooth.inverseTuple
    ((action q L k μ t,ContinuousUnstableObservable.value (axes q L k μ t).1,
      CanonicalQuietStopMonitorsC1.stableValue (axes q L k μ t).1),(φ t,offset q L k μ t))
  rw [hU,hV]
  exact hChart t ht

/-- The stopped carrier around the canonical reference gives the actual
raw monitor needed by the triggered shape equations, also on any shorter
physical interval. -/
theorem macro_on_prefix {q L B δ T Tg : ℝ} {N : ℕ} {hq₀ : 1 < q}
    (hδ : 0 ≤ δ) (hT : 0 < T) (hT1 : T ≤ 1) (hg : 0 < Tg) (hgT : Tg ≤ T)
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ : ℝ) :
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let F := IntervalContinuousFlow.forward 1 (fun s => canonicalVelocity (Ω s))
    let Z := TransportedCanonicalReference.reference 1 Ω
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μ j i t x=0) →
    (∀ t ∈ Icc (0:ℝ) Tg, ∀ j ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ t => Z t+(R L j:Plane)) t ≤ δ*R L j) ∧
    (∀ t ∈ Icc (0:ℝ) Tg, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (TransportedCanonicalReference.reference Tg Ω t+(R L j:Plane)) (δ*R L j) → μ j i t x=0) := by
  dsimp only
  intro hMacro
  obtain ⟨hF,hΩ,h1,hTop,_,hTr,hP,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
  have hRef := TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT hT1 hF hΩ h1 hTop
  have hRefG := TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hg (hgT.trans hT1) hF hΩ h1 hTop
  have htime {t : ℝ} (ht : t ∈ Icc (0:ℝ) Tg) : t ∈ Icc (0:ℝ) T := ⟨ht.1,ht.2.trans hgT⟩
  constructor
  · intro t ht j hj
    have hReg := CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L j) hF hΩ h1 hTop
      (TriggeredHierarchyFiniteTagDataC1.tag p v e ψ j) (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ j)
      (hTr j) (fun i => (hP j hj i).1) (fun i => (hP j hj i).2.1)
      (fun i => (hP j hj i).2.2.1) (fun i => (hP j hj i).2.2.2.1)
      (fun i => (hP j hj i).2.2.2.2.1) (fun i => (hP j hj i).2.2.2.2.2) (R L j:Plane)
    apply (hReg.2.2.2.2.2.1 t ⟨ht.1,(htime ht).2.trans hT1⟩ _ (mul_nonneg hδ (R_pos L j).le)).mpr
    rw [←hRef t (htime ht)]
    exact hMacro t (htime ht) j hj
  · intro t ht j hj i
    rw [hRefG t ht,←hRef t (htime ht)]
    exact hMacro t (htime ht) j hj i

/-- The true stopped shape lies in the small saddle box. -/
theorem state_mem {q L : ℝ} {k : ℕ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} {t : ℝ}
    (hBox : axes q L k μ t ∈ SourceQuietChartClosure.sourceBox) :
    ActualReceiverShapeBounds.state q L k μ t ∈ smallSaddleBox := by
  obtain ⟨_,_,hA,hU,hV,_⟩ := SourceQuietChartPaths.coordinates hBox
  change |action q L k μ t-1| ≤ 1/16 at hA
  change |unstable q L k μ t| ≤ 1/16 at hU
  change |stable q L k μ t| ≤ 1/16 at hV
  change (action q L k μ t,unstable q L k μ t,stable q L k μ t) ∈ smallSaddleBox
  refine ⟨?_,?_,?_⟩ <;> constructor <;>
    linarith only [(abs_le.mp hA).1,(abs_le.mp hA).2,(abs_le.mp hU).1,(abs_le.mp hU).2,
      (abs_le.mp hV).1,(abs_le.mp hV).2]

def shapeCost (C : ℝ) : ℝ :=
  |HierarchySourceActionIntegralC1.actionConstant (2*C)|+|HierarchySourceStableBoundC1.stableConstant (2*C)|

/-- Both original physical paths satisfy the chart and shape bounds
on every event-time prefix. The action keeps the full inherited age. -/
theorem on_event {q L B δ rn C ε η T te S : ℝ} (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hrn : 0 < rn) (hrnmax : rn ≤ 1/16) (hC : 1 ≤ C) (hT : 0 < T) (hT1 : T ≤ 1)
    (degrees : Finset ℕ) (hNumeric : QuietNumericalData q L B ε δ rn η (2*C) degrees)
    {N : ℕ} {hq₀ : 1 < q} {eQ : ∀ p : Parameters q L B N,
      LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p : Parameters q L B N} {u : ℝ → VortexState}
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hQuiet : QuietData q L B δ rn C N eQ p) (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e)
    (hLower : LowerMatchingData q L B N p u eQ e) (ψ : ℝ) (n : Fin (N+1)) (hn : (n:ℕ) < N)
    (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : te+tau q L n*S ≤ T) :
    let τ := tau q L n
    let w := ReferenceBox.width q L n
    let μ := fun (h : Fin 2) => if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let Ω := (e ψ).vorticity
    let F := IntervalContinuousFlow.forward 1 (fun t => canonicalVelocity (Ω t))
    let Z := TransportedCanonicalReference.reference 1 Ω
    let pₑ := fun h s => ActualReceiverShapeBounds.state q L n (μ h) (time te τ s)
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ t => Z t+(R L j:Plane)) t ≤ δ*R L j) →
    (∀ t ∈ Icc (0:ℝ) T, axes q L n (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) T, SourceSupportRadiusContinuity.rawRadius (μ₀ n) F
      (centers (μ 1 n)) t ≤ d q L n*(rn/2)) →
    (∀ t ∈ Icc (0:ℝ) T, (∑ i : Fin 4, variance (μ 1 n i t)) ≤ 8*C*(a q L n)^2) →
    (∀ h, ContinuousOn (pₑ h) (Icc (0:ℝ) S) ∧ MapsTo (pₑ h) (Icc (0:ℝ) S) smallSaddleBox) ∧
    ∀ s ∈ Icc (0:ℝ) S, |(pₑ 0 s).2.1| ≤ |B| *w ∧
      |(pₑ 1 s).1-1| ≤ shapeCost C*w*(te/τ+s) ∧ |(pₑ 1 s).2.2| ≤ shapeCost C*w := by
  dsimp only
  intro hMacro hBox hCore hVar
  let τ := tau q L n
  let w := ReferenceBox.width q L n
  have hτ : 0 < τ := tau_pos q L n
  have hw : 0 ≤ w := add_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have ht {s : ℝ} (hs : s ∈ Icc (0:ℝ) S) : time te τ s ∈ Icc (0:ℝ) T :=
    ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  obtain ⟨_,hCont,hAbs⟩ := ActualReceiverShapeBounds.on_original_history hq hδ hδmax hrn hrnmax hC hT hT1
    degrees hNumeric hQuiet he hLower ψ n hn hMacro hBox hCore hVar
  constructor
  · intro h
    refine ⟨hCont te S hte hS hEnd h,?_⟩
    intro s hs
    apply state_mem
    fin_cases h
    · exact interior_subset (hQuiet.2.2.2.2.2.2.2.2.2.2 _ ⟨(ht hs).1,(ht hs).2.trans hT1⟩ n).1
    · exact hBox _ (ht hs)
  · intro s hs
    obtain ⟨hA,hV,hQ⟩ := hAbs _ (ht hs)
    have hAge : time te τ s/τ=te/τ+s := by dsimp only [time]; field_simp
    rw [hAge] at hA
    have h0 : 0 ≤ te/τ+s := add_nonneg (div_nonneg hte hτ.le) hs.1
    refine ⟨hQ,hA.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hw) h0),
      hV.trans (mul_le_mul_of_nonneg_right ?_ hw)⟩
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)

/-- All quiet numerical guards used by the original shape estimates
hold on every sufficiently large scale. This permits intersection with
the scale chosen by the same prepared outgoing family. -/
theorem eventually_numerical {q B C δ rn ε η₀ : ℝ} (hq : 3 ≤ q) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hrn : 0 < rn) (hrn1 : rn ≤ 1) (hε : 0 < ε) (hη : 0 < η₀) (degrees : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop, QuietNumericalData q L B ε δ rn η₀ C degrees := by
  have hChi : 0 ≤ HierarchySourceMidpointScaleC1.offsetConstant C := (sq_nonneg _).trans (le_max_right _ _)
  have hVars : ∀ᶠ L : ℝ in atTop, ∀ m ∈ degrees, varianceMarginSup q L m < ε :=
    (eventually_all_finset degrees).mpr (fun m _ => (varianceMarginSup_tendsto hq m).eventually (gt_mem_nhds hε))
  filter_upwards [eventually_scale_admissible hq,SourceEtaSmall.eventually_all_small hq
      (lt_min hη (half_pos hrn)),ConcentricMarginParameters.eventually_margin hδ 12,hVars,
    (distanceMarginSup_tendsto hq).eventually (gt_mem_nhds hε),
    (weighted_time_sum_tendsto hq).eventually (gt_mem_nhds hε),
    ReferenceBox.eventually_all_small hq (abs_nonneg B) (by norm_num : (0:ℝ)<1/16),
    SourceMeanConfinementSmall.eventually_all_small hq hChi hC (show 0 < δ/4 by positivity)]
    with L hScale hEta hMargin hVar hDist hTime hBox hCost
  have hL := hEta.1.le
  have hd (j : ℕ) := NonselfCentroidBallSpatial.d_le_h_mul_radius hq hL j
  have hMacro (j : ℕ) : 6*d q L j ≤ δ*R L j := by
    have hHr := mul_le_mul_of_nonneg_right hMargin (R_pos L j).le
    linarith only [hd j,hHr]
  refine ⟨hScale.1,hScale.2,fun j => ⟨(hEta.2 j).1,(hEta.2 j).2.1.trans_le (min_le_left _ _),(hEta.2 j).2.2⟩,
    fun j => (hEta.2 j).2.1.trans_le (min_le_right _ _),?_,(lemma_3_1 hq hScale.1 hScale.2).1,hVar,hDist,hTime,?_,?_,?_⟩
  · intro j
    have hD := mul_le_of_le_one_right (d_pos q L j).le hrn1
    linarith only [hD,hMacro j,d_pos q L j]
  · intro j
    have hw := add_nonneg (mul_nonneg (tau_pos q L j).le (Real.rpow_nonneg (h_pos L).le (beta q))) (sq_nonneg (eta q L j))
    exact (mul_le_mul_of_nonneg_right (le_abs_self B) hw).trans_lt (hBox.2 j)
  · intro j
    have ha : a q L j ≤ d q L j := mul_le_of_le_one_right (d_pos q L j).le (hEta.2 j).2.2.le
    linarith only [ha,hMacro j]
  · intro j
    have hh := hCost.2 j
    rw [←SourceMeanConfinementSmall.physical_cost_div_radius] at hh
    refine ⟨?_,?_⟩
    · have h := (div_lt_iff₀ (R_pos L j)).mp hh
      linarith only [h]
    · have hD := mul_le_mul_of_nonneg_right hrn1 (d_pos q L j).le
      nlinarith only [hD,hMacro j]

end EulerLean.Patch.OriginalReceiverStoppedCharts

import EulerLean.Patch.BootstrapFiniteMaterial
import EulerLean.Patch.Definition41
import EulerLean.Patch.SourceChartBootstrap

/-! Actual canonical finite tags discharge the §4.3 chart guards on the
same original-zero prefix. No concentration or desired derivative bound
is an input. The phase in the chart remains an original chart query. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapChartMaterial
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open HierarchySourceCurrentWeightedDefectC1
open scoped ENNReal Topology
variable {q L H : ℝ} {N : ℕ} {hq : 1<q}

theorem canonical_axes (h : Pair q L N hq) (h3 : 3≤q) (mode : Fin 2) (n : ℕ)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    axes q L n (canonicalTags h mode) t = axes q L n (tags h mode) t := by
  unfold axes
  congr 1
  funext i
  apply integral_congr_ae
  have he := ((on_unit h h3 mode).2.2 n i).2.2 t ht
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume:Measure Plane) (d_pos q L n).ne').ae he]
    with x hx
  simp only [CanonicalSpatialRescaling.density,hx]

theorem source_box_of_chart {C : BootstrapRegimeGeometry.Constants}
    {h : Pair q L N hq} {mode : Fin 2} {n : ℕ} {t : ℝ}
    (hU : 2*C.hStar≤1/16) (hδ : C.δstar≤1/16) (hb : InChart C h mode n t) :
    axes q L n (tags h mode) t ∈ SourceQuietChartClosure.sourceBox := by
  obtain ⟨⟨p,hp,he⟩,hUp,hVp,hUb,hVb,hAb,hξb⟩ := hb
  have hφ := inverseAngle_mem_Ioo ((p.1.2.1+p.1.2.2)/2) ((p.1.2.2-p.1.2.1)/2) hp.1.2
  have hθ : |p.2.1-p.2.1|≤Real.pi/8 := by simp only [sub_self,abs_zero];positivity
  have hOffsets := ForwardChart.source_phase_offsets p.2.1 p.2.1 _ hθ hφ
  have hParam : p∈LocalChart.parameterDomain p.2.1 := ⟨hp,hOffsets.1,hOffsets.2⟩
  have hh := congrArg Prod.fst (LocalChart.forward_inverseTuple_of_parameterDomain p.2.1 p hParam)
  have hVal : Intrinsic.A (FullChartSmooth.inverseTuple p).1.1 (FullChartSmooth.inverseTuple p).1.2=p.1.1 ∧
      ActualSaddle.U (FullChartSmooth.inverseTuple p).1.1 (FullChartSmooth.inverseTuple p).1.2=p.1.2.1 ∧
      ActualSaddle.V (FullChartSmooth.inverseTuple p).1.1 (FullChartSmooth.inverseTuple p).1.2=p.1.2.2 :=
    ⟨congrArg Prod.fst hh,congrArg (fun x=>x.2.1) hh,congrArg (fun x=>x.2.2) hh⟩
  have hA : Intrinsic.A (axes q L n (tags h mode) t).1.1 (axes q L n (tags h mode) t).1.2=p.1.1 := by
    rw [he]
    exact hVal.1
  have hUval : ActualSaddle.U (axes q L n (tags h mode) t).1.1 (axes q L n (tags h mode) t).1.2=p.1.2.1 := by
    rw [he]
    exact hVal.2.1
  have hVval : ActualSaddle.V (axes q L n (tags h mode) t).1.1 (axes q L n (tags h mode) t).1.2=p.1.2.2 := by
    rw [he]
    exact hVal.2.2
  have hξ : (axes q L n (tags h mode) t).2=p.2.2 := by
    rw [he]
    rfl
  have hA' := hAb.trans hδ
  have hU' := hUb.trans hU
  have hV' := hVb.trans hδ
  rw [hA] at hA'
  rw [hUval] at hU'
  rw [hVval] at hV'
  refine ⟨p,?_,?_,he⟩
  · exact ⟨by obtain ⟨h₁,h₂⟩:=abs_le.mp hA';constructor <;> linarith,
      by simpa only [mem_Icc,neg_div] using abs_le.mp hU',
      by simpa only [mem_Icc,neg_div] using abs_le.mp hV'⟩
  · exact hξ ▸ hξb.trans hδ

/-- Native geometry gives the genuine macro carrier for canonical tags,
without a new physical flow or a new centroid path. -/
theorem macro_carrier {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants}
    {r : Reference} {h : Pair q L N hq} (hb : Regime C B r h H) (mode : Fin 2)
    {t : ℝ} (ht : t∈Icc (0:ℝ) H) {k : ℕ} (hk : k≤N) (i : Fin 4) :
    ∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.closedBall (reference h mode t+(R L k:Plane)) (C.δloc*R L k) →
        canonicalTags h mode k i t x=0 := by
  obtain ⟨h3,_,_,_,hg,_⟩ := hb
  apply vanishes_off h3 mode k i ⟨ht.1,ht.2.trans hg.1.2⟩
  exact ((hg.2.2 mode k hk t ht).2.1 i).trans Metric.ball_subset_closedBall

/-- The four provisional patch quantities imply the summed physical
variance guard at its unchanged original scale. -/
theorem chart_variance {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants}
    {r : Reference} {h : Pair q L N hq} (hb : Regime C B r h H) (mode : Fin 2)
    {n : ℕ} (hn : n≤N) {t : ℝ} (ht : t∈Icc (0:ℝ) H)
    (hChart : inStage q L N n H C.hStar C.Rout (tags h) mode .chart t) :
    (∑ i:Fin 4,variance (canonicalTags h mode n i t)) ≤ 4*(2*C.Crot)*(a q L n)^2 := by
  obtain ⟨h3,_,_,_,hg,_⟩ := hb
  have ht1 : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hg.1.2⟩
  have hEach (i:Fin 4) : variance (canonicalTags h mode n i t)≤(2*C.Crot)*(a q L n)^2 := by
    have hp := (hg.2.2 mode n hn t ht).2.2.1 .chart hChart i
    have hv := (le_max_left _ _).trans hp
    have he := ((on_unit h h3 mode).2.2 n i).2.2 t ht1
    rw [(VarianceConcentration.variance_deficit_congr he (eta q L n)).1]
    exact (div_le_iff₀ (sq_pos_of_pos (a_pos q L n))).mp hv
  calc
    _ ≤ ∑ _i:Fin 4,(2*C.Crot)*(a q L n)^2 := Finset.sum_le_sum (fun i _=>hEach i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring

/-- The native open compact carrier scales to exactly cstar/32, rather
than silently widening the technical concentration radius. -/
theorem normalized_chart_carrier {C : BootstrapRegimeGeometry.Constants}
    {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}
    (hb : Regime C B r h H) (mode : Fin 2) {n : ℕ} (hn : n≤N)
    {t : ℝ} (ht : t∈Icc (0:ℝ) H)
    (hChart : inStage q L N n H C.hStar C.Rout (tags h) mode .chart t) (i : Fin 4) :
    ∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.ball (center (CanonicalSpatialRescaling.density (d q L n) 1
        (canonicalTags h mode n i t))) (C.cstar/32) →
      CanonicalSpatialRescaling.density (d q L n) 1 (canonicalTags h mode n i t) x=0 := by
  have hd := d_pos q L n
  obtain ⟨h3,hr,turn,hmatch,hg,hcomp⟩ := hb
  have ht1 : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hg.1.2⟩
  have hf := (on_unit h h3 mode).1
  have htr := ((on_unit h h3 mode).2.2 n i).1
  have hTop := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hf htr
    ((disk_properties h mode n i).1 ⊤) t ht1).1
  have hMacro := macro_carrier ⟨h3,hr,turn,hmatch,hg,hcomp⟩ mode ht hn i
  have hCenter := (SourceProbabilityMoments.centroid hd hTop hMacro).2.2
  have he := ((on_unit h h3 mode).2.2 n i).2.2 t ht1
  have hc : center (canonicalTags h mode n i t)=center (tags h mode n i t) :=
    integral_congr_ae (he.mono fun x hx=>congrArg (fun a:ℝ=>a • x) hx)
  have hCore := (hg.2.2 mode n hn t ht).2.2.2.1 (Or.inl hChart) i
  have hp := vanishes_off h3 mode n i ht1 hCore
  rw [←hc] at hp
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume:Measure Plane) hd.ne').ae hp] with x hx
  intro hout
  have hNot : d q L n • x∉Metric.ball (center (canonicalTags h mode n i t)) ((C.cstar/32)*d q L n) := by
    intro hin
    apply hout
    rw [Metric.mem_ball,dist_eq_norm,hCenter]
    have hh : d q L n • x-center (canonicalTags h mode n i t)=
        d q L n • (x-(d q L n)⁻¹ • center (canonicalTags h mode n i t)) := by
      rw [smul_sub,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    rw [Metric.mem_ball,dist_eq_norm,hh,norm_smul,Real.norm_of_nonneg hd.le,mul_comm (C.cstar/32)] at hin
    exact (mul_lt_mul_iff_of_pos_left hd).mp hin
  simp only [CanonicalSpatialRescaling.density,hx hNot,mul_zero]

/-- Both ordinary triggered and quiet disks have the SAME original
zero-phase chart initialization. The finest triggered disk is excluded. -/
theorem prepared_chart_disks {h : Pair q L N hq} {B0 ψ : ℝ} {v : VortexState}
    (hp : Prepared h B0 v ψ) {n : ℕ} (hn : n≤N) (mode : Fin 2)
    (hMode : mode=0 ∨ n<N) (hSmall : ∀ j:ℕ,B0*ReferenceBox.width q L j≤1/16) :
    ∃ Uinit:ℝ, |Uinit|≤1/16 ∧ ∀ i:Fin 4,
      initial h mode n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (a q L n)
        ((R L n:Plane)+d q L n • CenteredGeometry.configuration 1 Uinit 0 0 0 i) := by
  obtain ⟨p,hp⟩ := hp
  let j : Fin (N+1) := ⟨n,by omega⟩
  refine ⟨p.val j,(p.property j).trans (hSmall n),fun i=>?_⟩
  have he : h.initialCenters mode n i=QuietHierarchyEulerParameterFamily.centers q L B0 p (j,i) := by
    fin_cases mode
    · exact (hp j i).1
    · have hn' : n<N := hMode.resolve_left (by decide)
      have ht := (hp j i).2
      change h.initialCenters (1:Fin 2) n i = _
      simpa only [TriggeredHierarchyInitialData.centers,show (j:ℕ)≠N from hn'.ne,if_false,j] using ht
  apply Eventually.of_forall
  intro x
  simp only [initial,he,QuietHierarchyEulerParameterFamily.centers,TranslatedDiskLp.density,
    InitialClusterEnergy.translatedDensity,sub_eq_add_neg,j]

/-- The actual native chart supplies every input to the source stable,
action and offset proof and its original-zero raw defect estimate. -/
theorem shape_on_chart {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants}
    {r : Reference} {h : Pair q L N hq} (hb : Regime C B r h H)
    {B0 ψ : ℝ} {v : VortexState} (hp : Prepared h B0 v ψ)
    (hL : Real.log 8≤L) (hScale : Real.log 2≤3*alpha q*L)
    (hU : 2*C.hStar≤1/16) (hδstar : C.δstar≤1/16) (hcstar : C.cstar≤2)
    (hSmall : ∀ j:ℕ,B0*ReferenceBox.width q L j≤1/16)
    {T : ℝ} (hT : 0<T) (hTH : T≤H) {n : ℕ} (hn : n≤N) (mode : Fin 2)
    (hMode : mode=0 ∨ n<N)
    (hChart : ∀ t∈Icc (0:ℝ) T,inStage q L N n H C.hStar C.Rout (tags h) mode .chart t)
    (hMargin : 4*(d q L n*(C.cstar/32))<C.δloc*R L n) :
    SourceChartBootstrap.ShapeBounds q L (2*C.Crot) T n (canonicalTags h mode) ∧
      RawData q L (C.cstar/32) (2*C.Crot) T n (canonicalTags h mode) (h.evolution mode).vorticity := by
  have h3 := hb.1
  have hg := hb.2.2.choose_spec.2.1
  have hH : H∈Icc (0:ℝ) 1 := hg.1
  have hPos := hb.2.1.1
  have hδ : 0<C.δloc := hPos.1
  have hδmax : C.δloc≤1/64 := hPos.2.1.le
  have hrot : 0<C.Crot := hPos.2.2.2.2.2.2.2.2.1
  have hcs : 0<C.cstar := hPos.2.2.2.2.1
  have ht1 (t:ℝ) (ht:t∈Icc (0:ℝ) T) : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans (hTH.trans hH.2)⟩
  let Ω := (h.evolution mode).vorticity
  let Ω0 := SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters mode)
  let F := CanonicalRegularFlow.forward Ω
  let Y := CanonicalRegularFlow.inverse Ω
  have hAll := on_unit h h3 mode
  have hf := hAll.1.restrict hT.le (hTH.trans hH.2)
  have htr (k:ℕ) (_hk:k≤N) (i:Fin 4) := (hAll.2.2 k i).1.restrict (hTH.trans hH.2)
  have hμ (k:ℕ) (_hk:k≤N) (i:Fin 4) :=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hAll.2.2 k i).2.1 (hTH.trans hH.2)
  have hZ := (TransportedCanonicalReference.bounds
    (M:=(eLpNorm Ω0 1 volume).toReal+(eLpNorm Ω0 (ENNReal.ofReal q) volume).toReal)
    zero_lt_one (by linarith only [h3]) hAll.1 hAll.2.1
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1)
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤) le_rfl).1
  obtain ⟨Uinit,hUinit,hDisk⟩ := prepared_chart_disks hp hn mode hMode hSmall
  apply SourceChartBootstrap.shape_bounds hT (hTH.trans hH.2) h3 hL hScale hδ hδmax
    (by linarith only [hrot]) (div_pos hcs (by norm_num)) (by linarith only [hcstar]) hn hMargin
    hf (hAll.2.1.restrict (hTH.trans hH.2))
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤)
    (canonicalTags h mode) (initial h mode) htr
    (Eventually.of_forall fun x=>congrFun (initial_partition h mode) x)
    (fun k _ i=>(disk_properties h mode k i).1 1)
    (fun k _ i=>(disk_properties h mode k i).1 ⊤)
    (fun k _ i=>Eventually.of_forall (disk_properties h mode k i).2.1)
    (fun k _ i=>(disk_properties h mode k i).2.2.1)
    (fun k _ i=>(disk_properties h mode k i).2.2.2) hμ
    (reference h mode) hZ.continuous.continuousOn
    (fun t ht k hk i=>macro_carrier hb mode ⟨ht.1,ht.2.trans hTH⟩ hk i)
    (fun t ht=>chart_variance hb mode hn ⟨ht.1,ht.2.trans hTH⟩ (hChart t ht))
    (R L n:Plane) Uinit 0 hUinit hDisk
  · intro t ht
    rw [canonical_axes h h3 mode n (ht1 t ht)]
    exact source_box_of_chart hU hδstar ((hg.2.2 mode n hn t ⟨ht.1,ht.2.trans hTH⟩).2.2.2.2.1 (hChart t ht)).1
  · intro s hs i
    have ht : SourceNormalizationJetsC1.time 0 (tau q L n) s∈Icc (0:ℝ) T := by
      simp only [SourceNormalizationJetsC1.time,zero_add]
      exact ⟨mul_nonneg (tau_pos q L n).le hs.1,by simpa only [mul_comm] using (le_div_iff₀ (tau_pos q L n)).mp hs.2⟩
    exact normalized_chart_carrier hb mode hn ⟨ht.1,ht.2.trans hTH⟩ (hChart _ ht) i

/-- On the true native chart, canonical tags and the retained actual
real phase have exactly the same three shape coordinates. -/
theorem canonical_shape_parameters (h : Pair q L N hq) (h3 : 3≤q) (mode : Fin 2)
    (n : ℕ) (Φ : ℝ→ℝ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    {C : BootstrapRegimeGeometry.Constants} (hChart : InChart C h mode n t) :
    (action q L n (canonicalTags h mode) t,unstable q L n (canonicalTags h mode) t,
      stable q L n (canonicalTags h mode) t) =
    (HierarchyQuietSelectedLowerCoordinateC1.actualParameters q L (tags h mode) n Φ t).1 := by
  change (Intrinsic.A (axes q L n (canonicalTags h mode) t).1.1 (axes q L n (canonicalTags h mode) t).1.2,
    ContinuousUnstableObservable.value (axes q L n (canonicalTags h mode) t).1,
    CanonicalQuietStopMonitorsC1.stableValue (axes q L n (canonicalTags h mode) t).1)=_
  rw [canonical_axes h h3 mode n ht]
  exact Prod.ext rfl (Prod.ext hChart.2.1 hChart.2.2.1)

def nativeRate (h : Pair q L N hq) (n : ℕ) (te s : ℝ) : ℝ :=
  let t:=SourceNormalizationJetsC1.time te (tau q L n) s
  let p:=fun mode=> (action q L n (canonicalTags h mode) t,
    unstable q L n (canonicalTags h mode) t,stable q L n (canonicalTags h mode) t)
  SourceSaddleRateDifference.effectiveRate (p 1) (p 0)

def nativeDifference (h : Pair q L N hq) (n : ℕ) (te s : ℝ) : ℝ :=
  let t:=SourceNormalizationJetsC1.time te (tau q L n) s
  unstable q L n (canonicalTags h 1) t-unstable q L n (canonicalTags h 0) t

private theorem chart_past {C : BootstrapRegimeGeometry.Constants} {h : Pair q L N hq}
    {mode : Fin 2} {n : ℕ} {u t : ℝ} (hut : u≤t)
    (hChart : inStage q L N n H C.hStar C.Rout (tags h) mode .chart t) :
    inStage q L N n H C.hStar C.Rout (tags h) mode .chart u := by
  rcases hChart with he|⟨hn,hp⟩
  · exact Or.inl he
  · exact Or.inr ⟨hn,fun te he=>hut.trans (hp te he)⟩

/-- The native weighted supremum yields the actual early/late/terminal
scalar guards at the original event clock, with no independent phases
and no new assumption on the expanding comparison. -/
theorem current_weighted_guards {C : BootstrapRegimeGeometry.Constants}
    {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}
    (hb : Regime C B r h H) (hL : 0<L) {n : ℕ} (hn : n<N) :
    ∃ (Φ : BootstrapRegimeComparison.Phases n) (G : BootstrapRegimeComparison.Graphs n),
    ∀ {te S : ℝ}, outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
    0≤S → te+tau q L n*S≤H →
    inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (te+tau q L n*S) →
    let a:=nativeRate h n te
    let Δ:=nativeDifference h n te
    BootstrapRegimeComparison.At C B h n Φ G te (te+tau q L n*S) ∧
    (∀ s∈Icc (0:ℝ) S, BootstrapRegimeComparison.rate h te n Φ s=a s) ∧
    (∀ s∈Icc (0:ℝ) S,|unstable q L n (canonicalTags h 0)
      (SourceNormalizationJetsC1.time te (tau q L n) s)|≤C.BRef*ReferenceBox.width q L n) ∧
    (∀ s∈Icc (0:ℝ) S,|Δ s|≤C.hStar) ∧
    (∀ s∈Icc B.sEnt S,
      B.cw/2*epsilon q L n≤CurrentWeightedDifferenceIntegral.weight a s*Δ s ∧
      CurrentWeightedDifferenceIntegral.weight a s*Δ s≤2*B.Cw*epsilon q L n) ∧
    (B.sEnt≤S → Δ S≤C.hStar) := by
  obtain ⟨h3,hr,turn,hm,hg,hComp⟩ := hb
  obtain ⟨Φ,G,hCmp⟩ := hComp.2 n hn
  refine ⟨Φ,G,?_⟩
  intro te S he hS hEnd hChart
  dsimp only
  have hte := (section_mem (q:=q) (L:=L) (N:=N) (hStar:=C.hStar) (Rout:=C.Rout)
    hg.1.1 (tags h) (N-(n+1))).2 te (by simpa [outgoing,Nat.succ_le_iff.mpr hn] using he)
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) S) :
      SourceNormalizationJetsC1.time te (tau q L n) s∈Icc (0:ℝ) H :=
    ⟨add_nonneg hte.1 (mul_nonneg (tau_pos q L n).le hs.1),
      (add_le_add (le_refl te) (mul_le_mul_of_nonneg_left hs.2 (tau_pos q L n).le)).trans hEnd⟩
  have hChartAt (mode:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) S) :
      InChart C h mode n (SourceNormalizationJetsC1.time te (tau q L n) s) := by
    apply ((hg.2.2 mode n hn.le _ (hTime s hs)).2.2.2.2.1 _).1
    fin_cases mode
    · exact Or.inl rfl
    · exact chart_past (add_le_add (le_refl te) (mul_le_mul_of_nonneg_left hs.2 (tau_pos q L n).le)) hChart
  have hShape (mode:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) S) :=
    canonical_shape_parameters h h3 mode n (Φ (Fin.last n) mode)
      ⟨(hTime s hs).1,(hTime s hs).2.trans hg.1.2⟩ (hChartAt mode s hs)
  have hRate (s:ℝ) (hs:s∈Icc (0:ℝ) S) :
      BootstrapRegimeComparison.rate h te n Φ s=nativeRate h n te s := by
    exact congrArg₂ SourceSaddleRateDifference.effectiveRate (hShape 1 s hs).symm (hShape 0 s hs).symm
  have hD (s:ℝ) (hs:s∈Icc (0:ℝ) S) :
      (ReceiverFineWeightedIntegral.actualDifference q L te n (tags h) Φ s).1.2.1=
        nativeDifference h n te s := by
    unfold ReceiverFineWeightedIntegral.actualDifference nativeDifference
    change _-_ = _-_
    exact congrArg₂ (fun a b:ℝ=>a-b) (congrArg (fun p:ℝ×ℝ×ℝ=>p.2.1) (hShape 1 s hs)).symm
      (congrArg (fun p:ℝ×ℝ×ℝ=>p.2.1) (hShape 0 s hs)).symm
  have hWeight (s:ℝ) (hs:s∈Icc (0:ℝ) S) :
      CurrentWeightedDifferenceIntegral.weight (BootstrapRegimeComparison.rate h te n Φ) s=
        CurrentWeightedDifferenceIntegral.weight (nativeRate h n te) s := by
    unfold CurrentWeightedDifferenceIntegral.weight
    congr 2
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u∈Icc (0:ℝ) s := by simpa only [uIcc_of_le hs.1] using hu
    exact hRate u ⟨hu'.1,hu'.2.trans hs.2⟩
  have hAt (s:ℝ) (hs:s∈Icc (0:ℝ) S) :
      BootstrapRegimeComparison.At C B h n Φ G te (te+tau q L n*s) := by
    apply hCmp te _ (hTime s hs)
    exact ⟨hn,he,le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le hs.1),
      chart_past (add_le_add (le_refl te) (mul_le_mul_of_nonneg_left hs.2 (tau_pos q L n).le)) hChart⟩
  have hClock (s:ℝ) : (te+tau q L n*s-te)/tau q L n=s := by field_simp [(tau_pos q L n).ne'];ring
  have hDelta (s:ℝ) (hs:s∈Icc (0:ℝ) S) : |nativeDifference h n te s|≤C.hStar := by
    have hh := (hAt s hs).2.2.2.2.2.1
    simpa only [hClock,hD s hs] using hh
  refine ⟨hAt S ⟨hS,le_rfl⟩,hRate,?_,hDelta,?_,fun _=>(le_abs_self _).trans (hDelta S ⟨hS,le_rfl⟩)⟩
  · intro s hs
    have hQuiet := (hg.2.2 0 n hn.le _ (hTime s hs)).2.2.2.2.1 (Or.inl rfl)
    have hQ := hQuiet.2.2.2.2.1 rfl
    unfold unstable
    rw [canonical_axes h h3 0 n ⟨(hTime s hs).1,(hTime s hs).2.trans hg.1.2⟩]
    exact hQ
  · intro s hs
    have hs0 : 0≤s := (hComp.1.2.2.2.2.2.2.2.2.1.le).trans hs.1
    have hsS : s∈Icc (0:ℝ) S := ⟨hs0,hs.2⟩
    have ht := hAt s hsS
    have hLower := ht.2.2.2.2.2.2.2.2.2.2.1
    have hUpper := ht.2.2.2.2.2.2.1
    have ha : IntegrableOn (BootstrapRegimeComparison.rate h te n Φ) (Icc 0 s) := by
      simpa only [hClock] using ht.2.2.1
    have hCont : ContinuousOn (fun u=>(ReceiverFineWeightedIntegral.actualDifference q L te n (tags h) Φ u).1.2.1)
        (Icc 0 s) := by simpa only [hClock] using ht.2.2.2.1.fst.snd.fst
    have hSup := (ReceiverMaterialSupremum.norm_le_iff hs0 ha hCont).mp (le_refl _) s ⟨hs0,le_rfl⟩
    have hε := epsilon_pos hL q n
    have hUp : CurrentWeightedDifferenceIntegral.weight (BootstrapRegimeComparison.rate h te n Φ) s*
        |nativeDifference h n te s|≤2*B.Cw*epsilon q L n := by
      simp only [hClock,ReceiverMaterialSupremum.errors,
        ReceiverMaterialSupremum.components] at hUpper
      have hh : (ReceiverMaterialSupremum.weightedNorm (BootstrapRegimeComparison.rate h te n Φ) s
          (fun u=>(ReceiverFineWeightedIntegral.actualDifference q L te n (tags h) Φ u).1.2.1):ℝ)≤
          (2*B.Cw)*epsilon q L n := ((inv_mul_le_iff₀ hε).mp hUpper).trans_eq (mul_comm _ _)
      simpa only [Real.norm_eq_abs,hD s hsS] using hSup.trans hh
    constructor
    · have hl := hLower (by simpa only [hClock] using hs.1)
      simpa only [hClock,hD s hsS,hWeight s hsS] using hl
    · rw [←hWeight s hsS]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans hUp

/-- The true compact pre-entry contribution is paid by its original
short material clock. RawData here is the derived output of
shape_on_chart; no concentration or improved allowance is used. -/
theorem compact_unstable_dose {C : BootstrapRegimeGeometry.Constants}
    {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}
    (hb : Regime C B r h H) {T : ℝ} (hT : 0≤T) (hTH : T≤H) {n : ℕ} (hn : n≤N)
    (mode : Fin 2)
    (hChart : ∀ t∈Icc (0:ℝ) T,inStage q L N n H C.hStar C.Rout (tags h) mode .chart t)
    (hRaw : RawData q L (C.cstar/32) (2*C.Crot) T n (canonicalTags h mode) (h.evolution mode).vorticity) :
    ∀ z∈Icc (0:ℝ) (T/tau q L n),
      (∫ s in 0..z, |unstable q L n (canonicalTags h mode)
        (SourceNormalizationJetsC1.time 0 (tau q L n) s)|) ≤ 2*C.hStar*z := by
  obtain ⟨h3,_,_,_,hg,_⟩ := hb
  have hτ := tau_pos q L n
  have hS : 0≤T/tau q L n := div_nonneg hT hτ.le
  have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hRaw.2.1
  intro z hz
  have hIz := hI.mono_set (show uIcc (0:ℝ) z⊆uIcc 0 (T/tau q L n) from by
    rw [uIcc_of_le hz.1,uIcc_of_le hS]
    exact Icc_subset_Icc le_rfl hz.2)
  have hBound (s:ℝ) (hs:s∈Icc (0:ℝ) z) :
      |unstable q L n (canonicalTags h mode) (SourceNormalizationJetsC1.time 0 (tau q L n) s)|≤2*C.hStar := by
    have ht : SourceNormalizationJetsC1.time 0 (tau q L n) s∈Icc (0:ℝ) T := by
      simp only [SourceNormalizationJetsC1.time,zero_add]
      exact ⟨mul_nonneg hτ.le hs.1,by simpa only [mul_comm] using (le_div_iff₀ hτ).mp (hs.2.trans hz.2)⟩
    have hC := ((hg.2.2 mode n hn _ ⟨ht.1,ht.2.trans hTH⟩).2.2.2.2.1 (hChart _ ht)).1
    unfold unstable
    rw [canonical_axes h h3 mode n ⟨ht.1,ht.2.trans (hTH.trans hg.1.2)⟩]
    change |unstable q L n (tags h mode) (SourceNormalizationJetsC1.time 0 (tau q L n) s)|≤2*C.hStar
    rw [hC.2.1]
    exact hC.2.2.2.1
  have hh := intervalIntegral.integral_mono_on hz.1 hIz intervalIntegrable_const hBound
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using hh

/-- Initial width and the actual core-to-macro margin are chosen at one
large L after all fixed constants and before every index/cutoff. -/
theorem eventually_chart_margins {q B0 δ r : ℝ} (h3 : 3≤q)
    (hB : 0≤B0) (hδ : 0<δ) (hr : 0≤r) :
    ∀ᶠ L:ℝ in atTop, Real.log 8≤L ∧ Real.log 2≤3*alpha q*L ∧
      (∀ n:ℕ,B0*ReferenceBox.width q L n≤1/16) ∧
      ∀ n:ℕ,4*(d q L n*r)<δ*R L n := by
  have ht : Tendsto (fun L:ℝ=>4*r*h L) atTop (𝓝 0) := by
    simpa only [h,mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (4*r)
  filter_upwards [eventually_scale_admissible h3,
    ReferenceBox.eventually_all_small h3 hB (by norm_num : (0:ℝ)<1/16),
    ht.eventually (gt_mem_nhds hδ)] with L hL hSmall hMargin
  refine ⟨hL.1,hL.2,fun n=>(hSmall.2 n).le,?_⟩
  intro n
  have hRatio : positionRatio q L n≤h L := by
    rw [positionRatio_eq_exp h3,h,Real.exp_le_exp]
    have hα := alpha_pos h3
    have hLn := L_pos_of_log_eight_le hL.1
    nlinarith only [mul_nonneg hLn.le (mul_nonneg hα.le (sq_nonneg (n:ℝ)))]
  have hm := (mul_le_mul_of_nonneg_left hRatio (mul_nonneg (by norm_num) hr)).trans_lt hMargin
  apply (div_lt_iff₀ (R_pos L n)).mp
  convert hm using 1
  dsimp only [positionRatio]
  ring

end EulerLean.Patch.BootstrapChartMaterial

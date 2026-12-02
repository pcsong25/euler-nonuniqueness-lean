import EulerLean.Patch.OriginalOrdinaryArcStages
import EulerLean.Patch.OriginalStageSeparation
import EulerLean.Vortex.SourceOutgoingPairGeometry
import EulerLean.Patch.OutgoingStageRestriction

/-! An older ordinary donor uses mixed current stages at every other
index; only its own fixed pre-entry chart remains. No later availability
or simultaneous finite-family continuation is asserted here. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalOrdinaryDonorContinuation
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling CorrectedEnergyStatic ClusterCorrectedTransport
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedTriggeredInitializationC1
open HierarchySourceArcOutgoingInheritedDataUniformC1
open QuietHierarchyEulerParameterFamily (Parameters)
open MatchedTriggeredOutgoingImpulse TriggeredOutgoingFullAgeImpulseHelper
open OriginalOrdinaryArcStages
open scoped ENNReal Topology

private theorem finite_faces {J : Type*} [Finite J] {a b : ℝ}
    (f : J → ℝ → ℝ) (hf : ∀ j,ContinuousOn (f j) (Icc a b))
    (h0 : ∀ j,f j a < 0)
    (hImprove : ∀ t ∈ Ioc a b,(∀ s ∈ Icc a t,∀ j,f j s ≤ 0) → ∀ j,f j t < 0) :
    ∀ t ∈ Icc a b,∀ j,f j t < 0 := by
  let Good : Set ℝ := {t | ∀ j,f j t ≤ 0}
  have hClosed : IsClosed (Good∩Icc a b) := by
    have he : Good∩Icc a b=Icc a b∩⋂ j, (Icc a b∩(f j)⁻¹' Iic 0) := by
      ext t
      simp only [Good,mem_inter_iff,mem_ofPred_eq,mem_iInter,mem_preimage,mem_Iic]
      constructor
      · rintro ⟨h,ht⟩;exact ⟨ht,fun j=>⟨ht,h j⟩⟩
      · rintro ⟨ht,h⟩;exact ⟨fun j=>(h j).2,ht⟩
    rw [he]
    exact isClosed_Icc.inter (isClosed_iInter fun j=>
      (hf j).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have hAll : Icc a b⊆Good := hClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    (fun j=>(h0 j).le) (by
      intro t ht hPast
      have hStrict : ∀ j,f j t < 0 := by
        by_cases he : t=a
        · simpa only [he] using h0
        · exact hImprove t ⟨lt_of_le_of_ne ht.1 (Ne.symm he),ht.2.le⟩ (fun s hs=>hPast hs)
      have hNear : Good∈𝓝[Icc a b] t := by
        change ∀ᶠ s in 𝓝[Icc a b] t,∀ j,f j s ≤ 0
        apply Filter.eventually_all.mpr
        intro j
        exact ((hf j t (Ico_subset_Icc_self ht)).eventually (gt_mem_nhds (hStrict j))).mono
          (fun _ h=>h.le)
      rw [←nhdsWithin_Ioc_eq_nhdsGT ht.2]
      exact (nhdsWithin_mono t (show Ioc t b ⊆ Icc a b from
        fun s hs=>⟨ht.1.trans hs.1.le,hs.2⟩)) hNear)
  intro t ht
  by_cases he : t=a
  · simpa only [he] using h0
  · exact hImprove t ⟨lt_of_le_of_ne ht.1 (Ne.symm he),ht.2⟩
      (fun s hs=>hAll ⟨hs.1,hs.2.trans ht.2⟩)

/-- Genuine original entry estimates and inherited data feed the fixed
501 factory through generic all-index mixed stages. The only old compact
chart is the observed donor's own [0,ta] prehistory. -/
theorem on_mixed_tests
    {q L B δ rn ap C ε η T ta Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate K hStar
      Rpair Cpair Cgrowth threshold target : ℝ} {N k : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hrn : 0 < rn) (hap : 0 < ap) (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64)
    (hC : 1 ≤ C) (hT : 0 < T) (hT₁ : T ≤ 1) (hta : 0 < ta) (hTplus : 0 ≤ Tplus)
    (hFull : ta+Scales.tau q L (k+1)*Tplus ≤ T) (hk : k+1 < N)
    (degrees : Finset ℕ) (hNumeric : QuietNumericalData q L B ε δ rn η (2*C) degrees)
    (uRef uOut : ℝ → VortexState) (qSection : Circle)
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀
      (QuietHierarchyEulerParameterFamily.initial q L B p))
    (p : Parameters q L B N)
    (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀
      (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ))
    (hQuiet : QuietData q L B δ rn C N eQ p)
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (uOut 0) eT)
    (hLower : LowerMatchingData q L B N p uOut eQ eT) (ψ : ℝ)
    (Φ : ℝ → ℝ)
    (hSmall : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1,
      SelectedTriggeredLevelErrorSmallHelper.stateError q L B
        (HierarchySourceActionIntegralC1.actionConstant (2*C))
        (HierarchySourceStableBoundC1.stableConstant (2*C))
        (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n t ≤ threshold) :
    let n := k+1
    let d := Scales.d q L n
    let μ := fun h : Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
    OriginalOrdinaryArcOutgoing.OrdinaryStages q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K hStar δ
      rn ap Rpair Cpair Cgrowth threshold target uRef uOut qSection N (eT ψ).vorticity (μ 1) →
    InheritedData q L n (μ 1 n) ta C →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ t=>Z t+(Scales.R L j:Plane)) t ≤ δ*Scales.R L j) →
    (∀ t ∈ Icc (0:ℝ) ta,axes q L n (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) ta,core n t ≤ d*(rn/2)) →
    (∀ t ∈ Icc (0:ℝ) ta,(∑ i : Fin 4,variance (μ 1 n i t)) ≤ 8*C*(Scales.a q L n)^2) →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ N,OriginalStageSeparation.StageBounds q L rn ap j (μ 1 j) (core j t) t) →
    (∀ t ∈ Icc (0:ℝ) ta,axes q L n (μ 1) t=FullChartSmooth.inverseTuple
      ((action q L n (μ 1) t,unstable q L n (μ 1) t,stable q L n (μ 1) t),
        (Φ t,offset q L n (μ 1) t))) →
    unstable q L n (μ 1) ta-unstable q L n (μ 0) ta=hStar →
    FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
      Rpair Cpair Cgrowth target T ta (Φ ta) uRef uOut qSection N k (eT ψ).vorticity (μ 1) := by
  dsimp only
  intro hStages hInherited hMacro hPreBox hPreCore hPreVar hTests hΦ hCross
  let n : Fin (N+1) := ⟨k+1,Nat.lt_succ_of_lt hk⟩
  let μ := fun h : Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ
  let d := Scales.d q L n
  have hn : (n:ℕ) < N := hk
  have hnN : (n:ℕ) ≤ N := hn.le
  have htaT : ta ≤ T := (le_add_of_nonneg_right
    (mul_nonneg (Scales.tau_pos q L n).le hTplus)).trans hFull
  have hta₁ : ta ≤ 1 := htaT.trans hT₁
  have hrn₁ : rn ≤ 1/16 := by linarith only [hrnmax,hapmax]
  have hRows := OriginalAbsoluteReceiverShape.on_original_history hq hδ hδmax hrn hrn₁ hC hta hta₁
    degrees hNumeric hQuiet hTag hLower ψ n hn
    (fun t ht=>hMacro t ⟨ht.1,ht.2.trans htaT⟩) hPreBox hPreCore hPreVar
  have hError := (hRows.2.2 ta ⟨hta.le,le_rfl⟩ hStar hCross).trans (hSmall n ta ⟨hta.le,hta₁⟩)
  have hCoordinate := SourceQuietChartPaths.coordinates (hPreBox ta ⟨hta.le,le_rfl⟩)
  have hBox : (action q L n (μ 1) ta,unstable q L n (μ 1) ta,stable q L n (μ 1) ta) ∈ smallSaddleBox := by
    have hA : |action q L n (μ 1) ta-1| ≤ 1/16 := hCoordinate.2.2.1
    have hU : |unstable q L n (μ 1) ta| ≤ 1/16 := hCoordinate.2.2.2.1
    have hV : |stable q L n (μ 1) ta| ≤ 1/16 := hCoordinate.2.2.2.2.1
    refine ⟨?_,?_,?_⟩
    · constructor <;> linarith only [(abs_le.mp hA).1,(abs_le.mp hA).2]
    · simpa only [Set.mem_Icc,neg_div] using abs_le.mp hU
    · simpa only [Set.mem_Icc,neg_div] using abs_le.mp hV
  have hConfig : (fun i=>center (density d 1 (μ 1 n i ta))-
      SourceRigidResidual.mean (fun j=>center (density d 1 (μ 1 n j ta))))=
      CenteredGeometry.configuration (action q L n (μ 1) ta) (unstable q L n (μ 1) ta)
        (stable q L n (μ 1) ta) (Φ ta) (offset q L n (μ 1) ta) := by
    funext i
    have hi := congrFun (OffsetErrors.configuration_reconstruction
      (fun j=>center (density d 1 (μ 1 n j ta)))) i
    change _+CenteredGeometry.points (axes q L n (μ 1) ta).2
      (axes q L n (μ 1) ta).1.1 (axes q L n (μ 1) ta).1.2 i=_ at hi
    rw [hΦ ta ⟨hta.le,le_rfl⟩] at hi
    exact sub_eq_iff_eq_add.mpr (hi.symm.trans (add_comm _ _))
  have hPreChart (t : ℝ) (ht : t ∈ Icc (0:ℝ) ta) := hPreBox t ht
  have hCar := OriginalReceiverStoppedHistory.triggered_carrier hδ.le hT₁ p (uOut 0) hTag ψ hMacro
  have hGeometry := OriginalStageSeparation.on_tests hδ.le hT₁ hrn hrnmax hapmax p (uOut 0) hTag ψ hMacro hTests
  have hRadius (j : ℕ) : ap/2 ≤ ap/2 ∧ ap/2 ≤ 1 := ⟨le_rfl,by linarith only [hapmax]⟩
  have hSep (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (j : ℕ) (hj : j ≤ N) (i l : Fin 4) (hil : i≠l) :
      (ap/2)*Scales.d q L j ≤ ‖center (μ 1 j i t)-center (μ 1 j l t)‖ := hGeometry.1 t ht j hj i l hil.symm
  obtain ⟨hFlow,hΩ,h1,hTop,_,hTr,hProps,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (uOut 0) hTag ψ
  have hSupport (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (j : ℕ) (hj : j ≤ N) (i : Fin 4) :
      ∀ᵐ x ∂(volume:Measure Plane),x ∉ Metric.closedBall (center (μ 1 j i t)) ((ap/2)*Scales.d q L j/32) →
        μ 1 j i t x=0 := by
    have hReg := CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L j) hFlow hΩ h1 hTop
      (μ 1 j) (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ j) (hTr j)
      (fun l=>(hProps j hj l).1) (fun l=>(hProps j hj l).2.1) (fun l=>(hProps j hj l).2.2.1)
      (fun l=>(hProps j hj l).2.2.2.1) (fun l=>(hProps j hj l).2.2.2.2.1)
      (fun l=>(hProps j hj l).2.2.2.2.2) (Scales.R L j:Plane)
    exact ((hReg.2.2.2.2.1 t ⟨ht.1,ht.2.trans hT₁⟩ _
      (div_nonneg (mul_nonneg (half_pos hap).le (Scales.d_pos q L j).le) (by norm_num))).mp
      (hGeometry.2 t ht j hj)) i
  have hInit (i : Fin 4) :
      variance (μ 1 n i ta)+d^2*deficit (Scales.a q L n) (μ 1 n i ta) ≤ C*(Scales.a q L n)^2 ∧
      (∫ x : Plane,μ 1 n i ta x*‖x-center (μ 1 n i ta)‖^24) ≤
        C*d^24*(Scales.eta q L n*(1+ta/Scales.tau q L n))^8 ∧
      (∀ᵐ x ∂(volume:Measure Plane),x ∉ Metric.closedBall (center (μ 1 n i ta))
        (d*(C*SupportScale.polynomialRadius (Scales.eta q L n) (ta/Scales.tau q L n))) → μ 1 n i ta x=0) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hE,hM,hSupp⟩ := hInherited i
    exact ⟨hE,hM,hSupp⟩
  exact hStages k hnN T ta hT hT₁ hta.le hFull hCar (fun _=>ap/2)
    (fun j _=>hRadius j) hSep hSupport hPreChart
    (fun i=>(hInit i).1) (fun i=>(hInit i).2.1) (fun i=>(hInit i).2.2)
    (action q L n (μ 1) ta) (unstable q L n (μ 1) ta) (stable q L n (μ 1) ta) (Φ ta)
    (offset q L n (μ 1) ta) hBox hCoordinate.2.2.2.2.2.1
    (by simpa only [SourceNormalizationExteriorC1.components,time,mul_zero,add_zero,
      TransportMoment.centroid,CorrectedEnergyStatic.center] using hConfig) hError


/-- Existing pair concentration and separation strictly improve the
ordinary physical core/pair faces at EVERY closed outgoing query,
including elapsed zero. No new scale or K threshold is used. -/
theorem outgoing_strict_geometry
    {q L B T tin S rn ap Rpair Cpair Cgrow K E : ℝ} {N n : ℕ} {hq₀ : 1 < q}
    (hT₁ : T ≤ 1) (htin : 0 ≤ tin)
    (hEnd : tin+Scales.tau q L n*S ≤ T) (hK : 16 ≤ K)
    (hap : 0 < ap) (hapmax : ap ≤ 1/2) (hRp : 0 < Rpair) (hRap : Rpair ≤ ap/64) (hn : n ≤ N)
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ : ℝ)
    (u : ℝ → VortexState) (rot : Circle) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((e ψ).vorticity t))
    OutgoingStageData q L T tin S rn ap Rpair Cpair Cgrow K E N n (e ψ).vorticity μ u rot →
    ∀ σ ∈ Icc (0:ℝ) S,let t := time tin τ σ
      SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (centers (μ n)) t < d*(ap/64) ∧
      ∀ i l : Fin 4,i≠l → d*(ap/2) < ‖centers (μ n) i t-centers (μ n) l t‖ := by
  dsimp only
  intro hOut
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let y := fun σ i=>TransportMoment.centroid (ν i) σ
  have hd := Scales.d_pos q L n
  have hτ := Scales.tau_pos q L n
  obtain ⟨_,_,_,_,_,_,hAll,_,_,hMom,_,_,_,_,_,hGeom,_⟩ := hOut
  obtain ⟨hFlow,hΩ,h1,hTop,_,hTr,hProps,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v hTag ψ
  have hReg := CanonicalQuietStopMonitorsC1.properties zero_lt_one hd hFlow hΩ h1 hTop
    (μ n) (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ n) (hTr n)
    (fun i=>(hProps n hn i).1) (fun i=>(hProps n hn i).2.1) (fun i=>(hProps n hn i).2.2.1)
    (fun i=>(hProps n hn i).2.2.2.1) (fun i=>(hProps n hn i).2.2.2.2.1)
    (fun i=>(hProps n hn i).2.2.2.2.2) (Scales.R L n:Plane)
  intro σ hσ
  let t := time tin τ σ
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨add_nonneg htin (mul_nonneg hτ.le hσ.1),
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hσ.2 hτ.le)).trans hEnd).trans hT₁⟩
  have hPhysical (i : Fin 4) : ∀ᵐ x ∂(volume:Measure Plane),
      x ∉ Metric.closedBall (center (μ n i t)) (d*(Rpair/2)) → μ n i t x=0 :=
    ((hAll σ hσ).2 i).2.2.2.2.2.2
  have hRaw := (hReg.2.2.2.2.1 t ht (d*(Rpair/2)) (mul_nonneg hd.le (half_pos hRp).le)).mpr hPhysical
  have hSmall : d*(Rpair/2) < d*(ap/64) := by
    apply mul_lt_mul_of_pos_left _ hd
    linarith only [hRap,hap]
  refine ⟨hRaw.trans_lt hSmall,?_⟩
  have hG := hGeom σ hσ
  have hSep := (SourceOutgoingPairGeometry.self_separation (y σ)
    (H:=(K+σ)/4) (by linarith only [hK,hσ.1]) hG.2.2.2.2.2.le
    hG.2.1.2.le hG.2.2.1.2.le hap hapmax hG.2.1.1.le hG.2.2.1.1.le).1
  have hScale (i : Fin 4) : d • y σ i=center (μ n i t) := by
    have hm := (hMom σ hσ i).2.2
    change y σ i=d⁻¹ • center (μ n i t) at hm
    rw [hm,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  intro i l hil
  change d*(ap/2) < ‖center (μ n i t)-center (μ n l t)‖
  rw [←hScale i,←hScale l,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
  exact mul_lt_mul_of_pos_left ((half_lt_self hap).trans_le (hSep i l hil)) hd

/-- Restriction within a fixed physical history includes elapsed zero.
Nonnegativity of the existing growth coefficient follows from its true
pair-length bound and the positive inherited error. -/
theorem closed_outgoing_packet
    {q L δ Tplus Cgeometry K T ta sout S U rn ap Rp Cp Cg E : ℝ} {N k : ℕ}
    {Ω : ℝ → Plane → ℝ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ}
    {u : ℝ → VortexState} {rot : Circle}
    (hU : 0 ≤ U) (hUS : U ≤ S) (hK : 1 ≤ K) (hE : 0 < E)
    (hEnd : time ta (Scales.tau q L (k+1)) sout+Scales.tau q L (k+1)*U ≤ T)
    (hStage : OutgoingStageData q L T (time ta (Scales.tau q L (k+1)) sout) S rn ap Rp Cp Cg K E
      N (k+1) Ω μ u rot)
    (hAge : FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ) :
    OutgoingStageData q L T (time ta (Scales.tau q L (k+1)) sout) U rn ap Rp Cp Cg K E
      N (k+1) Ω μ u rot ∧ FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout U N k Ω μ := by
  have hCg : 0 ≤ Cg := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hGrow,_,_⟩ := hStage
    have hh := (hGrow 0 ⟨le_rfl,hU.trans hUS⟩).1
    simp only [mul_zero,add_zero] at hh
    exact nonneg_of_mul_nonneg_left ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hh) hE
  refine ⟨OutgoingStageRestriction.restrict_stage hU hUS le_rfl hEnd hK hCg hE.le
    (fun _ _=>rfl) hStage,?_⟩
  obtain ⟨hEntry,hRate,⟨hDynamics,hGrowth⟩,hBound⟩ := hAge
  have hi : Icc (0:ℝ) U ⊆ Icc 0 S := Icc_subset_Icc le_rfl hUS
  exact ⟨hEntry,fun σ hσ=>hRate σ (hi hσ),⟨hDynamics,fun σ hσ=>hGrowth σ (hi hσ)⟩,
    fun σ hσ=>hBound σ (hi hσ)⟩

/-- An initial measured arc and a genuine weak-prefix factory remove
this donor's own later pair/core stop. Every new endpoint is rebuilt
with the original entry and matched to the initial section by uniqueness. -/
theorem continue_with_supplier
    {q L B δ rn ap Cinit Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Rpair Cpair Cgrow K target ta H θ : ℝ}
    {N k : ℕ} {hq₀ : 1 < q}
    (hH₁ : H ≤ 1) (hta : 0 ≤ ta) (hTplus : 0 ≤ Tplus) (hbTa : b < Ta) (hTaB : Ta+b < Tplus)
    (hArcH : ta+Scales.tau q L (k+1)*Tplus ≤ H)
    (hK : 16 ≤ K) (hap : 0 < ap) (hapmax : ap ≤ 1/2) (hRp : 0 < Rpair) (hRap : Rpair ≤ ap/64)
    (hk : k+1 ≤ N) (p : Parameters q L B N)
    (uRef uOut : ℝ → VortexState) (qSection : Circle)
    {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ)}
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (uOut 0) e) (ψ : ℝ) :
    let n := k+1
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let Aend := ta+τ*Tplus
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((e ψ).vorticity t))
    let core := SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (centers (μ n))
    let Weak := fun t=>core t ≤ d*(ap/64) ∧ ∀ i l : Fin 4,i≠l →
      d*(ap/2) ≤ ‖centers (μ n) i t-centers (μ n) l t‖
    let Full := fun T=>FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K δ rn ap
      Rpair Cpair Cgrow target T ta θ uRef uOut qSection N k (e ψ).vorticity μ
    let ν := SourceNormalizationExteriorC1.components ta τ d (μ n)
    let Yc := fun s i=>centers ν i s-SourceRigidResidual.mean (fun l=>centers ν l s)
    let ref := SourceArcCenteredReference.reference (Circle.exp (θ-0)) uRef
    let ρ := Scales.SourceArcErrorSmall.errorBound q L cstar Cgeometry (8*(CArc+Cinit)) n
    let Δ := (‖Yc 0-ref 0‖+Tplus*ρ)*Real.exp (3/cstar^2*Tplus)
    let E := max ((Scales.eta q L n)^2) (4*(Cstate*Δ))
    Full Aend →
    (∀ t ∈ Icc (0:ℝ) Aend,Weak t) →
    (∀ T ∈ Icc Aend H,(∀ t ∈ Icc (0:ℝ) T,Weak t) → Full T) →
    Full Aend ∧
    (∀ t ∈ Icc Aend H,core t < d*(ap/64) ∧ ∀ i l : Fin 4,i≠l →
      d*(ap/2) < ‖centers (μ n) i t-centers (μ n) l t‖) ∧
    ∃ sout ∈ Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Yc sout)=8*K^2 ∧
      let te := time ta τ sout
      (∀ T ∈ Icc Aend H,Full T) ∧
      ∀ T ∈ Icc Aend H,∀ S ≥ 0,te+τ*S ≤ T →
        OutgoingStageData q L T te S rn ap Rpair Cpair Cgrow K E N n (e ψ).vorticity μ uOut
          (Circle.exp (θ-0)*qSection) ∧
        FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k (e ψ).vorticity μ := by
  dsimp only
  intro hInitial hPast hSupply
  let n := k+1
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let Aend := ta+τ*Tplus
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) e ψ
  let core := SourceSupportRadiusContinuity.rawRadius
    (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ n)
    (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((e ψ).vorticity t))) (centers (μ n))
  let Weak := fun t=>core t ≤ d*(ap/64) ∧ ∀ i l : Fin 4,i≠l →
    d*(ap/2) ≤ ‖centers (μ n) i t-centers (μ n) l t‖
  let Strict := fun t=>core t < d*(ap/64) ∧ ∀ i l : Fin 4,i≠l →
    d*(ap/2) < ‖centers (μ n) i t-centers (μ n) l t‖
  have hd := Scales.d_pos q L n
  have hτ := Scales.tau_pos q L n
  have hA₀ : 0 ≤ Aend := add_nonneg hta (mul_nonneg hτ.le hTplus)
  have hInitialKeep := hInitial
  obtain ⟨_,_,sout,hSo,hRadius,_,hUnique,_,_,_,_,hInitialOut⟩ := hInitial
  have hsout : 0 < sout := (sub_pos.mpr hbTa).trans hSo.1
  have hsT : sout < Tplus := hSo.2.trans hTaB
  let te := time ta τ sout
  have hteA : te < Aend := by
    dsimp only [te,Aend,time]
    nlinarith only [mul_lt_mul_of_pos_left hsT hτ]
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg hτ.le hsout.le)
  have hExtend (T : ℝ) (htT : T ∈ Icc Aend H) (hWeak : ∀ t ∈ Icc (0:ℝ) T,Weak t) :
      let S := (T-te)/τ
      OutgoingStageData q L T te S rn ap Rpair Cpair Cgrow K
        (max ((Scales.eta q L n)^2) (4*(Cstate*((‖(fun s i=>centers (SourceNormalizationExteriorC1.components ta τ d (μ n)) i s-
          SourceRigidResidual.mean (fun l=>centers (SourceNormalizationExteriorC1.components ta τ d (μ n)) l s)) 0-
          SourceArcCenteredReference.reference (Circle.exp (θ-0)) uRef 0‖+
          Tplus*Scales.SourceArcErrorSmall.errorBound q L cstar Cgeometry (8*(CArc+Cinit)) n)*
            Real.exp (3/cstar^2*Tplus))))) N n (e ψ).vorticity μ uOut (Circle.exp (θ-0)*qSection) ∧
      FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k (e ψ).vorticity μ := by
    have hNew := hSupply T htT hWeak
    obtain ⟨_,_,snew,hNewSo,hNewRadius,_,_,_,_,_,_,hOut⟩ := hNew
    have he : snew=sout := hUnique snew ⟨(sub_pos.mpr hbTa).le.trans hNewSo.1.le,hNewSo.2.le⟩ hNewRadius
    subst snew
    have hS : 0 < (T-te)/τ := div_pos (sub_pos.mpr (hteA.trans_le htT.1)) hτ
    exact hOut _ hS (by rw [mul_div_cancel₀ _ hτ.ne'];linarith)
  have hQuery (T : ℝ) (htT : T ∈ Icc Aend H) (hWeak : ∀ t ∈ Icc (0:ℝ) T,Weak t) : Strict T := by
    have hS : 0 < (T-te)/τ := div_pos (sub_pos.mpr (hteA.trans_le htT.1)) hτ
    have hEnd : te+τ*((T-te)/τ)=T := by rw [mul_div_cancel₀ _ hτ.ne'];ring
    have hh := outgoing_strict_geometry (htT.2.trans hH₁) hte hEnd.le hK hap hapmax hRp hRap hk p
      (uOut 0) hTag ψ uOut (Circle.exp (θ-0)*qSection) (hExtend T htT hWeak).1 ((T-te)/τ) ⟨hS.le,le_rfl⟩
    change Strict (te+τ*((T-te)/τ)) at hh
    rwa [hEnd] at hh
  have hEntry : Strict Aend := hQuery Aend ⟨le_rfl,hArcH⟩ hPast
  obtain ⟨hFlow,hΩ,h1,hTop,_,hTr,hProps,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (uOut 0) hTag ψ
  have hReg := CanonicalQuietStopMonitorsC1.properties zero_lt_one hd hFlow hΩ h1 hTop (μ n)
    (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ n) (hTr n)
    (fun i=>(hProps n hk i).1) (fun i=>(hProps n hk i).2.1) (fun i=>(hProps n hk i).2.2.1)
    (fun i=>(hProps n hk i).2.2.2.1) (fun i=>(hProps n hk i).2.2.2.2.1)
    (fun i=>(hProps n hk i).2.2.2.2.2) (Scales.R L n:Plane)
  have hSub : Icc Aend H ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hA₀ hH₁
  have hCoreC : ContinuousOn core (Icc Aend H) := hReg.2.2.1.mono hSub
  have hCentersC (i : Fin 4) : ContinuousOn (centers (μ n) i) (Icc Aend H) :=
    (hReg.2.2.2.2.2.2.1 i).continuousOn.mono (by simpa only [uIcc_of_le zero_le_one] using hSub)
  let f : Sum Unit (Fin 4×Fin 4) → ℝ → ℝ
    | .inl _,t=>core t-d*(ap/64)
    | .inr (i,l),t=>if i=l then -1 else d*(ap/2)-‖centers (μ n) i t-centers (μ n) l t‖
  have hFC : ∀ j,ContinuousOn (f j) (Icc Aend H) := by
    rintro (j|⟨i,l⟩)
    · exact hCoreC.sub continuousOn_const
    · by_cases he : i=l
      · simpa only [f,he,if_pos] using (continuousOn_const : ContinuousOn (fun _ : ℝ=>(-1:ℝ)) (Icc Aend H))
      · simp only [f,he,if_false]
        intro t ht
        exact continuousWithinAt_const.sub (((hCentersC i) t ht).sub ((hCentersC l) t ht)).norm
  have hSF (t : ℝ) (ht : Strict t) : ∀ j,f j t < 0 := by
    rintro (j|⟨i,l⟩)
    · exact sub_neg.mpr ht.1
    · by_cases he : i=l
      · norm_num only [f,he,if_pos,neg_lt_zero]
      · simpa only [f,he,if_false] using sub_neg.mpr (ht.2 i l he)
  have hWF (t : ℝ) (ht : ∀ j,f j t ≤ 0) : Weak t := by
    refine ⟨sub_nonpos.mp (ht (.inl ())),?_⟩
    intro i l hil
    exact sub_nonpos.mp (by simpa only [f,hil,if_false] using ht (.inr (i,l)))
  have hAll := finite_faces f hFC (hSF Aend hEntry) (by
    intro T ht hWeak
    apply hSF T
    apply hQuery T ⟨ht.1.le,ht.2⟩
    intro t htime
    by_cases hOld : t ≤ Aend
    · exact hPast t ⟨htime.1,hOld⟩
    · exact hWF t (hWeak t ⟨(lt_of_not_ge hOld).le,htime.2⟩))
  have hStrict (t : ℝ) (ht : t ∈ Icc Aend H) : Strict t := by
    refine ⟨sub_neg.mp (hAll t ht (.inl ())),?_⟩
    intro i l hil
    exact sub_neg.mp (by simpa only [f,hil,if_false] using hAll t ht (.inr (i,l)))
  have hWeakAll (T : ℝ) (htT : T ∈ Icc Aend H) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : Weak t := by
    by_cases hOld : t ≤ Aend
    · exact hPast t ⟨ht.1,hOld⟩
    · have hh := hStrict t ⟨(lt_of_not_ge hOld).le,ht.2.trans htT.2⟩
      exact ⟨hh.1.le,fun i l hil=>(hh.2 i l hil).le⟩
  refine ⟨?_,hStrict,sout,hSo,hRadius,?_,?_⟩
  · exact hInitialKeep
  · intro T htT
    exact hSupply T htT (hWeakAll T htT)
  · intro T htT S hS hEnd
    have hBig := hExtend T htT (hWeakAll T htT)
    apply closed_outgoing_packet hS (by
      apply (le_div_iff₀ hτ).mpr
      nlinarith only [hEnd]) (by linarith only [hK])
      (lt_of_lt_of_le (sq_pos_of_pos (Scales.eta_pos q L n)) (le_max_left _ _)) hEnd hBig.1 hBig.2

/-- On the same original finite history, every other index may independently
be in its small chart or in separated compact/outgoing geometry. Genuine
entry data discharge the weak-prefix factory; the donor's own later
weak pair/core guard is removed, with the initial section unchanged. -/
theorem on_original_histories
    {q L B δ rn ap C ε η H ta Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate K hStar
      Rpair Cpair Cgrowth threshold target : ℝ} {N k : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hrn : 0 < rn) (hap : 0 < ap) (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64)
    (hC : 1 ≤ C) (hT₁ : H ≤ 1) (hta : 0 < ta) (hTplus : 0 ≤ Tplus)
    (hArcH : ta+Scales.tau q L (k+1)*Tplus ≤ H) (hk : k+1 < N)
    (hbTa : b < Ta) (hTaB : Ta+b < Tplus) (hK : 16 ≤ K)
    (hRp : 0 < Rpair) (hRap : Rpair ≤ ap/64)
    (degrees : Finset ℕ) (hNumeric : QuietNumericalData q L B ε δ rn η (2*C) degrees)
    (uRef uOut : ℝ → VortexState) (qSection : Circle)
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀
      (QuietHierarchyEulerParameterFamily.initial q L B p))
    (p : Parameters q L B N)
    (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀
      (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ))
    (hQuiet : QuietData q L B δ rn C N eQ p)
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (uOut 0) eT)
    (hLower : LowerMatchingData q L B N p uOut eQ eT) (ψ : ℝ)
    (Φ : ℝ → ℝ)
    (hSmall : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1,
      SelectedTriggeredLevelErrorSmallHelper.stateError q L B
        (HierarchySourceActionIntegralC1.actionConstant (2*C))
        (HierarchySourceStableBoundC1.stableConstant (2*C))
        (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n t ≤ threshold) :
    let n := k+1
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let Aend := ta+τ*Tplus
    let μ := fun h : Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
    OriginalOrdinaryArcOutgoing.OrdinaryStages q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K hStar δ
      rn ap Rpair Cpair Cgrowth threshold target uRef uOut qSection N (eT ψ).vorticity (μ 1) →
    InheritedData q L n (μ 1 n) ta C →
    (∀ t ∈ Icc (0:ℝ) H,∀ j ≤ N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ t=>Z t+(Scales.R L j:Plane)) t ≤ δ*Scales.R L j) →
    (∀ t ∈ Icc (0:ℝ) ta,axes q L n (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) ta,core n t ≤ d*(rn/2)) →
    (∀ t ∈ Icc (0:ℝ) ta,(∑ i : Fin 4,variance (μ 1 n i t)) ≤ 8*C*(Scales.a q L n)^2) →
    (∀ t ∈ Icc (0:ℝ) H,∀ j ≤ N,j≠n →
      OriginalStageSeparation.StageBounds q L rn ap j (μ 1 j) (core j t) t) →
    (∀ t ∈ Icc (0:ℝ) ta,axes q L n (μ 1) t=FullChartSmooth.inverseTuple
      ((action q L n (μ 1) t,unstable q L n (μ 1) t,stable q L n (μ 1) t),
        (Φ t,offset q L n (μ 1) t))) →
    unstable q L n (μ 1) ta-unstable q L n (μ 0) ta=hStar →
    let Full := fun T=>FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
      Rpair Cpair Cgrowth target T ta (Φ ta) uRef uOut qSection N k (eT ψ).vorticity (μ 1)
    let Weak := fun t=>core n t ≤ d*(ap/64) ∧ ∀ i l : Fin 4,i≠l →
      d*(ap/2) ≤ ‖centers (μ 1 n) i t-centers (μ 1 n) l t‖
    let ν := SourceNormalizationExteriorC1.components ta τ d (μ 1 n)
    let Yc := fun s i=>centers ν i s-SourceRigidResidual.mean (fun l=>centers ν l s)
    let ref := SourceArcCenteredReference.reference (Circle.exp (Φ ta-0)) uRef
    let ρ := Scales.SourceArcErrorSmall.errorBound q L cstar Cgeometry (8*(CArc+C)) n
    let Δ := (‖Yc 0-ref 0‖+Tplus*ρ)*Real.exp (3/cstar^2*Tplus)
    let E := max ((Scales.eta q L n)^2) (4*(Cstate*Δ))
    Full Aend → (∀ t ∈ Icc (0:ℝ) Aend,Weak t) →
    Full Aend ∧
    (∀ t ∈ Icc Aend H,core n t < d*(ap/64) ∧ ∀ i l : Fin 4,i≠l →
      d*(ap/2) < ‖centers (μ 1 n) i t-centers (μ 1 n) l t‖) ∧
    ∃ sout ∈ Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Yc sout)=8*K^2 ∧
      let te := time ta τ sout
      (∀ T ∈ Icc Aend H,Full T) ∧
      ∀ T ∈ Icc Aend H,∀ S ≥ 0,te+τ*S ≤ T →
        OutgoingStageData q L T te S rn ap Rpair Cpair Cgrowth K E N n (eT ψ).vorticity (μ 1) uOut
          (Circle.exp (Φ ta-0)*qSection) ∧
        FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k (eT ψ).vorticity (μ 1) := by
  dsimp only
  intro hStages hInherited hMacro hPreBox hPreCore hPreVar hOther hΦ hCross hInitial hPast
  let n := k+1
  let τ := Scales.tau q L n
  let Aend := ta+τ*Tplus
  have htaA : ta ≤ Aend := le_add_of_nonneg_right (mul_nonneg (Scales.tau_pos q L n).le hTplus)
  apply continue_with_supplier hT₁ hta.le hTplus hbTa hTaB hArcH hK hap hapmax hRp hRap hk.le p
    uRef uOut qSection hTag ψ hInitial hPast
  intro T htT hOwn
  have hTT : T ≤ H := htT.2
  have htaT : ta ≤ T := htaA.trans htT.1
  apply on_mixed_tests hq hδ hδmax hrn hap hapmax hrnmax hC (hta.trans_le htaT)
    (hTT.trans hT₁) hta hTplus htT.1 hk degrees hNumeric uRef uOut qSection eQ p eT hQuiet hTag hLower ψ Φ hSmall
    hStages hInherited
    (fun t ht=>hMacro t ⟨ht.1,ht.2.trans hTT⟩) hPreBox hPreCore hPreVar
  · intro t ht j hj
    by_cases he : j=n
    · subst j
      apply Or.inr
      refine ⟨?_,(hOwn t ht).1⟩
      intro i l hil
      change (ap/2)*Scales.d q L n ≤
        ‖centers (TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ n) i t-
          centers (TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ n) l t‖
      simpa only [n,mul_comm] using (hOwn t ht).2 i l hil.symm
    · exact hOther t ⟨ht.1,ht.2.trans hTT⟩ j hj he
  · exact hΦ
  · exact hCross

end EulerLean.Patch.OriginalOrdinaryDonorContinuation

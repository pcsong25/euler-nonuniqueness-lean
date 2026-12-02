import EulerLean.Patch.OriginalMaterialMacroConfinement
import EulerLean.Patch.OriginalHierarchyReferenceSpeed
import EulerLean.Patch.OriginalStageSeparation
import EulerLean.Patch.MaterialGeometricFirstExit

/-! All the enclosing disks in Proposition 4.5 improve simultaneously.
A given physical time and level may use the ordinary chart, compact arc
or outgoing pair estimates on that same original stopped interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalMaterialMacroContinuation
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open ClusterCorrectedTransport OriginalStageSeparation
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- Mixed-stage estimates on every tested prefix remove the weak macro
guard for the whole finite family. The proof uses raw support radii and
the pointwise translating reference of the original Euler trajectory. -/
theorem eventually_continue {q B δ rn ap : ℝ} (hq : 3≤q) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hrn : 0<rn) (hrnmax : rn≤ap/64) (hap : 0<ap) (hapmax : ap≤1/2) (v : VortexState) :
    ∀ᶠ L : ℝ in atTop,(∀ j : ℕ,B*ReferenceBox.width q L j<1/16) →
    ∀ {N : ℕ} {hq₀ : 1<q} (p : Parameters q L B N)
      {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)},
    TriggeredHierarchyEulerParameterFamily.TagData p v e → ∀ ψ T : ℝ,0≤T → T≤1 →
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
    let Z := TransportedCanonicalReference.reference 1 Ω
    let macroR := fun k=>SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (fun _ z=>Z z+(R L k:Plane))
    let core := fun k=>SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (centers (μ k))
    (∀ H∈Ioc (0:ℝ) T,(∀ t∈Icc (0:ℝ) H,∀ k≤N,macroR k t≤δ*R L k) →
      ∀ t∈Icc (0:ℝ) H,∀ k≤N,StageBounds q L rn ap k (μ k) (core k t) t) →
    (∀ t∈Icc (0:ℝ) T,∀ k≤N,macroR k t<δ*R L k/2) ∧
    ∀ t∈Icc (0:ℝ) T,HasDerivAt Z (canonicalVelocity (Ω t) (Z t)) t ∧ ‖deriv Z t‖≤32*h L^beta q := by
  have hσ := half_pos hap
  have hσ₁ : ap/2≤1 := by linarith only [hapmax]
  filter_upwards [OriginalMaterialMacroConfinement.eventually_confined (B:=B) hq hδ hδmax hσ hσ₁ v,
    OriginalMacroConfinementScale.eventually_paid hq hσ hσ₁ hδ v] with L hConf hScale
  intro hWidth N hq₀ p e he ψ T hT₀ hT₁
  dsimp only
  intro hTest
  let Ω := (e ψ).vorticity
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let Z := TransportedCanonicalReference.reference 1 Ω
  let ρ := fun k=>SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (fun _ z=>Z z+(R L k:Plane))
  let Good : Set ℝ := {t|∀ k:Fin (N+1),ρ k t≤δ*R L k}
  obtain ⟨hF,hΩ,hOne,hInf,hPartition,hTr,hTags,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
  have hTime {t:ℝ} (ht:t∈Icc (0:ℝ) T) : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hT₁⟩
  have hC (k:Fin (N+1)) : ContinuousOn (ρ k) (Icc (0:ℝ) T) :=
    (MaterialGeometricFirstExit.continuous_original_monitors p v he ψ k).2.1.mono (Icc_subset_Icc_right hT₁)
  obtain ⟨_,_,_,hPrefix,_,_,hStart⟩ := TriggeredHierarchyCommonMacroPrefixC1.common_prefix
    (p:=p) (v:=v) hq (L_pos_of_log_eight_le hScale.1).le (by positivity : 0<δ/4) hWidth hScale.2.2.2.1 he
  have hInitial (k:Fin (N+1)) : ρ k 0<δ*R L k/2 := by
    have hk : (k:ℕ)≤N := Nat.le_of_lt_succ k.isLt
    have hR := mul_pos hδ (R_pos L k)
    have hReg := CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L k) hF hΩ hOne hInf (μ k) (μ₀ k) (hTr k)
      (fun i=>(hTags k hk i).1) (fun i=>(hTags k hk i).2.1) (fun i=>(hTags k hk i).2.2.1)
      (fun i=>(hTags k hk i).2.2.2.1) (fun i=>(hTags k hk i).2.2.2.2.1) (fun i=>(hTags k hk i).2.2.2.2.2) (R L k:Plane)
    have hh : ρ k 0≤3*(δ/4)*R L k/4 := (hReg.2.2.2.2.2.1 0 ⟨le_rfl,zero_le_one⟩ _ (by positivity [R_pos L k])).mpr (by
      intro i
      simpa only [μ,TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hk] using (hStart ψ 0 ⟨le_rfl,hPrefix.le⟩ k i).1)
    linarith only [hh,hR]
  have hImprove (H:ℝ) (hH:H∈Ioc (0:ℝ) T) (hPast:Icc (0:ℝ) H⊆Good) :
      ∀ k:Fin (N+1),ρ k H<δ*R L k/2 := by
    have hM (t:ℝ) (ht:t∈Icc (0:ℝ) H) (k:ℕ) (hk:k≤N) : ρ k t≤δ*R L k := hPast ht ⟨k,Nat.lt_succ_of_le hk⟩
    have hG := OriginalStageSeparation.on_tests hδ.le (hH.2.trans hT₁) hrn hrnmax hapmax p v he ψ hM (hTest H hH hM)
    have hResult := (hConf hWidth p he ψ H (hH.2.trans hT₁) hM hG.1 hG.2).2
    exact fun k=>hResult H ⟨hH.1.le,le_rfl⟩ k (Nat.le_of_lt_succ k.isLt)
  let bound : Set (Fin (N+1)→ℝ) := Set.pi univ (fun k=>Iic (δ*R L k))
  have hPath : ContinuousOn (fun t (k:Fin (N+1))=>ρ k t) (Icc (0:ℝ) T) := continuousOn_pi.mpr hC
  have hClosed : IsClosed (Good∩Icc (0:ℝ) T) := by
    have hB : IsClosed bound := isClosed_set_pi (fun _ _=>isClosed_Iic)
    convert hPath.preimage_isClosed_of_isClosed isClosed_Icc hB using 1
    ext t
    simp only [Good,bound,mem_inter_iff,mem_ofPred_eq,mem_preimage,Set.mem_pi,mem_univ,true_implies,mem_Iic]
    exact and_comm
  have hHalf (k:Fin (N+1)) : δ*R L k/2<δ*R L k := half_lt_self (mul_pos hδ (R_pos L k))
  have hAll : Icc (0:ℝ) T⊆Good := hClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    (fun k=>(hInitial k).le.trans (hHalf k).le) (by
      intro t ht hPast
      have hStrict (k:Fin (N+1)) : ρ k t<δ*R L k := by
        by_cases h0:t=0
        · simpa only [h0] using (hInitial k).trans (hHalf k)
        · exact (hImprove t ⟨lt_of_le_of_ne ht.1 (Ne.symm h0),ht.2.le⟩ hPast k).trans (hHalf k)
      have hNear : Good∈𝓝[Icc (0:ℝ) T] t := Filter.eventually_all.mpr (fun k=>
        ((hC k t (Ico_subset_Icc_self ht)).eventually (gt_mem_nhds (hStrict k))).mono (fun _ h=>h.le))
      rw [←nhdsWithin_Ioc_eq_nhdsGT ht.2]
      exact (nhdsWithin_mono t (show Ioc t T⊆Icc (0:ℝ) T from fun z hz=>⟨ht.1.trans hz.1.le,hz.2⟩)) hNear)
  have hM (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) : ρ k t≤δ*R L k := hAll ht ⟨k,Nat.lt_succ_of_le hk⟩
  constructor
  · intro t ht k hk
    by_cases h0:t=0
    · simpa only [h0] using hInitial ⟨k,Nat.lt_succ_of_le hk⟩
    · exact hImprove t ⟨lt_of_le_of_ne ht.1 (Ne.symm h0),ht.2⟩ (fun z hz=>hAll ⟨hz.1,hz.2.trans ht.2⟩) ⟨k,Nat.lt_succ_of_le hk⟩
  · intro t ht
    have hc := OriginalReceiverStoppedHistory.triggered_carrier hδ.le hT₁ p v he ψ hM
    have hh := OriginalHierarchyReferenceSpeed.at_time hq hScale.1 hScale.2.1 hδ.le hδmax zero_lt_one
      hF hΩ hOne hInf strength (fun i=>by fin_cases i <;> norm_num [strength]) μ μ₀ (fun k _=>hTr k) hPartition.eventuallyEq
      (fun k hk i=>(hTags k hk i).1) (fun k hk i=>(hTags k hk i).2.1) (fun k hk i=>(hTags k hk i).2.2.1)
      (fun k hk i=>(hTags k hk i).2.2.2.1) t (hTime ht) (hc t ht)
    exact ⟨hh.1,hh.2.2⟩

end EulerLean.Patch.OriginalMaterialMacroContinuation

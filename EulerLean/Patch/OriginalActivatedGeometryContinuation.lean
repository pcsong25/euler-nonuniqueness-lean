import EulerLean.Patch.OriginalMaterialMacroContinuation
import EulerLean.Patch.OriginalMaterialDonorQuery

/-! Simultaneous continuation of the older donors on a tested original
receiver history. All tests use the same physical interval and the same
transported centroids, including donors activated at different times. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalActivatedGeometryContinuation
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open ClusterCorrectedTransport OriginalStageSeparation MaterialGeometricFirstExit OriginalMaterialDonorQuery
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

/-- Raw core and all distinct physical pairs at every strictly higher
index. The relation is ≤ in a test and < after improvement. -/
def Higher (rel : ℝ→ℝ→Prop) (q L ap : ℝ) (n N : ℕ) (μ : ℕ→Fin 4→ℝ→Plane→ℝ)
    (core : ℕ→ℝ→ℝ) (t:ℝ) : Prop :=
  ∀ j≤N,n<j → rel (core j t) (d q L j*(ap/64)) ∧
    ∀ i l : Fin 4,l≠i → rel ((ap/2)*d q L j) ‖centers (μ j) i t-centers (μ j) l t‖

private theorem weaken {q L ap t : ℝ} {n N : ℕ} {μ : ℕ→Fin 4→ℝ→Plane→ℝ} {core : ℕ→ℝ→ℝ}
    (h : Higher (·<·) q L ap n N μ core t) : Higher (·≤·) q L ap n N μ core t :=
  fun j hj hnj=>⟨(h j hj hnj).1.le,fun i l hil=>((h j hj hnj).2 i l hil).le⟩

/-- At a tested weak current-and-lower history, the strict higher
endpoint estimates eliminate the higher and enclosing guards together.
A previously available physical prefix is retained through the entry. -/
theorem eventually_continue {q B δ rn ap : ℝ} (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64)
    (hrn : 0<rn) (hr : rn≤ap/64) (hap : 0<ap) (hap₁ : ap≤1/2) (v : VortexState) :
    ∀ᶠ L : ℝ in atTop,(∀ j : ℕ,B*ReferenceBox.width q L j<1/16) →
    ∀ {N n : ℕ} {hq₀ : 1<q} (p : Parameters q L B N)
      {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)},
    TriggeredHierarchyEulerParameterFamily.TagData p v e → ∀ ψ C a T : ℝ,0≤a → a≤T → T≤1 →
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
    let Z := TransportedCanonicalReference.reference 1 Ω
    let ρ := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane))
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j))
    let U := Higher (·≤·) q L ap n N μ core
    let V := Higher (·<·) q L ap n N μ core
    (∀ t∈Icc (0:ℝ) T,region q L δ rn C n Ω μ μ₀ Weak t) →
    (∀ t∈Icc (0:ℝ) a,U t) → V a →
    (∀ H∈Ioc a T,(∀ t∈Icc (0:ℝ) H,U t) → (∀ t∈Icc (0:ℝ) H,∀ j≤N,ρ j t≤δ*R L j) → V H) →
    (∀ t∈Icc (0:ℝ) T,U t) ∧ (∀ t∈Icc a T,V t) ∧ ∀ t∈Icc (0:ℝ) T,∀ j≤N,ρ j t<δ*R L j/2 := by
  filter_upwards [OriginalMaterialMacroContinuation.eventually_continue (B:=B) hq hδ hδ₁ hrn hr hap hap₁ v] with L hConf
  intro hWidth N n hq₀ p e he ψ C a T ha haT hT₁
  dsimp only
  intro hLow hPast hEntry hImprove
  let Ω := (e ψ).vorticity
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let Z := TransportedCanonicalReference.reference 1 Ω
  let ρ := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane))
  let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j))
  let U := Higher (·≤·) q L ap n N μ core
  let V := Higher (·<·) q L ap n N μ core
  have hHalf (H:ℝ) (hH:H∈Icc (0:ℝ) T) (hUp:∀ t∈Icc (0:ℝ) H,U t) :
      ∀ t∈Icc (0:ℝ) H,∀ j≤N,ρ j t<δ*R L j/2 := by
    apply (hConf hWidth p he ψ H hH.1 (hH.2.trans hT₁) ?_).1
    intro S hS _ t ht j hj
    have htH : t∈Icc (0:ℝ) H := ⟨ht.1,ht.2.trans hS.2⟩
    by_cases h:j≤n
    · have hW := hLow t ⟨ht.1,htH.2.trans hH.2⟩ ⟨j,Nat.lt_succ_of_le h⟩
      exact Or.inl ⟨hW.2.2.2,hW.1.trans (mul_le_mul_of_nonneg_left (half_le_self hrn.le) (d_pos q L j).le)⟩
    · have hW := hUp t htH j hj (lt_of_not_ge h)
      exact Or.inr ⟨hW.2,hW.1⟩
  have extendPast {H:ℝ} (hW:∀ t∈Icc a H,U t) : ∀ t∈Icc (0:ℝ) H,U t := by
    intro t ht
    by_cases hb:t≤a
    · exact hPast t ⟨ht.1,hb⟩
    · exact hW t ⟨le_of_not_ge hb,ht.2⟩
  have improved (H:ℝ) (hH:H∈Ioc a T) (hW:∀ t∈Icc a H,U t) : V H := by
    have hU := extendPast hW
    have hM := hHalf H ⟨ha.trans hH.1.le,hH.2⟩ hU
    exact hImprove H hH hU (fun t ht j hj=>(hM t ht j hj).le.trans (half_le_self (mul_nonneg hδ.le (R_pos L j).le)))
  let J := {j : Fin (N+1) // n<(j:ℕ)}
  let f := fun (z : J×(Fin 4×Fin 4)) (t:ℝ)=>
    let j : ℕ := z.1.val.val
    if z.2.2=z.2.1 then core j t-d q L j*(ap/64)
    else (ap/2)*d q L j-‖centers (μ j) z.2.1 t-centers (μ j) z.2.2 t‖
  have hUeq (t:ℝ) : U t ↔ ∀ z,f z t≤0 := by
    constructor
    · intro hu ⟨j,i,l⟩
      have hj := hu j.val (Nat.le_of_lt_succ j.val.isLt) j.property
      by_cases h:l=i
      · simpa only [f,h,if_pos] using sub_nonpos.mpr hj.1
      · simpa only [f,h,if_false] using sub_nonpos.mpr (hj.2 i l h)
    · intro h j hj hnj
      let k:J := ⟨⟨j,Nat.lt_succ_of_le hj⟩,hnj⟩
      refine ⟨sub_nonpos.mp (by simpa only [f,if_pos rfl,k] using h (k,0,0)),?_⟩
      intro i l hil
      exact sub_nonpos.mp (by simpa only [f,k,hil,if_false] using h (k,i,l))
  have hVf (t:ℝ) (ht:V t) (z:J×(Fin 4×Fin 4)) : f z t<0 := by
    obtain ⟨j,i,l⟩ := z
    have hj := ht j.val (Nat.le_of_lt_succ j.val.isLt) j.property
    by_cases h:l=i
    · simpa only [f,h,if_pos] using sub_neg.mpr hj.1
    · simpa only [f,h,if_false] using sub_neg.mpr (hj.2 i l h)
  obtain ⟨hF,hΩ,h1,hTop,_,hTr,hProps,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
  have hFC (z:J×(Fin 4×Fin 4)) : ContinuousOn (f z) (Icc a T) := by
    obtain ⟨j,i,l⟩ := z
    have hj := Nat.le_of_lt_succ j.val.isLt
    have hReg := CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L j.val) hF hΩ h1 hTop (μ j.val) (μ₀ j.val) (hTr j.val)
      (fun e=>(hProps j.val hj e).1) (fun e=>(hProps j.val hj e).2.1) (fun e=>(hProps j.val hj e).2.2.1)
      (fun e=>(hProps j.val hj e).2.2.2.1) (fun e=>(hProps j.val hj e).2.2.2.2.1) (fun e=>(hProps j.val hj e).2.2.2.2.2) (R L j.val:Plane)
    have hSub : Icc a T⊆Icc (0:ℝ) 1 := Icc_subset_Icc ha hT₁
    have hCenter (b:Fin 4) : ContinuousOn (centers (μ j.val) b) (Icc a T) :=
      (hReg.2.2.2.2.2.2.1 b).continuousOn.mono (by simpa only [uIcc_of_le zero_le_one] using hSub)
    by_cases h:l=i
    · simp only [f,h,if_pos]
      exact (hReg.2.2.1.mono hSub).sub continuousOn_const
    · simp only [f,h,if_false]
      exact continuousOn_const.sub ((hCenter i).sub (hCenter l)).norm
  let good := {t|U t}
  let orthant : Set (J×(Fin 4×Fin 4)→ℝ) := Set.pi univ (fun _=>Iic 0)
  have hPath : ContinuousOn (fun t z=>f z t) (Icc a T) := continuousOn_pi.mpr hFC
  have hClosed : IsClosed (good∩Icc a T) := by
    have hO : IsClosed orthant := isClosed_set_pi (fun _ _=>isClosed_Iic)
    convert hPath.preimage_isClosed_of_isClosed isClosed_Icc hO using 1
    ext t
    simpa only [good,orthant,mem_inter_iff,mem_ofPred_eq,mem_preimage,Set.mem_pi,mem_univ,true_implies,mem_Iic,hUeq] using
      (and_comm : ((∀ z,f z t≤0) ∧ t∈Icc a T) ↔ (t∈Icc a T ∧ ∀ z,f z t≤0))
  have hAll : Icc a T⊆good := hClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (weaken hEntry) (by
    intro t ht hPast'
    have hv : V t := by
      by_cases h:t=a
      · simpa only [h] using hEntry
      · exact improved t ⟨lt_of_le_of_ne ht.1 (Ne.symm h),ht.2.le⟩ (fun _ hz=>hPast' hz)
    have hNear : good∈𝓝[Icc a T] t := by
      have hFut : ∀ᶠ s in 𝓝[Icc a T] t,∀ z,f z s≤0 := Filter.eventually_all.mpr (fun z=>
        ((hFC z t (Ico_subset_Icc_self ht)).eventually (gt_mem_nhds (hVf t hv z))).mono (fun _ hs=>hs.le))
      exact hFut.mono (fun s hs=>(hUeq s).mpr hs)
    rw [←nhdsWithin_Ioc_eq_nhdsGT ht.2]
    exact (nhdsWithin_mono t (show Ioc t T⊆Icc a T from fun s hs=>⟨ht.1.trans hs.1.le,hs.2⟩)) hNear)
  have hU := extendPast (H:=T) (fun _ ht=>hAll ht)
  refine ⟨hU,?_,hHalf T ⟨ha.trans haT,le_rfl⟩ hU⟩
  intro t ht
  by_cases h:t=a
  · simpa only [h] using hEntry
  · exact improved t ⟨lt_of_le_of_ne ht.1 (Ne.symm h),ht.2⟩ (fun s hs=>hAll ⟨hs.1,hs.2.trans ht.2⟩)

end EulerLean.Patch.OriginalActivatedGeometryContinuation

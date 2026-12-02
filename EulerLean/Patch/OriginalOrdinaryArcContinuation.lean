import EulerLean.Patch.OriginalOrdinaryArcPrefixes
import EulerLean.Patch.OriginalOrdinaryArcStages
import Mathlib.Topology.Order.IntermediateValue

/-! Remove the current non-top arc's own pair/core stop on its genuinely
available original physical prefix. Other indices and the tested macro
carrier remain separate stopped data. No chart coordinate is continued
outside its chart: only raw radius and actual centroid distances are used. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalOrdinaryArcContinuation
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling CorrectedEnergyStatic ClusterCorrectedTransport
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedCurrentConcentrationC1
open HierarchySourceArcOutgoingInheritedDataUniformC1
open QuietHierarchyEulerParameterFamily (Parameters)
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

/-- The weak current arc pair/core guard is derived, not assumed. The
same physical phase, current packet and inherited age precede every query.
The upper endpoint can equal entry; no full-arc endpoint is required. -/
theorem on_original_tags
    {q L B δ rn ap C c Cfr hStar sEnt Tplus δtarget cstar Cgeometry CArc Cscalar ta H tcur Scur : ℝ}
    {N k : ℕ} {hq₀ : 1 < q}
    (hδ : 0 ≤ δ) (hrn : 0 < rn) (hrnmax : rn ≤ ap/64) (hap : 0 < ap) (hapmax : ap ≤ 1/2)
    (hta : 0 < ta) (htaH : ta ≤ H) (hH₁ : H ≤ 1)
    (hAvailable : (H-ta)/Scales.tau q L (k+1) ≤ Tplus) (hk : k+1 < N)
    (uOut uRef : ℝ → VortexState)
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀
      (QuietHierarchyEulerParameterFamily.initial q L B p))
    (p : Parameters q L B N)
    (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀
      (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ))
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (uOut 0) eT)
    (hFamily : OriginalOrdinaryArcPrefixes.OnFamily q L B δ rn ap C c Cfr hStar sEnt Tplus δtarget
      cstar Cgeometry CArc Cscalar uOut uRef N eQ p eT) (ψ : ℝ) :
    let n := k+1
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let Ω := fun h : Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))
    let Z := TransportedCanonicalReference.reference 1 (Ω 1)
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
    CurrentConcentrationData q L δ rn c C Cfr hStar sEnt tcur Scur n Ω μ → tcur+τ*Scur=ta →
    (∀ t ∈ Icc (0:ℝ) H,∀ j ≤ N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ t=>Z t+(Scales.R L j:Plane)) t ≤ δ*Scales.R L j) →
    (∀ t ∈ Icc (0:ℝ) ta,axes q L n (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) ta,core n t ≤ d*(rn/2)) →
    (∀ t ∈ Icc (0:ℝ) ta,(∑ i : Fin 4,variance (μ 1 n i t)) ≤ 8*C*(Scales.a q L n)^2) →
    (∀ t ∈ Icc (0:ℝ) H,∀ j ≤ k,axes q L j (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) H,∀ j ≤ k,core j t ≤ Scales.d q L j*rn) →
    (∀ t ∈ Icc (0:ℝ) H,∀ j ≤ N,k+1<j → ∀ i l : Fin 4,l≠i →
      (ap/2)*Scales.d q L j ≤ ‖centers (μ 1 j) i t-centers (μ 1 j) l t‖) →
    (∀ t ∈ Icc (0:ℝ) H,∀ j ≤ N,k+1<j → core j t ≤ Scales.d q L j*(ap/64)) →
    unstable q L n (μ 1) ta-unstable q L n (μ 0) ta=hStar →
    CurrentConcentrationData q L δ rn c C Cfr hStar sEnt tcur Scur n Ω μ ∧
    ∃ Φ : ℝ → ℝ,
      (∀ t ∈ Icc (0:ℝ) ta,axes q L n (μ 1) t=FullChartSmooth.inverseTuple
        ((action q L n (μ 1) t,unstable q L n (μ 1) t,stable q L n (μ 1) t),
          (Φ t,offset q L n (μ 1) t))) ∧
      InheritedData q L n (μ 1 n) ta C ∧
      (∀ t ∈ Icc ta H,core n t < d*(ap/64) ∧ ∀ i l : Fin 4,i≠l →
        d*(ap/2) < ‖centers (μ 1 n) i t-centers (μ 1 n) l t‖) ∧
      (∀ t ∈ Icc (0:ℝ) H,∀ j ≤ N,k<j →
        (∀ i l : Fin 4,l≠i → (ap/2)*Scales.d q L j ≤ ‖centers (μ 1 j) i t-centers (μ 1 j) l t‖) ∧
        core j t ≤ Scales.d q L j*(ap/64)) ∧
      ∀ T ∈ Icc ta H,OriginalOrdinaryArcOutgoing.PrefixData q L Tplus ta ((T-ta)/τ) δtarget (ap/32)
        cstar Cgeometry CArc Cscalar n uRef (Φ ta) (Ω 1) (μ 1) := by
  dsimp only
  intro hCurrent hCurrentEnd hMacro hPreBox hPreCore hPreVar hLowBox hLowCore hOtherGap hOtherCore hCross
  let n := k+1
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let μ := fun h : Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ
  let core := fun j=>SourceSupportRadiusContinuity.rawRadius
    (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ j)
    (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))) (centers (μ 1 j))
  have hd : 0 < d := Scales.d_pos q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hnN : n ≤ N := hk.le
  have hta₁ : ta ≤ 1 := htaH.trans hH₁
  have hTime {t : ℝ} (ht : t ∈ Icc (0:ℝ) ta) : t ∈ Icc (0:ℝ) H := ⟨ht.1,ht.2.trans htaH⟩
  obtain ⟨_,Φ,hΦ,hInherited,hArc⟩ := hFamily ψ k hk ta tcur Scur hta hta₁ hCurrent hCurrentEnd
    (fun t ht=>hMacro t (hTime ht)) hPreBox hPreCore hPreVar hCross
  obtain ⟨_,_,hBaseGap,_⟩ := OriginalFamilyAdjacentRadius.on_original_tags hδ hta₁ hrn hrnmax hap hapmax
    p (uOut 0) hTag ψ (fun t ht=>hMacro t (hTime ht))
    (fun t ht j hj=>by
      by_cases hjk : j≤k
      · exact hLowBox t (hTime ht) j hjk
      · have he : j=n := by dsimp only [n];omega
        subst j;exact hPreBox t ht)
    (fun t ht j hj=>by
      by_cases hjk : j≤k
      · exact hLowCore t (hTime ht) j hjk
      · have he : j=n := by dsimp only [n];omega
        subst j;exact (hPreCore t ht).trans (mul_le_mul_of_nonneg_left (half_le_self hrn.le) hd.le))
    (fun t ht j hj hnj=>hOtherGap t (hTime ht) j hj hnj)
    (fun t ht j hj hnj=>hOtherCore t (hTime ht) j hj hnj)
  let Weak := fun t=>core n t ≤ d*(ap/64) ∧ ∀ i l : Fin 4,i≠l →
    d*(ap/2) ≤ ‖centers (μ 1 n) i t-centers (μ 1 n) l t‖
  let Strict := fun t=>core n t < d*(ap/64) ∧ ∀ i l : Fin 4,i≠l →
    d*(ap/2) < ‖centers (μ 1 n) i t-centers (μ 1 n) l t‖
  have hBase (t : ℝ) (ht : t ∈ Icc (0:ℝ) ta) : Weak t := by
    refine ⟨(hPreCore t ht).trans (mul_le_mul_of_nonneg_left ?_ hd.le),?_⟩
    · linarith only [hrnmax,hrn.le]
    · intro i l hil
      simpa only [d,μ,ClusterCorrectedTransport.centers,mul_comm,Fin.reduceEq,ite_false] using hBaseGap t ht n hnN i l hil
  have hQuery (T : ℝ) (htT : T ∈ Icc ta H) (hWeak : ∀ t ∈ Icc ta T,Weak t) :
      OriginalOrdinaryArcOutgoing.PrefixData q L Tplus ta ((T-ta)/τ) δtarget (ap/32)
        cstar Cgeometry CArc Cscalar n uRef (Φ ta) (eT ψ).vorticity (μ 1) ∧ Strict T := by
    let S := (T-ta)/τ
    have hS : 0 ≤ S := div_nonneg (sub_nonneg.mpr htT.1) hτ.le
    have hST : S ≤ Tplus := (div_le_div_of_nonneg_right (sub_le_sub_right htT.2 ta) hτ.le).trans hAvailable
    have hEnd : ta+τ*S=T := by dsimp only [S];rw [mul_div_cancel₀ _ hτ.ne'];ring
    have hOwn (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : Weak t := by
      by_cases htBefore : t≤ta
      · exact hBase t ⟨ht.1,htBefore⟩
      · exact hWeak t ⟨(lt_of_not_ge htBefore).le,ht.2⟩
    have hAt := hArc T S (hta.trans_le htT.1) (htT.2.trans hH₁) hS hST hEnd.le
      (fun t ht=>hMacro t ⟨ht.1,ht.2.trans htT.2⟩)
      (fun t ht=>hLowBox t ⟨ht.1,ht.2.trans htT.2⟩)
      (fun t ht=>hLowCore t ⟨ht.1,ht.2.trans htT.2⟩)
      (fun t ht j hj hjk i l hli=>by
        by_cases he : j=n
        · subst j;exact (mul_comm _ _).le.trans ((hOwn t ht).2 i l hli.symm)
        · exact hOtherGap t ⟨ht.1,ht.2.trans htT.2⟩ j hj (by dsimp only [n] at he;omega) i l hli)
      (fun t ht j hj hjk=>by
        by_cases he : j=n
        · subst j;exact (hOwn t ht).1
        · exact hOtherCore t ⟨ht.1,ht.2.trans htT.2⟩ j hj (by dsimp only [n] at he;omega))
    refine ⟨hAt.1,?_⟩
    have hh := hAt.2 S ⟨hS,le_rfl⟩
    change core n (ta+τ*S) < d*(ap/64) ∧ ∀ i l : Fin 4,i≠l →
      d*(ap/2) < ‖centers (μ 1 n) i (ta+τ*S)-centers (μ 1 n) l (ta+τ*S)‖ at hh
    simpa only [hEnd] using hh
  have hEntry : Strict ta := (hQuery ta ⟨le_rfl,htaH⟩ (fun t ht=>hBase t ⟨hta.le.trans ht.1,ht.2⟩)).2
  obtain ⟨hFlow,hΩ,h1,hTop,_,hTags,hProps,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (uOut 0) hTag ψ
  have hReg := CanonicalQuietStopMonitorsC1.properties zero_lt_one hd hFlow hΩ h1 hTop
    (μ 1 n) (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ n) (hTags n)
    (fun i=>(hProps n hnN i).1) (fun i=>(hProps n hnN i).2.1) (fun i=>(hProps n hnN i).2.2.1)
    (fun i=>(hProps n hnN i).2.2.2.1) (fun i=>(hProps n hnN i).2.2.2.2.1)
    (fun i=>(hProps n hnN i).2.2.2.2.2) (Scales.R L n:Plane)
  have hSub : Icc ta H ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hta.le hH₁
  have hCoreC : ContinuousOn (core n) (Icc ta H) := hReg.2.2.1.mono hSub
  have hCentersC (i : Fin 4) : ContinuousOn (centers (μ 1 n) i) (Icc ta H) :=
    (hReg.2.2.2.2.2.2.1 i).continuousOn.mono (by simpa only [uIcc_of_le zero_le_one] using hSub)
  let f : Sum Unit (Fin 4×Fin 4) → ℝ → ℝ
    | .inl _,t=>core n t-d*(ap/64)
    | .inr (i,l),t=>if i=l then -1 else d*(ap/2)-‖centers (μ 1 n) i t-centers (μ 1 n) l t‖
  have hFC : ∀ j,ContinuousOn (f j) (Icc ta H) := by
    rintro (j|⟨i,l⟩)
    · exact hCoreC.sub continuousOn_const
    · by_cases he : i=l
      · simpa only [f,he,if_pos] using (continuousOn_const : ContinuousOn (fun _ : ℝ=>(-1:ℝ)) (Icc ta H))
      · simp only [f,he,if_false]
        intro t ht
        exact continuousWithinAt_const.sub (((hCentersC i) t ht).sub ((hCentersC l) t ht)).norm
  have hStrictFaces (t : ℝ) (ht : Strict t) : ∀ j,f j t < 0 := by
    rintro (j|⟨i,l⟩)
    · exact sub_neg.mpr ht.1
    · by_cases he : i=l
      · norm_num only [f,he,if_pos,neg_lt_zero]
      · simpa only [f,he,if_false] using sub_neg.mpr (ht.2 i l he)
  have hWeakFaces (t : ℝ) (ht : ∀ j,f j t ≤ 0) : Weak t := by
    refine ⟨sub_nonpos.mp (ht (.inl ())),?_⟩
    intro i l hil
    exact sub_nonpos.mp (by simpa only [f,hil,if_false] using ht (.inr (i,l)))
  have hAll := finite_faces f hFC (hStrictFaces ta hEntry)
    (fun T ht hPast=>hStrictFaces T (hQuery T ⟨ht.1.le,ht.2⟩
      (fun t htime=>hWeakFaces t (hPast t htime))).2)
  have hStrict (t : ℝ) (ht : t ∈ Icc ta H) : Strict t := by
    refine ⟨sub_neg.mp (hAll t ht (.inl ())),?_⟩
    intro i l hil
    exact sub_neg.mp (by simpa only [f,hil,if_false] using hAll t ht (.inr (i,l)))
  refine ⟨hCurrent,Φ,hΦ,hInherited,hStrict,?_,?_⟩
  · intro t ht j hj hjk
    by_cases he : j=n
    · subst j
      have hOwn : Weak t := by
        by_cases htBefore : t≤ta
        · exact hBase t ⟨ht.1,htBefore⟩
        · have hh:=hStrict t ⟨(lt_of_not_ge htBefore).le,ht.2⟩
          exact ⟨hh.1.le,fun i l hil=>(hh.2 i l hil).le⟩
      exact ⟨fun i l hli=>(mul_comm _ _).le.trans (hOwn.2 i l hli.symm),hOwn.1⟩
    · have hnj : k+1<j := by dsimp only [n] at he;omega
      exact ⟨hOtherGap t ht j hj hnj,hOtherCore t ht j hj hnj⟩
  · intro T ht
    exact (hQuery T ht (fun t htime=>by
      have hh:=hStrict t ⟨htime.1,htime.2.trans ht.2⟩
      exact ⟨hh.1.le,fun i l hil=>(hh.2 i l hil).le⟩)).1

end EulerLean.Patch.OriginalOrdinaryArcContinuation

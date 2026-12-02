import EulerLean.Patch.OriginalSmallChartActivation
import EulerLean.Patch.OriginalArcGeometryCoupling
import EulerLean.Patch.OriginalOrdinaryArcApplication

/-! On the original trajectory, a signed section supplies the initial
small-chart history for the following compact arc. The current pair and
every dormant receiver are continued to the scheduled physical deadline
together with the older donors on their tested mixed stages. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalMeasuredArcFromSection
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open ClusterCorrectedTransport SourceNormalizationJetsC1 OriginalMaterialDonorQuery
open MaterialCombinedGeometricStop MaterialGeometricFirstExit OriginalStageSeparation
open OriginalActivatedGeometryContinuation OriginalOrdinaryArcStages
open HierarchySourceCurrentWeightedDefectC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedCurrentConcentrationC1 HierarchySourceArcOutgoingInheritedDataUniformC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

theorem eventually_measure {q B δ rn ap c C Cfr hStar sEnt Csched : ℝ}
    (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64) (hrn : 0<rn) (hr : rn≤ap/64)
    (hap : 0<ap) (hap₁ : ap≤1/2) (hc : c≤ap/4) (hC : 1≤C)
    (hh : 0<hStar) (he : 0<sEnt) (hCs : 0≤Csched) (u : ℝ→VortexState) :
    ∀ᶠ L : ℝ in atTop,∀ {ε η Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate K
      Rp Cp Cg threshold target δaux cAux CgAux CArcAux Cscalar : ℝ} {N : ℕ} {hq₀ : 1<q},
    ∀ degrees : Finset ℕ,QuietNumericalData q L B ε δ rn η (2*C) degrees →
    ∀ (p : Parameters q L B N)
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → SelectedCurrentConcentrationCapability q L B δ rn c C Cfr hStar sEnt N p u eQ eT →
    ∀ (uRef : ℝ→VortexState) (qSection : Circle) (ψ : ℝ) (k : ℕ),k+1<N →
    let n := k+1
    let τ := tau q L n
    let Ω := fun b : Fin 2=>if b=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))
    let Z := TransportedCanonicalReference.reference 1 (Ω 1)
    let ρ := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane))
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
    let W := fun j=>region q L δ rn C j (Ω 1) (μ 1) μ₀ Weak
    let I := region q L δ rn C k (Ω 1) (μ 1) μ₀ Strict
    let U := fun j=>Higher (·≤·) q L ap j N (μ 1) core
    let V := fun j=>Higher (·<·) q L ap j N (μ 1) core
    OriginalOrdinaryArcPrefixes.OnFamily q L B δ rn ap C c Cfr hStar sEnt Tplus δaux cAux CgAux CArcAux Cscalar u uRef N eQ p eT →
    OriginalOrdinaryArcOutgoing.OrdinaryStages q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K hStar δ
      rn ap Rp Cp Cg threshold target uRef u qSection N (Ω 1) (μ 1) →
    (∀ j : ℕ,∀ t∈Icc (0:ℝ) 1,SelectedTriggeredLevelErrorSmallHelper.stateError q L B
      (HierarchySourceActionIntegralC1.actionConstant (2*C)) (HierarchySourceStableBoundC1.stableConstant (2*C))
      (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) j t≤threshold) →
    ∀ ta tcur Scur : ℝ,0<ta → 0≤Tplus →
    let H := time ta τ Tplus
    H≤1 → H≤Csched*(∑ j∈Finset.Icc n N,tau q L j*(1+ell q L j)) →
    CurrentConcentrationData q L δ rn c C Cfr hStar sEnt tcur Scur n Ω μ → tcur+τ*Scur=ta →
    physicalDifference q L n μ ta=hStar →
    (∀ t∈Icc (0:ℝ) ta,W n t) → (∀ t∈Icc (0:ℝ) ta,∀ j≤N,ρ j t≤δ*R L j) →
    (∀ t∈Icc (0:ℝ) ta,U n t) →
    (∀ T∈Icc ta H,(∀ t∈Icc (0:ℝ) T,∀ j≤N,ρ j t≤δ*R L j) →
      (∀ t∈Icc (0:ℝ) T,∀ j≤N,StageBounds q L rn ap j (μ 1 j) (core j t) t) → V n T) →
    (∀ t∈Icc (0:ℝ) H,W k t) ∧ (∀ t∈Icc (0:ℝ) H,I t) ∧
    (∀ t∈Icc (0:ℝ) H,U k t) ∧ (∀ t∈Icc ta H,V k t) ∧
    (∀ t∈Icc (0:ℝ) H,∀ j≤N,ρ j t<δ*R L j/2) ∧
    (∀ j : Fin (N+1),(j:ℕ)≤k → CurrentConcentrationData q L δ rn c C Cfr hStar sEnt 0 (H/tau q L j) j Ω μ ∧
        ∀ t∈Icc (0:ℝ) H,|physicalDifference q L j μ t|≤hStar/2) ∧
    ∃ Φ : ℝ→ℝ,(∀ t∈Icc (0:ℝ) ta,axes q L n (μ 1) t=FullChartSmooth.inverseTuple
      ((action q L n (μ 1) t,unstable q L n (μ 1) t,stable q L n (μ 1) t),(Φ t,offset q L n (μ 1) t))) ∧
      InheritedData q L n (μ 1 n) ta C ∧ FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
        Rp Cp Cg target H ta (Φ ta) uRef u qSection N k (Ω 1) (μ 1) := by
  filter_upwards [OriginalArcGeometryCoupling.eventually_continue (B:=B) (Cfr:=Cfr) hq hδ hδ₁ hrn hr hap hap₁ hc hC hh he hCs u] with L hBoth
  intro ε η Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate K Rp Cp Cg threshold target δaux cAux CgAux CArcAux Cscalar N hq₀
    degrees hNum p eQ eT hQ hTag hMatch hConc uRef qSection ψ k hk
  dsimp only
  intro hFamily hStages hSmall ta tcur Scur hta hTplus hH₁ hSchedule hCur hEnd hCross hW hM hPast hOlder
  let n := k+1
  let τ := tau q L n
  let H := time ta τ Tplus
  let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω := (eT ψ).vorticity
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
  let W := fun j=>region q L δ rn C j Ω (μ 1) μ₀ Weak
  let U := fun j=>Higher (·≤·) q L ap j N (μ 1) core
  let V := fun j=>Higher (·<·) q L ap j N (μ 1) core
  have hτ : 0<τ := tau_pos q L n
  have htaH : ta≤H := le_add_of_nonneg_right (mul_nonneg hτ.le hTplus)
  have hta₁ := htaH.trans hH₁
  have hSelf (t : ℝ) (ht : t∈Icc (0:ℝ) ta) := hW t ht (Fin.last n)
  obtain ⟨_,Φ,hΦ,hIn,hArc⟩ := hFamily ψ k hk ta tcur Scur hta hta₁ hCur hEnd hM
    (fun t ht=>(hSelf t ht).2.2.2) (fun t ht=>(hSelf t ht).1) (fun t ht=>(hSelf t ht).2.2.1) hCross
  have hStart := OriginalSmallChartActivation.before_section hδ.le hta₁ hrn hr hap₁ hk.le p (u 0) hTag ψ hM hW
  have hBase (t:ℝ) (ht:t∈Icc (0:ℝ) ta) : U k t := by
    intro j hj hkj
    by_cases hnj : n<j
    · exact hPast t ht j hj hnj
    · have hjn : j=n := by dsimp only [n] at *;omega
      subst j
      exact ⟨(hStart t ht n le_rfl).1.le,fun i l hil=>((hStart t ht n le_rfl).2 i l hil).le⟩
  have hLow {m:ℕ} {t:ℝ} (hw:W m t) (j:ℕ) (hj:j≤m) :
      axes q L j (μ 1) t∈SourceQuietChartClosure.sourceBox ∧ core j t≤d q L j*rn :=
    let w := hw ⟨j,Nat.lt_succ_of_le hj⟩
    ⟨w.2.2.2,w.1.trans (mul_le_mul_of_nonneg_left (half_le_self hrn.le) (d_pos q L j).le)⟩
  have hTests {m:ℕ} {t:ℝ} (hw:W m t) (hu:U m t) (j:ℕ) (hj:j≤N) : StageBounds q L rn ap j (μ 1 j) (core j t) t := by
    by_cases h:j≤m
    · exact Or.inl (hLow hw j h)
    · exact Or.inr ⟨(hu j hj (lt_of_not_ge h)).2,(hu j hj (lt_of_not_ge h)).1⟩
  have hEntry : V k ta := by
    have hOld := hOlder ta ⟨le_rfl,htaH⟩ hM (fun t ht=>hTests (hW t ht) (hPast t ht))
    intro j hj hkj
    by_cases hnj : n<j
    · exact hOld j hj hnj
    · have hjn : j=n := by dsimp only [n] at *;omega
      subst j
      exact hStart ta ⟨hta.le,le_rfl⟩ n le_rfl
  obtain ⟨hLowW,hLowI,hHighW,hHighI,hMacro,hDormant⟩ := hBoth degrees hNum p eQ eT hQ hTag hMatch hConc ψ k
    (Nat.lt_trans (Nat.lt_succ_self k) hk) (hta.trans_le htaH) hta.le htaH hH₁ hSchedule hBase hEntry (by
      intro T hT hLW hHW hMacro
      have hOld := hOlder T ⟨hT.1.le,hT.2⟩ hMacro (fun t ht=>hTests (hLW t ht) (hHW t ht))
      intro j hj hkj
      by_cases hnj : n<j
      · exact hOld j hj hnj
      · have hjn : j=n := by dsimp only [n] at *;omega
        subst j
        let S := (T-ta)/τ
        have hS : 0≤S := div_nonneg (sub_nonneg.mpr hT.1.le) hτ.le
        have hST : S≤Tplus := (div_le_iff₀ hτ).2 (by
          have hBound : T≤ta+τ*Tplus := hT.2
          linarith only [hBound,mul_comm Tplus τ])
        have hCurrentTime : ta+τ*S=T := by dsimp only [S];rw [mul_div_cancel₀ _ hτ.ne'];ring
        have hAt := hArc T S (hta.trans hT.1) (hT.2.trans hH₁) hS hST hCurrentTime.le hMacro
          (fun t ht j hj=>(hLow (hLW t ht) j hj).1) (fun t ht j hj=>(hLow (hLW t ht) j hj).2)
          (fun t ht j hj hkj=>(hHW t ht j hj hkj).2) (fun t ht j hj hkj=>(hHW t ht j hj hkj).1)
        have hAtEnd := hAt.2 S ⟨hS,le_rfl⟩
        change core n (ta+τ*S)<d q L n*(ap/64) ∧ ∀ i l : Fin 4,i≠l → d q L n*(ap/2)<
          ‖centers (μ 1 n) i (ta+τ*S)-centers (μ 1 n) l (ta+τ*S)‖ at hAtEnd
        rw [hCurrentTime] at hAtEnd
        exact ⟨hAtEnd.1,fun i l hil=>(mul_comm _ _).le.trans_lt (hAtEnd.2 i l hil.symm)⟩)
  refine ⟨hLowW,hLowI,hHighW,hHighI,hMacro,hDormant,Φ,hΦ,hIn,?_⟩
  exact at_original_entry hq hδ hδ₁ hrn hap hap₁ hr hC (hta.trans_le htaH) hH₁ hta hTplus le_rfl hk
    degrees hNum uRef u qSection eQ p eT hQ hTag hMatch ψ Φ hSmall hStages hIn
    (fun t ht j hj=>(hMacro t ht j hj).le.trans (half_le_self (mul_nonneg hδ.le (R_pos L j).le)))
    (fun t ht=>(hSelf t ht).2.2.2) (fun t ht=>(hSelf t ht).1) (fun t ht=>(hSelf t ht).2.2.1)
    (fun t ht j hj=>(hLow (hLowW t ht) j hj).1) (fun t ht j hj=>(hLow (hLowW t ht) j hj).2)
    (fun t ht j hj hkj=>(hHighW t ht j hj hkj).2) (fun t ht j hj hkj=>(hHighW t ht j hj hkj).1) hΦ hCross

end EulerLean.Patch.OriginalMeasuredArcFromSection

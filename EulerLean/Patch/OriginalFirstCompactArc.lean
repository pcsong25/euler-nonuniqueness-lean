import EulerLean.Patch.OriginalMeasuredArcFromSection
import EulerLean.Patch.OriginalFirstArcTopHistory
import EulerLean.Patch.OriginalSectionTimeContinuity
import EulerLean.Patch.OriginalFirstReceiverCrossing

/-! The first ordinary compact arc uses only the original top donor.
The physical deadline comes from the first signed section and the fixed
schedule. Its positive entry is the canonical earliest physical hit. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFirstCompactArc
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open ClusterCorrectedTransport SourceNormalizationJetsC1 OriginalMaterialDonorQuery
open MaterialCombinedGeometricStop MaterialGeometricFirstExit OriginalStageSeparation
open OriginalActivatedGeometryContinuation OriginalOrdinaryArcStages
open HierarchySourceCurrentWeightedDefectC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedCurrentConcentrationC1 HierarchySourceArcOutgoingInheritedDataUniformC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

open OriginalFirstReceiverCrossing OriginalSectionTimeContinuity OriginalReceiverSectionSchedule
open ReceiverShootingPhaseInterval StoppedWeightedReceiverCrossing

/-- Geometric history and measured full arc on the original clock,
with the reconstructed entry angle and inherited packet retained. -/
def ArcData (q L δ rn ap c C Cfr hStar sEnt Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate K
    Rp Cp Cg target ta : ℝ) (N k : ℕ) (Ω : Fin 2→ℝ→Plane→ℝ) (μ : Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (μ₀ : ℕ→Fin 4→Plane→ℝ) (uRef u : ℝ→VortexState) (qSection : Circle) : Prop :=
    let n := k+1
    let H := time ta (tau q L n) Tplus
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))
    let Z := TransportedCanonicalReference.reference 1 (Ω 1)
    let ρ := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane))
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
    let W := fun j=>region q L δ rn C j (Ω 1) (μ 1) μ₀ Weak
    let I := region q L δ rn C k (Ω 1) (μ 1) μ₀ Strict
    let U := fun j=>Higher (·≤·) q L ap j N (μ 1) core
    let V := fun j=>Higher (·<·) q L ap j N (μ 1) core
    (∀ t∈Icc (0:ℝ) H,W k t) ∧ (∀ t∈Icc (0:ℝ) H,I t) ∧
    (∀ t∈Icc (0:ℝ) H,U k t) ∧ (∀ t∈Icc ta H,V k t) ∧
    (∀ t∈Icc (0:ℝ) H,∀ j≤N,ρ j t<δ*R L j/2) ∧
    (∀ j : Fin (N+1),(j:ℕ)≤k → CurrentConcentrationData q L δ rn c C Cfr hStar sEnt 0 (H/tau q L j) j Ω μ ∧
        ∀ t∈Icc (0:ℝ) H,|physicalDifference q L j μ t|≤hStar/2) ∧
    ∃ Φ : ℝ→ℝ,(∀ t∈Icc (0:ℝ) ta,axes q L n (μ 1) t=FullChartSmooth.inverseTuple
      ((action q L n (μ 1) t,unstable q L n (μ 1) t,stable q L n (μ 1) t),(Φ t,offset q L n (μ 1) t))) ∧
      InheritedData q L n (μ 1 n) ta C ∧ FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
        Rp Cp Cg target H ta (Φ ta) uRef u qSection N k (Ω 1) (μ 1)

theorem eventually_from_section {q B δ rn ap c C Cfr hStar sEnt Tplus : ℝ}
    (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64) (hrn : 0<rn) (hr : rn≤ap/64)
    (hap : 0<ap) (hap₁ : ap≤1/2) (hc : c≤ap/4) (hC : 1≤C)
    (hh : 0<hStar) (he : 0<sEnt) (entrance : Fin 2→ℝ) (he₀ : 0<entrance 0)
    (hArc : 0≤Tplus) (u : ℝ→VortexState) :
    let Cs := coefficient lambda cw hStar Tplus entrance
    ∀ᶠ L : ℝ in atTop,∀ {ε η Ta b δarc cstar Cgeometry CArc Ctime Cstate K
      Rp Cp Cg threshold target δaux cAux CgAux CArcAux Cscalar : ℝ} {N : ℕ} {hq₀ : 1<q},
    ∀ degrees : Finset ℕ,QuietNumericalData q L B ε δ rn η (2*C) degrees →
    ∀ (p : Parameters q L B N)
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → SelectedCurrentConcentrationCapability q L B δ rn c C Cfr hStar sEnt N p u eQ eT →
    ∀ (uRef : ℝ→VortexState) (qSection : Circle) (ψ : ℝ) (φ : ℝ→ℝ) (k : ℕ),N=(k+1)+1 →
    let n := k+1
    let τ := tau q L n
    let Ω := fun b : Fin 2=>if b=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    OriginalOrdinaryArcPrefixes.OnFamily q L B δ rn ap C c Cfr hStar sEnt Tplus δaux cAux CgAux CArcAux Cscalar u uRef N eQ p eT →
    OriginalOrdinaryArcOutgoing.OrdinaryStages q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K hStar δ
      rn ap Rp Cp Cg threshold target uRef u qSection N (Ω 1) (μ 1) →
    (∀ j : ℕ,∀ t∈Icc (0:ℝ) 1,SelectedTriggeredLevelErrorSmallHelper.stateError q L B
      (HierarchySourceActionIntegralC1.actionConstant (2*C)) (HierarchySourceStableBoundC1.stableConstant (2*C))
      (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) j t≤threshold) →
    ∀ Rt Ct Gt : ℝ,Rt≤ap/64 → OriginalMixedTopPastCoverage.OnFamily q L B δ rn ap Rt Ct Gt K N p u eT →
    ∀ Λ tol Cz Mr A Cboot bound rateBound : ℝ,
    let V := schedule lambda (entrance 0) cw hStar*(1+ell q L n)
    let D := physicalDifference q L n μ
    let ta := firstTime D hStar
    Cs*OriginalSectionSchedule.duration q L n N<1 →
    Section q L δ rn c C Cfr sEnt Λ 0 (entrance 0) V ψ 0 tol Cz Mr A Cboot hStar bound rateBound N n Ω μ μ₀ u φ →
    (∃ v∈Ioo (entrance 0) V,ta=time 0 τ v) ∧ 0<ta ∧
      time ta τ Tplus≤Cs*OriginalSectionSchedule.duration q L n N ∧ time ta τ Tplus<1 ∧
      ArcData q L δ rn ap c C Cfr hStar sEnt Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate K
        Rp Cp Cg target ta N k Ω μ μ₀ uRef u qSection := by
  let Cs := coefficient lambda cw hStar Tplus entrance
  have hCs : 0≤Cs := coefficient_nonneg he₀.le hArc
  filter_upwards [OriginalMeasuredArcFromSection.eventually_measure (B:=B) (Cfr:=Cfr) hq hδ hδ₁ hrn hr hap hap₁ hc hC hh he hCs u,
    OriginalFirstArcTopHistory.eventually_before_section (B:=B) hq hδ hδ₁ hrn hr hap hap₁ u] with L hMeasure hBefore
  intro ε η Ta b δarc cstar Cgeometry CArc Ctime Cstate K Rp Cp Cg threshold target δaux cAux CgAux CArcAux Cscalar N hq₀
    degrees hNum p eQ eT hQ hTag hMatch hConc uRef qSection ψ φ k hN
  dsimp only
  intro hFamily hStages hSmall Rt Ct Gt hRt hTop Λ tol Cz Mr A Cboot bound rateBound hUnit hSigned
  let n := k+1
  let τ := tau q L n
  let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let D := physicalDifference q L n μ
  have hn : n<N := by omega
  have hτ : 0<τ := tau_pos q L n
  have hPast : (0:ℝ)≤Cs*OriginalSectionSchedule.duration q L (n+1) N := by
    rw [show n+1=N from hN.symm,OriginalSectionSchedule.top,mul_zero]
  have hSchedule := from_previous_section (lam:=lambda) (c:=cw) (hStar:=hStar) 0 hq hNum.1 hn he₀.le hArc hPast hUnit
  obtain ⟨v,hv,hD,hW,_,hEarlier,_,hCur,_⟩ := hSigned
  let ta := time 0 τ v
  let H := time ta τ Tplus
  have hta : 0<ta := by simpa only [ta,time,zero_add] using mul_pos hτ (he₀.trans hv.1)
  have htaH : ta≤H := le_add_of_nonneg_right (mul_nonneg hτ.le hArc)
  have hTotal : H≤Cs*OriginalSectionSchedule.duration q L n N := hSchedule.2.2.2 v hv.2.le Tplus le_rfl
  have hH₁ := hTotal.trans_lt hUnit
  have hta₁ := htaH.trans hH₁.le
  have hFirst : firstTime D hStar=ta := firstTime_eq ⟨hta.le,hta₁⟩ hD
    (fun z hz=>(le_abs_self _).trans_lt (hEarlier z hz))
  change (∃ v∈_,firstTime D hStar=time 0 τ v) ∧ _
  rw [hFirst]
  refine ⟨⟨v,hv,rfl⟩,hta,hTotal,hH₁,?_⟩
  obtain ⟨hM,hHigh,_⟩ := hBefore hNum.2.2.2.2.2.2.2.2.2.1 p hTag hTop hRt hN hta hta₁ ψ hW
  have hInclusive := hTotal.trans (mul_le_mul_of_nonneg_left (OriginalSectionSchedule.le_inclusive hq hNum.1 n N) hCs)
  exact hMeasure degrees hNum p eQ eT hQ hTag hMatch hConc uRef qSection ψ k hn hFamily hStages hSmall
    ta 0 v hta hArc hH₁.le hInclusive hCur rfl hD hW hM hHigh (fun T hT hM hStages=>
      (OriginalFirstArcTopHistory.tested hRt hN p u hTop ψ T (hta.trans_le hT.1) (hT.2.trans hH₁.le)
        hM (fun t ht j hj=>hStages t ht j hj.le)).1 T ⟨(hta.trans_le hT.1).le,le_rfl⟩)

end EulerLean.Patch.OriginalFirstCompactArc

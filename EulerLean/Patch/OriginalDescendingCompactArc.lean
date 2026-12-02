import EulerLean.Patch.OriginalDescendingPositiveSection
import EulerLean.Patch.OriginalMeasuredSectionContinuity

/-! The next compact arc follows on the same original physical history.
Every older donor can be queried at each tested endpoint, including the
entry into the arc. The full measured section is then continuous on
any surviving closed parameter interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalDescendingCompactArc
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open OriginalDonorHistoryWindow OriginalFirstCompactArc OriginalActivatedGeometryContinuation
open OriginalMaterialDonorQuery MaterialGeometricFirstExit MaterialCombinedGeometricStop
open SourceNormalizationJetsC1 OriginalDescendingPositiveSection OriginalFixedOrdinaryArcFamily
open OriginalFirstReceiverCrossing OriginalSectionTimeContinuity OriginalMeasuredSectionContinuity
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedCurrentConcentrationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

theorem eventually_after_section {q B δ rn ap c C Cfr hStar sEnt Cs : ℝ}
    (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64) (hrn : 0<rn) (hr : rn≤ap/64)
    (hap : 0<ap) (hap₁ : ap≤1/2) (hc : c≤ap/4) (hC : 1≤C) (hh : 0<hStar)
    (he : 0<sEnt) (hCs : 0≤Cs) (u : ℝ→VortexState) (P : Arc) (hTplus : 0≤P.Tplus) :
    ∀ᶠ L : ℝ in atTop,∀ {ε η K threshold target Λ ent V θ ζ tol Cz Mr A Cboot bound rateBound : ℝ} {N k : ℕ} {hq₀ : 1<q},
    ∀ degrees : Finset ℕ,QuietNumericalData q L B ε δ rn η (2*C) degrees →
    ∀ (p : Parameters q L B N)
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → SelectedCurrentConcentrationCapability q L B δ rn c C Cfr hStar sEnt N p u eQ eT →
    Ready q L B δ rn ap c C Cfr hStar sEnt K threshold target u P N eQ p eT → EntrySmall q L B C threshold →
    ∀ (ψ : ℝ) (φ : ℝ→ℝ) (v : ℕ→Donor),k+1<N → 0≤ent →
    let n := k+1
    let te := exitTime q L n (v n)
    let Ω := fun b : Fin 2=>if b=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let ta := firstTime (physicalDifference q L n μ) hStar
    Cs*OriginalSectionSchedule.duration q L n N<1 →
    (∀ m,n≤m → m+1≤N → History q L δ rn ap K P.Ccover N m (v m) (Ω 1) (μ 1) μ₀ u ∧ exitTime q L m (v m)≤te) →
    Section q L δ rn c C Cfr sEnt Λ te ent V θ ζ tol Cz Mr A Cboot hStar bound rateBound N n Ω μ μ₀ u φ →
    Past q L δ rn ap C hStar te ent V P.Tplus Cs N n Ω μ μ₀ →
    ArcData q L δ rn ap c C Cfr hStar sEnt P.Tplus P.Ta P.b P.δarc P.cstar P.Cgeometry P.CArc P.Ctime
      P.Cstate K P.Rpair P.Cpair P.Cgrowth target ta N k Ω μ μ₀ P.reference u P.rotation := by
  filter_upwards [OriginalMeasuredArcFromSection.eventually_measure (B:=B) (Cfr:=Cfr) hq hδ hδ₁ hrn hr hap hap₁ hc hC hh he hCs u] with L hNext
  intro ε η K threshold target Λ ent V θ ζ tol Cz Mr A Cboot bound rateBound N k hq₀ degrees hNum
    p eQ eT hQ hTag hMatch hConc hReady hSmall ψ φ v hk hent
  dsimp only
  intro hUnit hRows hSection hPast
  let n := k+1
  let τ := tau q L n
  let te := exitTime q L n (v n)
  let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let D := physicalDifference q L n μ
  let ta := firstTime D hStar
  obtain ⟨_,heta,hta,hSchedule,hHit,hEarlier,hW,_,hHigher,hMacro⟩ := hPast
  obtain ⟨s,hs,hD,_,_,hPrior,_,hCur,_⟩ := hSection
  let T := time te τ s
  have hAdj := (hRows n le_rfl hk).1
  have hte : 0≤te := add_nonneg hAdj.1 (mul_nonneg (tau_pos q L (n+1)).le hAdj.2.1)
  have hT : 0≤T := add_nonneg hte (mul_nonneg (tau_pos q L n).le (hent.trans hs.1.le))
  have hEq : T=ta := by
    apply le_antisymm
    · by_contra! h
      exact ((le_abs_self (D ta)).trans_lt (hPrior ta ⟨heta.le,h⟩)).ne hHit
    · by_contra! h
      exact ((le_abs_self (D T)).trans_lt (hEarlier T ⟨hT,h⟩)).ne hD
  have hH₁ := hSchedule.trans_lt hUnit
  have hSch := hSchedule.trans (mul_le_mul_of_nonneg_left (OriginalSectionSchedule.le_inclusive hq hNum.1 n N) hCs)
  exact hNext degrees hNum p eQ eT hQ hTag hMatch hConc P.reference P.rotation ψ k hk hReady.2 (hReady.1 ψ)
    hSmall ta te s hta.1 hTplus hH₁.le hSch hCur hEq hHit hW hMacro hHigher (by
      intro H hH hM hStages j hj hnj
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
      have hnm : n≤m := by omega
      have r := hRows m hnm hj
      have hHist := r.1.2.2.2.2.2.2 H (hta.1.trans_le hH.1) (hH.2.trans hH₁.le) hM (fun t ht j hj _=>hStages t ht j hj)
      exact hHist.2.1 H ⟨r.2.trans (heta.le.trans hH.1),le_rfl⟩)

end EulerLean.Patch.OriginalDescendingCompactArc

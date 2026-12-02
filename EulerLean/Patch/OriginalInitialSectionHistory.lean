import EulerLean.Patch.OriginalDescendingPositiveSection

/-! Put the first positive section, including the cutoff-one case, on the
same physical schedule and past-history statement as the lower sections. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalInitialSectionHistory
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open OriginalDonorHistoryWindow OriginalFirstCompactArc OriginalActivatedGeometryContinuation
open OriginalMaterialDonorQuery MaterialGeometricFirstExit MaterialCombinedGeometricStop
open SourceNormalizationJetsC1 OriginalDescendingPositiveSection OriginalFixedOrdinaryArcFamily
open OriginalFirstReceiverCrossing OriginalSectionTimeContinuity OriginalReceiverSectionSchedule
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchySourceCurrentWeightedDefectC1
open StoppedWeightedReceiverCrossing ReceiverShootingPhaseInterval
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

theorem initial_difference {q L B : ℝ} {N : ℕ} {hq₀ : 1<q} (p : Parameters q L B N) (u : ℝ→VortexState)
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hMatch : LowerMatchingData q L B N p u eQ eT) (ψ : ℝ) (n : Fin (N+1)) (hn : (n:ℕ)<N) :
    let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    physicalDifference q L n μ 0=0 := by
  have hAxes : axes q L n (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ) 0=axes q L n (QuietHierarchyInitialCarrier.tag eQ p) 0 := by
    unfold axes
    congr 1
    funext i
    rw [(hMatch ψ n hn i).2.2.1]
  simp only [physicalDifference,unstable,ite_true,Fin.isValue,one_ne_zero,ite_false,hAxes,sub_self]

theorem eventually_past {q B δ rn ap hStar Tplus : ℝ}
    (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64) (hrn : 0<rn) (hr : rn≤ap/64)
    (hap : 0<ap) (hap₁ : ap≤1/2) (ent : Fin 2→ℝ) (he₀ : 0≤ent 0) (hArc : 0≤Tplus)
    (u : ℝ→VortexState) :
    let Cs := coefficient lambda cw hStar Tplus ent
    ∀ᶠ L : ℝ in atTop,(∀ j : ℕ,B*ReferenceBox.width q L j<1/16) →
    ∀ {C K Rp Cp Cg c Cfr sEnt Λ tol Cz Mr A Cboot bound rateBound : ℝ} {N : ℕ} {hq₀ : 1<q}
      (p : Parameters q L B N)
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    OriginalMixedTopPastCoverage.OnFamily q L B δ rn ap Rp Cp Cg K N p u eT → Rp≤ap/64 →
    ∀ (ψ : ℝ) (φ : ℝ→ℝ) (n : ℕ),N=n+1 →
    let Ω := fun b : Fin 2=>if b=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let V := schedule lambda (ent 0) cw hStar*(1+ell q L n)
    Cs*OriginalSectionSchedule.duration q L n N<1 →
    Section q L δ rn c C Cfr sEnt Λ 0 (ent 0) V ψ 0 tol Cz Mr A Cboot hStar bound rateBound N n Ω μ μ₀ u φ →
    Past q L δ rn ap C hStar 0 (ent 0) V Tplus Cs N n Ω μ μ₀ := by
  let Cs := coefficient lambda cw hStar Tplus ent
  filter_upwards [eventually_ge_atTop (Real.log 8),OriginalFirstArcTopHistory.eventually_before_section (B:=B) hq hδ hδ₁ hrn hr hap hap₁ u] with L hL hBefore
  intro hWidth C K Rp Cp Cg c Cfr sEnt Λ tol Cz Mr A Cboot bound rateBound N hq₀ p eQ eT hTag hTop hRp ψ φ n hn
  dsimp only
  intro hUnit hSection
  let τ := tau q L n
  let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let D := physicalDifference q L n μ
  have hClock : (0:ℝ)≤Cs*OriginalSectionSchedule.duration q L (n+1) N := by rw [←hn,OriginalSectionSchedule.top,mul_zero]
  have hsched := from_previous_section (lam:=lambda) (c:=cw) (hStar:=hStar) 0 hq hL (show n<N by omega) he₀ hArc hClock hUnit
  obtain ⟨s,hs,hHit,hW,hI,hPrior,_,_,_⟩ := hSection
  let ta := time 0 τ s
  have hta : 0<ta := by simpa only [ta,time,zero_add] using mul_pos (tau_pos q L n) (he₀.trans_lt hs.1)
  have hTotal := hsched.2.2.2 s hs.2.le Tplus le_rfl
  have hta₁ : ta<1 := (le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le hArc)).trans_lt (hTotal.trans_lt hUnit)
  have hEq := firstTime_eq (D:=D) (t:=ta) ⟨hta.le,hta₁.le⟩ hHit (fun t ht=>(le_abs_self _).trans_lt (hPrior t ht))
  obtain ⟨hM,hHigh,_⟩ := hBefore hWidth p hTag hTop hRp hn hta hta₁.le ψ hW
  change (∃ s∈_,firstTime D hStar=time 0 τ s) ∧ _
  rw [hEq]
  exact ⟨⟨s,hs,rfl⟩,hta,⟨hta,hta₁⟩,hTotal,hHit,hPrior,hW,hI ta ⟨hta.le,le_rfl⟩,hHigh,hM⟩

end EulerLean.Patch.OriginalInitialSectionHistory

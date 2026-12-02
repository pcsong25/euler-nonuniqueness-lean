import EulerLean.Patch.OriginalDescendingReceiverEntry
import EulerLean.Patch.OriginalJointPositiveCrossing
import EulerLean.Patch.OriginalFirstReceiverCrossing
import EulerLean.Patch.OriginalSectionTimeContinuity

/-! On an allowed relative phase interval the previously measured donors
force the next original positive section. All prehistory, the physical
schedule and the higher material geometry refer to this same solution. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalDescendingPositiveSection
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open OriginalDonorHistoryWindow OriginalDescendingReceiverEntry OriginalFirstReceiverCrossing
open OriginalActivatedGeometryContinuation OriginalMaterialDonorQuery OriginalStageSeparation
open MaterialGeometricFirstExit MaterialCombinedGeometricStop OriginalReceiverStoppedCharts
open MaterialReceiverSectionPhase ReceiverShootingPhaseInterval OriginalSectionTimeContinuity
open StoppedWeightedReceiverCrossing OriginalReceiverSectionSchedule SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1 PresectionDonorCoverage
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

/-- Geometric and chronological consequences at the true earliest signed level. -/
def Past (q L δ rn ap C hStar te ent V Tplus Cs : ℝ) (N k : ℕ)
    (Ω : Fin 2→ℝ→Plane→ℝ) (μ : Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ) : Prop :=
  let τ := tau q L k
  let D := physicalDifference q L k μ
  let ta := firstTime D hStar
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))
  let Z := TransportedCanonicalReference.reference 1 (Ω 1)
  let ρ := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane))
  let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
  (∃ s∈Ioo ent V,ta=time te τ s) ∧ te<ta ∧ ta∈Ioo (0:ℝ) 1 ∧
    time ta τ Tplus≤Cs*OriginalSectionSchedule.duration q L k N ∧ D ta=hStar ∧
    (∀ t∈Ico (0:ℝ) ta,|D t|<hStar) ∧
    (∀ t∈Icc (0:ℝ) ta,region q L δ rn C k (Ω 1) (μ 1) μ₀ Weak t) ∧
    region q L δ rn C k (Ω 1) (μ 1) μ₀ Strict ta ∧
    (∀ t∈Icc (0:ℝ) ta,Higher (·≤·) q L ap k N (μ 1) core t) ∧
    ∀ t∈Icc (0:ℝ) ta,∀ j≤N,ρ j t≤δ*R L j

theorem eventually_on_phase {q B δ rn ap Cg Tplus hStar : ℝ}
    (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64) (hrn : 0<rn) (hr : rn≤ap/64)
    (hap : 0<ap) (hap₁ : ap≤1/2) (hCg : 1≤Cg) (hArc : 0≤Tplus)
    (hh : 0<hStar) (ent : Fin 2→ℝ) (he₀ : 0≤ent 0) (he₁ : 0≤ent 1) (u : ℝ→VortexState) :
    let Cs := coefficient lambda cw hStar Tplus ent
    ∀ᶠ L : ℝ in atTop,(∀ j : ℕ,B*ReferenceBox.width q L j<1/16) →
    ∀ {C K Ccover c Cfr sEnt Λ bound rateBound Cz Mr A Cboot tol : ℝ} {N : ℕ} {hq₀ : 1<q}
      (p : Parameters q L B N)
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    ∀ (ψ : ℝ) (k : Fin (N+1)) (v : ℕ→Donor) (θ : ℝ) (φ : ℝ→ℝ),(k:ℕ)<N →
    let w := v k
    let te := exitTime q L k w
    let V := schedule lambda (ent 1) cw hStar*(1+ell q L k)
    let Ω := fun b : Fin 2=>if b=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    w.Cgrowth=Cg → 0<w.Rpair → w.Rpair<3*rn/4 → w.Rpair≤ap/64 →
    0≤w.ζ → w.ζ≤mStar/(32*Cz) → w.ζ+(eta q L ((k:ℕ)+1))^2≤min 1 (OutgoingPairGrowthGuardSmall.allowance Cg) →
    tol≤mStar/(32*(1+Cboot)) →
    SelectedMaterialOrdinaryGeometry.OnFamily q L B K ap δ rn C Λ w.Cpair w.Cgrowth w.Cgeometry Ccover Cs
      c Cfr sEnt bound rateBound Cz Mr (ent 1) A Cboot hStar tol N p u eQ eT →
    (∀ m,(k:ℕ)≤m → m+1≤N → History q L δ rn ap K Ccover N m (v m) (Ω 1) (μ 1) μ₀ u ∧ exitTime q L m (v m)≤te) →
    te≤Cs*OriginalSectionSchedule.duration q L ((k:ℕ)+1) N →
    Cs*OriginalSectionSchedule.duration q L k N<1 →
    Entry q L δ rn ap C hStar te N k Ω μ μ₀ →
    w.rotation=Circle.exp θ → QuietLift q L k (μ 0) φ →
    (∃ x∈Icc psiMinus psiPlus,∃ m : ℤ,relative (μ 1) k te θ φ=x+(m:ℝ)*Real.pi) →
    Section q L δ rn c C Cfr sEnt Λ te (ent 1) V θ w.ζ tol Cz Mr A Cboot hStar bound rateBound N k Ω μ μ₀ u φ ∧
      Past q L δ rn ap C hStar te (ent 1) V Tplus Cs N k Ω μ μ₀ := by
  let Cs := coefficient lambda cw hStar Tplus ent
  filter_upwards [eventually_ge_atTop (Real.log 8),OriginalDonorHistoryWindow.eventually_window (B:=B) hq hδ hδ₁ hrn hr hap hap₁ u,
    OriginalDonorHistoryWindow.eventually_growth hq hCg,OriginalJointPositiveCrossing.eventually_entry_margin hq hh] with L hL hWindow hGrow hMargin
  intro hWidth C K Ccover c Cfr sEnt Λ bound rateBound Cz Mr A Cboot tol N hq₀ p eQ eT hQ hTag ψ k v θ φ hk
  dsimp only
  intro hCgEq hRp hRrn hRap hζ₀ hζ hPay hTol hFamily hRows hClock hUnit hEntry hRot hφ hPhase
  let w := v k
  let te := exitTime q L k w
  let τ := tau q L k
  let V := schedule lambda (ent 1) cw hStar*(1+ell q L k)
  let H := time te τ V
  let Ω := fun b : Fin 2=>if b=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let W := region q L δ rn C k (Ω 1) (μ 1) μ₀ Weak
  let D := physicalDifference q L k μ
  have hAdj := (hRows k le_rfl hk).1
  have hte : 0≤te := add_nonneg hAdj.1 (mul_nonneg (tau_pos q L ((k:ℕ)+1)).le hAdj.2.1)
  have hτ : 0<τ := tau_pos q L k
  obtain ⟨hWold,hIold,hUpOld,hHighEntry,hMold,hDold⟩ := hEntry
  obtain ⟨hH₁,hSchH,hSchE,hClockAdvance⟩ := from_previous_section (lam:=lambda) (c:=cw) (hStar:=hStar)
    1 hq hL hk he₀ hArc hClock hUnit
  obtain ⟨hε,hε₁,hEntryMargin⟩ := hMargin (k:ℕ)
  have hV : 0<V := he₁.trans_lt (schedule_exceeds lambda_pos he₁ (div_pos ReceiverShootingPhaseInterval.properties.1 (by norm_num)) hh hε hε₁).1
  have hte₁ : te≤1 := (le_add_of_nonneg_right (mul_nonneg hτ.le hV.le)).trans hH₁.le
  have hTest (t : ℝ) (ht:t∈Icc (0:ℝ) te) (j:ℕ) (hj:j≤N) :
      StageBounds q L rn ap j (μ 1 j) (SourceSupportRadiusContinuity.rawRadius (μ₀ j)
        (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))) (centers (μ 1 j)) t) t := by
    by_cases h : j≤(k:ℕ)
    · have r := hWold t ht ⟨j,Nat.lt_succ_of_le h⟩
      exact Or.inl ⟨r.2.2.2,r.1.trans (mul_le_mul_of_nonneg_left (half_le_self hrn.le) (d_pos q L j).le)⟩
    · have r := hUpOld t ht j hj (lt_of_not_ge h)
      exact Or.inr ⟨r.2,r.1⟩
  have hWin (T:ℝ) (hT:T∈Ioc te H) (hW:∀t∈Icc (0:ℝ) T,W t) :=
    hWindow hWidth p hTag ψ v θ T hk hRows hRot hT.1 (hT.2.trans hH₁.le) (by
      rw [hCgEq]
      exact hGrow ((k:ℕ)+1) te T _ hte hT.1.le (hT.2.trans hH₁.le) (le_min_iff.mp hPay).2)
      hUpOld hHighEntry hW
  have hSection := OriginalJointPositiveCrossing.on_original_tags p u eQ eT hQ hTag hFamily ψ k hk φ hφ hε hε₁ hEntryMargin hh he₁
    hAdj.1 hAdj.2.1 hζ₀ (le_min_iff.mp hPay).1 hRp hRrn hRap hζ hTol hH₁.le hSchH hSchE hPhase
    hAdj.2.2.2.2.2.1 (fun he m hkm hm=>((hRows m (Nat.le_of_succ_le hkm) hm).1.2.2.2.2.2.2
      te he hte₁ hMold (fun t ht j hj _=>hTest t ht j hj)).1)
    hWold hIold (fun T hT hW=>(hWin T hT hW).1)
  refine ⟨hSection,?_⟩
  obtain ⟨s,hs,hD,hW,hI,hPrev,_,_,_⟩ := hSection
  let ta := time te τ s
  have heta : te<ta := lt_add_of_pos_right _ (mul_pos hτ (he₁.trans_lt hs.1))
  have htaH : ta≤H := add_le_add_right (mul_le_mul_of_nonneg_left hs.2.le hτ.le) _
  have hta : ta∈Ioo (0:ℝ) 1 := ⟨hte.trans_lt heta,htaH.trans_lt hH₁⟩
  have hEarlier (t:ℝ) (ht:t∈Ico (0:ℝ) ta) : |D t|<hStar := by
    by_cases h : t≤te
    · exact (hDold t ⟨ht.1,h⟩).trans_lt (half_lt_self hh)
    · exact hPrev t ⟨(lt_of_not_ge h).le,ht.2⟩
  have hFirst := firstTime_eq (D:=D) (t:=ta) (Ioo_subset_Icc_self hta) hD (fun t ht=>(le_abs_self _).trans_lt (hEarlier t ht))
  change (∃ s∈_,firstTime D hStar=time te τ s) ∧ _
  rw [hFirst]
  have hGeometry := (hWin ta ⟨heta,htaH⟩ hW).1.2.2.2.2
  refine ⟨⟨s,hs,rfl⟩,heta,hta,hClockAdvance s hs.2.le Tplus le_rfl,hD,hEarlier,hW,hI ta ⟨heta.le,le_rfl⟩,?_,?_⟩
  · intro t ht j hj hkj
    have r := hGeometry t ht j hj hkj
    exact ⟨r.2.2,r.2.1⟩
  · intro t ht j hj
    by_cases h : j≤(k:ℕ)
    · exact (hW t ht ⟨j,Nat.lt_succ_of_le h⟩).2.1
    · exact (hGeometry t ht j hj (lt_of_not_ge h)).1

end EulerLean.Patch.OriginalDescendingPositiveSection

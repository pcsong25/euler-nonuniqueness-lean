import EulerLean.Patch.OriginalDescendingCompactArc

/-! The actual first and outgoing times vary continuously with the same
original parameter at each ordinary receiver. The outgoing radius
fixes the history passed to the next receiver for every parameter. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalDescendingArcFamily
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open OriginalDonorHistoryWindow OriginalFirstCompactArc OriginalActivatedGeometryContinuation
open OriginalMaterialDonorQuery MaterialGeometricFirstExit MaterialCombinedGeometricStop
open SourceNormalizationJetsC1 OriginalDescendingPositiveSection OriginalFixedOrdinaryArcFamily
open OriginalFirstReceiverCrossing OriginalSectionTimeContinuity OriginalMeasuredSectionContinuity
open OriginalDescendingReceiverEntry HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedTriggeredInitializationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

theorem eventually_continuous_positive {X : Type*} [TopologicalSpace X] {q B δ rn ap C hStar : ℝ}
    (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64) (hrn : 0<rn) (hr : rn≤ap/64)
    (hap : 0<ap) (hap₁ : ap≤1/2) (hC : 1≤C) (hh : 0<hStar) (u : ℝ→VortexState) :
    ∀ᶠ L : ℝ in atTop,∀ {ε η ent V Tplus Cs : ℝ} {N : ℕ} {hq₀ : 1<q},∀ degrees : Finset ℕ,
    QuietNumericalData q L B ε δ rn η (2*C) degrees → ∀ (p : Parameters q L B N)
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → ∀ (ψ te : X→ℝ),Continuous ψ → ∀ n : Fin (N+1),(n:ℕ)<N →
    let Ω := fun (x:X) (b:Fin 2)=>if b=0 then (eQ p).vorticity else (eT (ψ x)).vorticity
    let μ := fun (x:X) (b:Fin 2)=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT (ψ x)
    let μ₀ := fun x=>TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) (ψ x)
    let D := fun x=>physicalDifference q L n (μ x)
    (∀ x,Past q L δ rn ap C hStar (te x) ent V Tplus Cs N n (Ω x) (μ x) (μ₀ x)) →
    Continuous (fun x=>firstTime (D x) hStar) ∧ ∀ x,
      let T := firstTime (D x) hStar
      ∃ v : ℝ,HasDerivAt (D x) v T ∧ (lambda/4*hStar)/tau q L n≤v ∧ 0<v ∧ ∀ᶠ z in 𝓝[>] T,hStar<D x z := by
  filter_upwards [OriginalSectionTimeContinuity.eventually_continuous (X:=X) (B:=B) hq hδ hδ₁ hrn hr hap hap₁ hC hh u] with L hCont
  intro ε η ent V Tplus Cs N hq₀ degrees hNum p eQ eT hQ hTag hMatch ψ te hψ n hn
  dsimp only
  intro hPast
  have h := hCont degrees hNum p eQ eT hQ hTag hMatch ψ hψ n hn (by
    intro x
    obtain ⟨_,_,hT,_,hD,hBefore,hW,hI,hU,_⟩ := hPast x
    refine ⟨_,hT,hD,(fun t ht=>(le_abs_self _).trans_lt (hBefore t ht)),hW,hI,?_⟩
    intro t ht j hj hnj
    have r := hU t ht j hj hnj
    exact Or.inr ⟨r.2,r.1⟩)
  exact ⟨h.1,fun x=>(h.2 x).2.2.2⟩

/-- A single continuous outgoing section on the original parameter family
simultaneously gives the next receiver's entry and the old donor's history. -/
theorem measured_histories {X : Type*} [TopologicalSpace X] {q L B δ rn ap c C Cfr hStar sEnt K a ε η threshold target Cs : ℝ}
    {N k : ℕ} {hq₀ : 1<q} (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64) (hrn : 0<rn)
    (hr : rn≤ap/64) (hap : 0<ap) (hap₁ : ap≤1/2) (hC : 1≤C) (hK : 16≤K) (hk : k+1<N)
    (degrees : Finset ℕ) (hNum : QuietNumericalData q L B ε δ rn η (2*C) degrees)
    (u : ℝ→VortexState) (P : Arc) (hP : ReferenceData hStar K ap rn a u P)
    (p : Parameters q L B N)
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hQ : QuietData q L B δ rn C N eQ p) (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hMatch : LowerMatchingData q L B N p u eQ eT) (hReady : Ready q L B δ rn ap c C Cfr hStar sEnt K threshold target u P N eQ p eT)
    (hSmall : EntrySmall q L B C threshold) (ψ ta : X→ℝ) (hψ : Continuous ψ) (hta : Continuous ta) :
    let n := k+1
    let τ := tau q L n
    let Ω := fun (x:X) (b:Fin 2)=>if b=0 then (eQ p).vorticity else (eT (ψ x)).vorticity
    let μ := fun (x:X) (b:Fin 2)=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT (ψ x)
    let μ₀ := fun x=>TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) (ψ x)
    Cs*OriginalSectionSchedule.duration q L n N<1 →
    (∀ x,0<ta x ∧ time (ta x) τ P.Tplus≤Cs*OriginalSectionSchedule.duration q L n N ∧
      physicalDifference q L n (μ x) (ta x)=hStar ∧
      (∀ t∈Icc (0:ℝ) (ta x),region q L δ rn C n (Ω x 1) (μ x 1) (μ₀ x) Weak t) ∧
      ArcData q L δ rn ap c C Cfr hStar sEnt P.Tplus P.Ta P.b P.δarc P.cstar P.Cgeometry P.CArc P.Ctime P.Cstate K
        P.Rpair P.Cpair P.Cgrowth target (ta x) N k (Ω x) (μ x) (μ₀ x) P.reference u P.rotation) →
    ∃ sout : X→ℝ,Continuous sout ∧ Continuous (fun x=>time (ta x) τ (sout x)) ∧ ∀ x,
      let te := time (ta x) τ (sout x)
      sout x∈Ioo (P.Ta-P.b) (P.Ta+P.b) ∧ measuredRadius q L (ta x) n (μ x 1 n) (sout x)=8*K^2 ∧
      (∃ speed>0,HasDerivAt (measuredRadius q L (ta x) n (μ x 1 n)) speed (sout x)) ∧
      (∀ s∈Icc (0:ℝ) (P.Ta+P.b),measuredRadius q L (ta x) n (μ x 1 n) s=8*K^2 ↔ s=sout x) ∧
      0<te ∧ te≤Cs*OriginalSectionSchedule.duration q L n N ∧ Entry q L δ rn ap C hStar te N k (Ω x) (μ x) (μ₀ x) ∧
      ∃ Φ : ℝ→ℝ,(∀ t∈Icc (0:ℝ) (ta x),axes q L n (μ x 1) t=FullChartSmooth.inverseTuple
        ((action q L n (μ x 1) t,unstable q L n (μ x 1) t,stable q L n (μ x 1) t),(Φ t,offset q L n (μ x 1) t))) ∧
      ∃ ζ≥(0:ℝ),ζ+(eta q L n)^2≤target ∧
        History q L δ rn ap K P.Ccover N k ⟨ta x,sout x,P.Tplus,P.Cgeometry,P.Rpair,P.Cpair,P.Cgrowth,ζ,
          Circle.exp (Φ (ta x))*P.rotation⟩ (Ω x 1) (μ x 1) (μ₀ x) u := by
  dsimp only
  intro hUnit hData
  have hRef := hP
  obtain ⟨_,_,_,_,_,_,hbTa,hTaB,_⟩ := hRef
  let n := k+1
  let τ := tau q L n
  have hArc (x:X) := (hData x).2.2.2.2
  have hWitness (x:X) := (hArc x).2.2.2.2.2.2
  choose Φ _hΦ _hIn hFull using hWitness
  obtain ⟨sout,hCont,hClock,hRoot⟩ := from_full_arcs (K:=K) hq hk.le hbTa hTaB.le p u P.reference P.rotation hTag ψ ta
    (fun x=>Φ x (ta x)) (fun x=>time (ta x) τ P.Tplus) hψ hta (fun x=>(hData x).1.le)
    (fun x=>(hData x).2.1.trans hUnit.le) hFull
  refine ⟨sout,hCont,hClock,?_⟩
  intro x
  obtain ⟨hs,hradius,hspeed,hunique⟩ := hRoot x
  obtain ⟨htaPos,hSchedule,hD,hW,hA⟩ := hData x
  have hEntry := at_measured hδ.le htaPos (Nat.lt_trans (Nat.lt_succ_self k) hk)
    ((sub_pos.mpr hbTa).trans hs.1).le (hs.2.trans hTaB).le hSchedule hA
  have hHistory := OriginalDonorHistoryConstruction.of_arc hq hδ hδ₁ hrn hap hap₁ hr hC hK htaPos hk
    degrees hNum u P hP p eQ eT hQ hTag hMatch hReady hSmall (ψ x) (hSchedule.trans hUnit.le) hs hradius hD hW hA
  exact ⟨hs,hradius,hspeed,hunique,hEntry.1,hEntry.2.1,hEntry.2.2,hHistory⟩

end EulerLean.Patch.OriginalDescendingArcFamily

import EulerLean.Patch.OriginalFirstCompactArc
import EulerLean.Patch.OriginalFixedOrdinaryArcFamily
import EulerLean.Patch.OriginalMeasuredSectionContinuity

/-! For every original input angle the first ordinary donor reaches a
continuously varying measured outgoing section. Both positive and
outgoing times refer to the same original quiet/triggered material pair. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFirstArcAngles
open Set Filter Euler Vortex Scales SourceNormalizationJetsC1
open OriginalFixedOrdinaryArcFamily OriginalMeasuredSectionContinuity OriginalFirstCompactArc
open OriginalFirstReceiverCrossing OriginalSectionTimeContinuity MaterialReceiverSectionPhase
open MaterialCombinedGeometricStop ReceiverShootingPhaseInterval StoppedWeightedReceiverCrossing
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedCurrentConcentrationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

def Family (q L B δ rn ap c C Cfr hStar sEnt K target Cs : ℝ) (P : Arc)
    (N k : ℕ) {hq₀ : 1<q} (u : ℝ→VortexState)
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (p : Parameters q L B N)
    (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (φ : ℝ→ℝ) : Prop :=
  let X := Icc psiMinus psiPlus
  let n := k+1
  let τ := tau q L n
  let ψ := fun x:X=>(x:ℝ)-φ 0-Real.pi/4
  let Ω := fun (x:X) (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT (ψ x)).vorticity
  let μ := fun (x:X) (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT (ψ x)
  let μ₀ := fun x=>TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) (ψ x)
  let ta := fun x=>firstTime (physicalDifference q L n (μ x)) hStar
  (∀ x,0<ta x ∧ time (ta x) τ P.Tplus≤Cs*OriginalSectionSchedule.duration q L n N ∧
    time (ta x) τ P.Tplus<1/4 ∧ ArcData q L δ rn ap c C Cfr hStar sEnt P.Tplus P.Ta P.b P.δarc
      P.cstar P.Cgeometry P.CArc P.Ctime P.Cstate K P.Rpair P.Cpair P.Cgrowth target (ta x) N k (Ω x) (μ x) (μ₀ x)
      P.reference u P.rotation) ∧
  ∃ sout : X→ℝ,Continuous sout ∧ Continuous (fun x=>time (ta x) τ (sout x)) ∧ ∀ x,
    sout x∈Ioo (P.Ta-P.b) (P.Ta+P.b) ∧ measuredRadius q L (ta x) n (μ x 1 n) (sout x)=8*K^2 ∧
    (∃ speed>0,HasDerivAt (measuredRadius q L (ta x) n (μ x 1 n)) speed (sout x)) ∧
    (∀ s∈Icc (0:ℝ) (P.Ta+P.b),measuredRadius q L (ta x) n (μ x 1 n) s=8*K^2 ↔ s=sout x)

theorem eventually_on_angles {q B δ rn ap c C Cfr hStar sEnt K a : ℝ}
    (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64) (hrn : 0<rn) (hr : rn≤ap/64)
    (hap : 0<ap) (hap₁ : ap≤1/2) (hc : c≤ap/4) (hC : 1≤C)
    (hh : 0<hStar) (he : 0<sEnt) (entrance : Fin 2→ℝ) (he₀ : 0<entrance 0)
    (u : ℝ→VortexState) (P : Arc) (hP : ReferenceData hStar K ap rn a u P) :
    let Cs := OriginalReceiverSectionSchedule.coefficient lambda cw hStar P.Tplus entrance
    ∀ᶠ L : ℝ in atTop,∀ {ε η threshold target Rt Ct Gt : ℝ} {N : ℕ} {hq₀ : 1<q},
    ∀ degrees : Finset ℕ,QuietNumericalData q L B ε δ rn η (2*C) degrees →
    ∀ (p : Parameters q L B N)
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → SelectedCurrentConcentrationCapability q L B δ rn c C Cfr hStar sEnt N p u eQ eT →
    Ready q L B δ rn ap c C Cfr hStar sEnt K threshold target u P N eQ p eT → EntrySmall q L B C threshold →
    Rt≤ap/64 → OriginalMixedTopPastCoverage.OnFamily q L B δ rn ap Rt Ct Gt K N p u eT →
    ∀ (k:ℕ) (φ:ℝ→ℝ),N=(k+1)+1 → Cs*OriginalSectionSchedule.duration q L (k+1) N<1/4 →
    ∀ Λ tol Cz Mr A Cboot bound rateBound : ℝ,
    let n := k+1
    let V := schedule lambda (entrance 0) cw hStar*(1+ell q L n)
    let ψ := fun x:Icc psiMinus psiPlus=>(x:ℝ)-φ 0-Real.pi/4
    let Ω := fun x (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT (ψ x)).vorticity
    let μ := fun x (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT (ψ x)
    let μ₀ := fun x=>TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) (ψ x)
    (∀ x,Section q L δ rn c C Cfr sEnt Λ 0 (entrance 0) V (ψ x) 0 tol Cz Mr A Cboot hStar bound rateBound N n (Ω x) (μ x) (μ₀ x) u φ) →
    Continuous (fun x=>firstTime (physicalDifference q L n (μ x)) hStar) →
    Family q L B δ rn ap c C Cfr hStar sEnt K target Cs P N k u eQ p eT φ := by
  obtain ⟨_,_,hTa,_,hLong,_,hbTa,hTaB,_⟩ := hP
  have hPlus := (hTa.trans hLong).le
  filter_upwards [OriginalFirstCompactArc.eventually_from_section (B:=B) (Cfr:=Cfr)
    hq hδ hδ₁ hrn hr hap hap₁ hc hC hh he entrance he₀ hPlus u] with L hArc
  intro ε η threshold target Rt Ct Gt N hq₀ degrees hNum p eQ eT hQ hTag hMatch hConc hReady hSmall hRt hTop
    k φ hN hQuarter Λ tol Cz Mr A Cboot bound rateBound
  dsimp only
  intro hSection hCts
  let X := Icc psiMinus psiPlus
  let n := k+1
  let τ := tau q L n
  let ψ := fun x:X=>(x:ℝ)-φ 0-Real.pi/4
  let μ := fun (x:X) (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT (ψ x)
  let ta := fun x=>firstTime (physicalDifference q L n (μ x)) hStar
  have hAll (x:X) := hArc degrees hNum p eQ eT hQ hTag hMatch hConc P.reference P.rotation (ψ x) φ k hN
    hReady.2 (hReady.1 (ψ x)) hSmall Rt Ct Gt hRt hTop Λ tol Cz Mr A Cboot bound rateBound
    (hQuarter.trans (by norm_num)) (hSection x)
  refine ⟨fun x=>⟨(hAll x).2.1,(hAll x).2.2.1,(hAll x).2.2.1.trans_lt hQuarter,(hAll x).2.2.2.2⟩,?_⟩
  have hArcAt (x:X) := (hAll x).2.2.2.2.2.2.2.2.2.2
  choose Φ _hΦ _hInherited hFull using hArcAt
  have hψ : Continuous ψ := (continuous_subtype_val.sub continuous_const).sub continuous_const
  exact from_full_arcs (K:=K) hq (by omega) hbTa hTaB.le p u P.reference P.rotation hTag ψ ta
    (fun x=>Φ x (ta x)) (fun x=>time (ta x) τ P.Tplus) hψ hCts (fun x=>(hAll x).2.1.le)
    (fun x=>(hAll x).2.2.2.1.le) hFull

end EulerLean.Patch.OriginalFirstArcAngles

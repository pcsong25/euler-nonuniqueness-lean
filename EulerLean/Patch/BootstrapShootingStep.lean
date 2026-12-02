import EulerLean.Patch.BootstrapCommonSectionClock
import EulerLean.Patch.Lemma510AtPhase
import EulerLean.Patch.BootstrapStepDeadlines

/-! The two actual section events, their signed time and the real outgoing
direction in Proposition 5.1. Sufficient remaining time on the same
common interval selects both events from the donor's original hit. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapShootingStep
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial SourceSectionRadius
open SourceNormalizationJetsC1 BootstrapScatteringDirection BootstrapAdjacentLine BootstrapReceiverEquation
open BootstrapRegimeComparison BootstrapMeasuredSectionClock ReceiverShootingPhaseInterval
open BootstrapCoarserGraphHistory (Parameters)

theorem before_deadline {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∃Cz>0,∃ζ₀>0,∀(B:BootstrapRegimeComparison.Constants),B.admissible → C.cstar=1/8 → B.κ=κ → B.Λ=K.Λ →
      BootstrapPositiveDeadline.coefficient C.hStar B.cw B.sEnt≤B.Csched →
      ∀P:ℝ,∀tol>0,∀ᶠ L:ℝ in atTop,∀{H te:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq},
      Regime C B r h H → BootstrapOriginalLowerData.Data h P n → BootstrapDonorImpulse.InitiallyZero h →
      BootstrapOriginalAdjacentLine.InitialGap h n → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      let τ:=tau q L n
      let deadline:=te+τ*(B.Csched*(1+ell q L n))
      deadline+τ*C.Tplus≤H →
      ∃ts∈Ioo te deadline,∃tout∈Ioo ts (ts+τ*C.Tplus),
      positive q L N n H C.hStar C.Rout (tags h)=some ts ∧ outgoing q L N n H C.hStar C.Rout (tags h)=some tout ∧
      MaterialCombinedGeometricStop.physicalDifference q L n (tags h) ts=C.hStar ∧
      (∀t∈Ico te ts,MaterialCombinedGeometricStop.physicalDifference q L n (tags h) t≠C.hStar) ∧
      radius (centers h 1 n tout)=(d q L n)^2*C.Rout ∧
      (∃g≥((d q L n)^2/τ)*(r.gstar/4),HasDerivAt (fun t=>radius (centers h 1 n t)) g tout) ∧
      |(tout-ts)/τ-r.Ta|<tol ∧
      (∀u φ:ℝ, |u|≤P*ReferenceBox.width q L n →
        HierarchySourceCurrentWeightedDefectC1.axes q L n (tags h 1) 0=FullChartSmooth.inverseTuple ((1,u,0),(φ,0)) →
        ∃Θ:ℝ,Circle.exp Θ=turn h n tout ∧ |Θ-(φ-tout/τ+Lemma510.phaseShift C r)|<tol ∧
          ‖centered h 1 n tout-referenceState r (turn h n tout)‖<tol) ∧
      ∃(Φ:Phases n) (G:Graphs n),(∀v∈Icc (0:ℝ) ((ts-te)/τ),At C B h n Φ G te (time te τ v)) ∧
      ∀θ:ℝ,Circle.exp θ=turn h (n+1) te → let ψ:=BootstrapSignedSectionTime.phase h n te θ Φ
      ∀z∈Icc psiMinus psiPlus,∀k:ℤ,ψ=z+(k:ℝ)*Real.pi →
      ∀ζ∈Icc ‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖ ζ₀,
        |tout/τ-predicted q L C r n te (SignedCoefficient.H ψ)|<2*Cz/(lambda*mStar)*ζ+tol := by
  dsimp only
  intro q h3 C r hr hOut hu hδ ha hk
  obtain ⟨Cz,hCz,Z,hZ,run⟩:=BootstrapCommonSectionClock.eventually_on_paths hκ hκmax h3 C r hr hOut hu hδ ha hk
  refine ⟨Cz,hCz,Z,hZ,?_⟩
  intro B hB hcs hκeq hΛ hSched P tol htol
  obtain ⟨w,_,_,hend,both⟩:=BootstrapStepDeadlines.before_both h3 hr B hB hu hδ ha hk hSched
  filter_upwards [run B hB hcs hκeq hΛ P tol htol,both tol htol,
    lemma_5_10_at_phase h3 hr B hB P hOut hu hδ ha hk tol htol] with L hTime hBoth hTurn
  intro H te N n hq h hg hl hz gap hn hd hT
  obtain ⟨ts,hts,tout,hto,hit,hout,hs,hfirst,hR,hflight,hder,_,_⟩:=hBoth hg hn hd hT
  obtain ⟨te',_,hd',ts',_,hit',law⟩:=hTime hg hz hl hn gap hout
  have he:te'=te:=Option.some.inj (hd'.symm.trans hd)
  have hs':ts'=ts:=Option.some.inj (hit'.symm.trans hit)
  subst te'
  subst ts'
  obtain ⟨Φ,G,hpre⟩:=hg.2.2.choose_spec.2.2.2 n hn
  have hte:=(BootstrapOutgoingPairGeometry.entry_mem hg hn hd).1
  have hsH:=((BootstrapFiniteSections.positive_iff h h3 hg.2.2.choose_spec.2.1.1 hn hd).mp hit).1.2
  let τ:=tau q L n
  have hτ:0<τ:=tau_pos q L n
  have hAt (v:ℝ) (hv:v∈Icc (0:ℝ) ((ts-te)/τ)):At C B h n Φ G te (time te τ v):=by
    have hti:te≤time te τ v:=le_add_of_nonneg_right (mul_nonneg hτ.le hv.1)
    have hupper:= (le_div_iff₀ hτ).mp hv.2
    have ht:time te τ v≤ts:=by change te+τ*v≤ts;linarith only [hupper,show τ*v=v*τ from mul_comm ..]
    exact hpre te _ ⟨hte.trans hti,ht.trans hsH⟩ ⟨hn,hd,hti,BootstrapPositiveSection.chart_before hn hit ht⟩
  refine ⟨ts,hts,tout,⟨hto.1,hto.2.trans (add_lt_add_right (mul_lt_mul_of_pos_left hend (tau_pos q L n)) _)⟩,
    hit,hout,hs,hfirst,hR,hder,hflight,?_,Φ,G,hAt,?_⟩
  · intro u φ hu₀ haxes
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,Θ,hΘ,hangle,hpoint,_⟩:=hTurn hg hu₀ haxes hn hout
    exact ⟨Θ,hΘ,hangle,hpoint⟩
  · intro θ hθ z hI k hk' ζ hζ
    exact (law Φ G hAt θ hθ).2 z hI k hk' ζ hζ

end EulerLean.Patch.BootstrapShootingStep

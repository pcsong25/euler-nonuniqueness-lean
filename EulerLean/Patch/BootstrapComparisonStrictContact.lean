import EulerLean.Patch.BootstrapComparisonEarlyAmplitude
import EulerLean.Patch.BootstrapStrictComparisonSchedule

/-! All strict numerical margins at an existing chart contact, derived from the
actual estimates on the stopped pair. Only the measured signed shooting condition
enters the lower bound at and past its initialization time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapComparisonStrictContact
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open BootstrapComparisonRunningErrors SourceNormalizationJetsC1 BootstrapSectionTimes Definition41
open BootstrapReceiverEquation CurrentWeightedDifferenceIntegral ReceiverShootingPhaseInterval
open scoped Topology

variable {q L H te S θ A M Cevt tol:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
variable {C:BootstrapRegimeGeometry.Constants} {B:Constants} {r:Reference} {Φ:Phases n} {G:Graphs n}

theorem physical_ne_of_no_event (hg:Regime C B r h H) (hn:n<N)
    (hit:outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te)
    (hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H)
    (noneAt:positive q L N n H C.hStar C.Rout (tags h)≠some H):
    MaterialCombinedGeometricStop.physicalDifference q L n (tags h) H≠C.hStar:=by
  have hH:=hg.2.2.choose_spec.2.1.1
  have absent:positive q L N n H C.hStar C.Rout (tags h)=none:=by
    cases he:positive q L N n H C.hStar C.Rout (tags h) with
    | none=>rfl
    | some v=>
      have le:=((BootstrapFiniteSections.positive_iff h hg.1 hH hn hit).mp he).1.2
      have eq:=le_antisymm le ((hc.resolve_left (by decide)).2 v he)
      exact False.elim (noneAt (he.trans (congrArg some eq)))
  rw [(ordinary_sections hn (tags h)).1,hit,Option.bind_some] at absent
  exact first_eq_none.mp absent H ⟨(BootstrapOutgoingPairGeometry.entry_mem hg hn hit).2,le_rfl⟩

theorem strict (hg:Regime C B r h H) (hL:0<L) (hte:0≤te) (chart:Proposition51.Chart C h n H te S)
    (hat:At C B h n Φ G te (time te (tau q L n) S)) (hAE:A≤B.CE) (hAθ:A≤B.Cθ) (htol:tol<1)
    (aux:BootstrapStrictAuxiliaryGuards.Bounds C B h A M Cevt tol n Φ G te S)
    (row:BootstrapOriginalStepComparison.Prefix h r B B.cw B.Cw B.sEnt te S θ Φ G)
    (initial:S≤B.sEnt → |(diff h te Φ S).1.2.1|<C.hStar)
    (signed:B.sEnt≤S → ∃z∈Icc psiMinus psiPlus,∃k:ℤ,BootstrapSignedSectionTime.phase h n te θ Φ=z+(k:ℝ)*Real.pi)
    (nonEvent:physical h n te S≠C.hStar) (clock:S<B.Csched*(1+ell q L n)):
    Strict C B h te S Φ G:=by
  let e:=err B h te Φ G S
  let ε:=epsilon q L n
  let cost:=(ε+(eta q L n)^2)*(1+e.1)
  let x:=(diff h te Φ S).1.2.1
  let w:=weight (rate h te n Φ) S
  have hB:=hg.2.2.choose_spec.2.2.1
  have hs:S∈Icc (0:ℝ) S:=⟨chart.1,le_rfl⟩
  have hε:0<ε:=epsilon_pos hL q n
  obtain ⟨_,hW,hx⟩:=BootstrapStoredGrowth.identify hg hte chart.2.1 chart.2.2 Φ S hs
  obtain ⟨_,_,_,_,_,eu,_,lower⟩:=row
  have late (he:B.sEnt≤S):B.cw*ε<w*x:=by
    obtain ⟨z,hz,k,phase⟩:=signed he
    exact (lower z hz k phase S ⟨he,le_rfl⟩).trans_eq (congrArg₂ (·*·) hW.symm hx.symm)
  have eqS:(time te (tau q L n) S-te)/tau q L n=S:=by unfold time;rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos ..).ne']
  have abs_le:|x|≤C.hStar:=by
    have cap:=hat.2.2.2.2.2.1
    simpa only [eqS] using cap
  have abs_lt:|x|<C.hStar:=by
    by_cases he:S≤B.sEnt
    · exact initial he
    · have wpos:0<w:=Real.exp_pos _
      have xpos:0<x:=pos_of_mul_pos_right ((mul_pos hB.1 hε).trans (late (le_of_not_ge he))) wpos.le
      apply lt_of_le_of_ne abs_le
      rw [abs_of_pos xpos]
      exact fun eq=>nonEvent (hx.symm.trans eq)
  obtain ⟨_,_,_,_,hPrice,unit,hAux,hPhase⟩:=aux
  have iu:=unit S hs
  have eu0:0≤e.1:=mul_nonneg (inv_nonneg.mpr hε.le) (NNReal.coe_nonneg _)
  have cp:0<cost:=mul_pos (add_pos_of_pos_of_nonneg hε (sq_nonneg _)) (by linarith only [eu0])
  have twice (k:ℝ) (hp:0<k):k*cost<2*k*(ε+(eta q L n)^2)*(1+e.1):=by
    rw [mul_assoc (2*k)]; change k*cost<2*k*cost;linarith only [mul_pos hp cp]
  exact ⟨abs_lt,eu.trans_lt (by linarith only [hB.1.trans hB.2.1]),iu.trans_lt (hPrice.trans_lt htol),
    (hAux hAE).trans (twice _ hB.2.2.1), (hPhase hAθ).trans (twice _ hB.2.2.2.1),
    fun he=>(mul_lt_mul_of_pos_right (half_lt_self hB.1) hε).trans (late he), clock⟩

end EulerLean.Patch.BootstrapComparisonStrictContact

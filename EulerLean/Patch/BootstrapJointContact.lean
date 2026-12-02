import EulerLean.Patch.BootstrapClosedStopAlternatives
import EulerLean.Patch.BootstrapComparisonRightNeighborhood

/-! Closing the original comparison together with the physical geometry.
The old prefixes supply the material traces through the contact. The
future interval is intersected with the comparison interval on those
same physical paths, keeping equality on the quiet shooting box. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapJointContact
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry Definition41
open BootstrapClosedStopAlternatives BootstrapOriginalRegimeAtContact BootstrapSectionTimes
open BootstrapScatteringDirection

variable {q L:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq} {C:Constants} {r:Reference}

def Physical (C:Constants) (r:Reference) (h:Pair q L N hq) (H:ℝ):Prop:=
  ∃Q:ℕ→Circle,Matched C r h H Q ∧ Geometry C h H r.orbit (fun n=>Q n*r.baseDirection)

theorem eventually_join {cw Cw ent κ q:ℝ} (hcw:0<cw) (supply:BootstrapScalarLeadingSupply.Holds cw Cw ent)
    (hκ:0<κ) (hκmax:κ≤1/4) (h3:3≤q) (C:Constants) (B:BootstrapRegimeComparison.Constants) (r:Reference)
    (hr:r.valid C) (hB:B.admissible) (hc:B.cw=cw) (he:B.sEnt=ent)
    (hOut:1024≤C.Kout) (hcs:C.cstar=1/8) (hu:2*C.hStar≤1/16) (hd:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hw:B.κ=κ)
    (hl:B.Λ=(BootstrapCommonGraphs.selected hκ hκmax).Λ) (hgraph:(BootstrapCommonGraphs.selected hκ hκmax).Cg≤B.Cg)
    (hclock:BootstrapStrictEventClock.coefficient B.Csched C.Tplus≤B.Cclock):
    ∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {ψ A M Z J Cevt tol g:ℝ},
      Prepared h C.BRef (r.orbit r.Ta) ψ → A≤B.CE → A≤B.Cθ → Regime C B r h 0 → Reopens C B r h 0 →
      (∀H,Regime C B r h H → Proposition45Parameters.conclusion (H:=H) C h ∧
        BootstrapStrictComparisonSchedule.Bounds C B h H g ∧
        ∀n<N,∀te:ℝ,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
          ‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖≤Z ∧
          Proposition51.Step C B h r n H te C.BRef A M Z J Cevt tol) →
      (∀H∈Ioc (0:ℝ) 1,(∀t∈Ico (0:ℝ) H,Regime C B r h t) → Physical C r h H) →
      (∀H∈Ioo (0:ℝ) 1,(∀t∈Ico (0:ℝ) H,Regime C B r h t) → Regime C B r h H →
        ∀U∈Ioc H (1:ℝ),(∀t∈Icc H U,QuietAt C h t) → ∃V∈Ioc H U,Physical C r h V) →
      Continuation C B r h:=by
  filter_upwards [BootstrapOriginalRegimeAtContact.eventually_close hcw supply hκ hκmax h3 C B r hr hB hc he hOut hcs hu hd ha hk hw hl hgraph hclock,
    BootstrapComparisonRightNeighborhood.eventually_on_regime hκ hκmax h3 C B r hr hB hcs hu hd ha hk hw hl hgraph] with L closed right
  intro N hq h ψ A M Z J Cevt tol g prep hE hθ reg0 seed estimates atH toRight H hH earlier sign
  rcases hH.1.lt_or_eq with pos|eq
  · have unit:H∈Ioc (0:ℝ) 1:=⟨pos,hH.2⟩
    obtain ⟨Q,m,geom⟩:=atH H unit earlier
    have reg:=closed unit (fun t ht=>⟨earlier t ht,(estimates t (earlier t ht)).1⟩) m geom
      (BootstrapDonorImpulse.initiallyZero_of_prepared reg0 prep)
      (fun n hn=>⟨(BootstrapOriginalLowerData.of_prepared h3 prep hn).1,BootstrapOriginalAdjacentLine.of_prepared prep hn⟩) sign
    refine ⟨reg,?_⟩
    intro U hU quiet
    have lt:=hU.1.trans_le hU.2
    obtain ⟨W,hW,compare⟩:=right reg lt hE hθ (estimates H reg).2.1 sign (estimates H reg).2.2
    have mid:min U W∈Ioc H (1:ℝ):=⟨lt_min hU.1 hW.1,(min_le_left ..).trans hU.2⟩
    obtain ⟨V,hV,Q',matched,geometry⟩:=toRight H ⟨pos,lt⟩ earlier reg (min U W) mid
      (fun t ht=>quiet t ⟨ht.1,ht.2.trans (min_le_left ..)⟩)
    exact ⟨V,⟨hV.1,hV.2.trans (min_le_left ..)⟩,h3,hr,Q',matched,geometry,
      compare V ⟨hV.1.le,hV.2.trans (min_le_right ..)⟩⟩
  · subst H
    exact ⟨reg0,seed⟩

end EulerLean.Patch.BootstrapJointContact

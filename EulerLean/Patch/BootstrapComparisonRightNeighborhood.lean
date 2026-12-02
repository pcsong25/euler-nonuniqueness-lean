import EulerLean.Patch.BootstrapComparisonContactContinuation
import EulerLean.Patch.BootstrapOriginalRegimeAtContact
import EulerLean.Patch.BootstrapRetainedGraphExtension
import EulerLean.Patch.BootstrapSectionRightPersistence

/-! One common right neighborhood of the comparison for a finite physical
pair. Completed charts use the earlier witnesses, inactive receivers impose no
condition, and active charts continue with the same genuine measured histories. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapComparisonRightNeighborhood
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open BootstrapSectionTimes Definition41 BootstrapScatteringDirection BootstrapComparisonRunningErrors
open SourceNormalizationJetsC1 BootstrapOriginalRegimeAtContact
open scoped Topology

def Queries {q L:ℝ} {N:ℕ} {hq:1<q} (C:BootstrapRegimeGeometry.Constants) (B:Constants) (h:Pair q L N hq) (U:ℝ) (n:ℕ):Prop:=
  ∃(Φ:Phases n)(G:Graphs n),∀te t,t∈Icc (0:ℝ) U → Active C h U n te t → At C B h n Φ G te t

theorem eventually_on_regime {κ q:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) (h3:3≤q)
    (C:BootstrapRegimeGeometry.Constants) (B:Constants) (r:Reference) (hr:r.valid C) (hB:B.admissible)
    (hcs:C.cstar=1/8) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    (hw:B.κ=κ) (hΛ:B.Λ=(BootstrapCommonGraphs.selected hκ hκmax).Λ) (hgCap:(BootstrapCommonGraphs.selected hκ hκmax).Cg≤B.Cg):
    ∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H P A M Z J Cevt tol τmax:ℝ},Regime C B r h H → H<1 →
    A≤B.CE → A≤B.Cθ → BootstrapStrictComparisonSchedule.Bounds C B h H τmax → SignedContacts C B h H →
    (∀n<N,∀te:ℝ,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      ‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖≤Z ∧ Proposition51.Step C B h r n H te P A M Z J Cevt tol) →
    ∃V∈Ioc H (1:ℝ),∀U∈Icc H V,Comparison C B h U:=by
  filter_upwards [BootstrapComparisonContactContinuation.eventually_retained h3 C B hB hr.1.2.2.1 hu hδ,
    BootstrapRetainedGraphExtension.eventually_right hκ hκmax h3 C B hr.1 hB hcs hu hδ ha hk hw hΛ hgCap]
    with L contact extend
  intro N hq h H P A M Z J Cevt tol τmax hg hEnd hE hθ clock signed outputs
  have hH:=hg.2.2.choose_spec.2.1.1
  have sections:=BootstrapSectionRightPersistence.all_sections_right (hStar:=C.hStar) (Rout:=C.Rout) h h3 hH
  have stages:=BootstrapSectionRightPersistence.stages_right (hStar:=C.hStar) (Rout:=C.Rout) h h3 hH
  have each (j:Fin N):∀ᶠU in 𝓝[Icc H (1:ℝ)] H,Queries C B h U j:=by
    let n:ℕ:=j
    have hn:n<N:=j.isLt
    obtain ⟨Φ₀,G₀,old⟩:=hg.2.2.choose_spec.2.2.2 n hn
    cases hpos:positive q L N n H C.hStar C.Rout (tags h) with
    | some ts=>
      have htS:ts≤H:=((section_mem (q:=q) (L:=L) (N:=N) (hStar:=C.hStar) (Rout:=C.Rout) hH.1 (tags h) (N-n)).1 ts
        (by simpa [positive,hn.le] using hpos)).2
      filter_upwards [sections,stages] with U sec st
      refine ⟨Φ₀,G₀,?_⟩
      intro te t ht active
      have priorStage:=(st n hn.le 1 .chart t).mp active.2.2.2
      have htime:=((priorStage.resolve_left (by decide)).2 ts hpos).trans htS
      exact old te t ⟨ht.1,htime⟩ ⟨hn,((sec (n+1) hn).2).symm.trans active.2.1,active.2.2.1,priorStage⟩
    | none=>
      have hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H:=Or.inr ⟨hn,fun ts hf=>by simp [hpos] at hf⟩
      cases hd:outgoing q L N (n+1) H C.hStar C.Rout (tags h) with
      | none=>
        filter_upwards [sections] with U sec
        refine ⟨Φ₀,G₀,?_⟩
        intro te t ht act
        have impossible := hd.symm.trans (((sec (n+1) hn).2).symm.trans act.2.1)
        cases impossible
      | some te=>
        have hte:=BootstrapOutgoingPairGeometry.entry_mem hg hn hd
        obtain ⟨near,step⟩:=outputs n hn te hd
        obtain ⟨Φ,G,history,strict⟩:=contact hg hn hd hc (by simp [hpos]) hE hθ clock near step
        have atH:=history H ⟨hte.2,le_rfl⟩
        have aH:Active C h H n te H:=⟨hn,hd,hte.2,hc⟩
        have select:∃θ:ℝ,Circle.exp θ=turn h (n+1) te ∧ BootstrapDelayedSignedRecovery.Signed B h te ((H-te)/tau q L n) θ Φ:=by
          by_cases hh:B.sEnt≤(H-te)/tau q L n
          · obtain ⟨θ,hθ,hs⟩:=signed n hn te aH hh Φ (BootstrapComparisonOpenness.phase_mono atH.1 hte.2)
            exact ⟨θ,hθ,fun _=>hs⟩
          · obtain ⟨θ,_,hθ⟩:=BootstrapArcCoordinates.bounded_angle (turn h (n+1) te)
            exact ⟨θ,hθ,fun hs=>False.elim (hh hs)⟩
        obtain ⟨θ,hθ,phase⟩:=select
        obtain ⟨U,hU,Ψ,F,p⟩:=extend hg hc hEnd hte.1 Φ G atH.1 atH.2.1
        obtain ⟨V,hV,track⟩:=BootstrapComparisonContactContinuation.on_retained hg hu hδ hte hU.1 hc history
          (strict θ hθ phase) p.phase (fun t ht=>p.material t ⟨hte.1.trans ht.1,ht.2⟩) ⟨p.keepPhase,p.keepGraph⟩
          (p.parameters (Fin.last n)) p.maximum_continuous
        filter_upwards [sections,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hV.1)] with W sec hW
        refine ⟨Ψ,F,?_⟩
        intro te' t ht act
        have et:te=te':=Option.some.inj (hd.symm.trans (((sec (n+1) hn).2).symm.trans act.2.1))
        subst te'
        exact track t ⟨act.2.2.1,ht.2.trans hW.le⟩
  apply BootstrapComparisonOpenness.right_interval le_rfl hEnd
  filter_upwards [eventually_all.mpr each] with U cur
  exact ⟨hB,fun n hn=>cur ⟨n,hn⟩⟩

end EulerLean.Patch.BootstrapComparisonRightNeighborhood

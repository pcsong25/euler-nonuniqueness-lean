import EulerLean.Patch.BootstrapComparisonAnalyticExtension
import EulerLean.Patch.BootstrapRetainedComparisonTrace
import EulerLean.Patch.BootstrapComparisonStrictContact
import EulerLean.Patch.BootstrapComparisonDonorEntrance

/-! Actual comparison continuation past an ordinary chart contact. The second
theorem selects the very histories of the physical step. Their extensions agree
both as real phases and in every original fast-time boundary profile. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapComparisonContactContinuation
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open BootstrapComparisonRunningErrors SourceNormalizationJetsC1 BootstrapSectionTimes Definition41
open HierarchyQuietSelectedLowerCoordinateC1 BootstrapRetainedComparisonTrace ReceiverShootingPhaseInterval
open BootstrapScatteringDirection
open scoped Topology

variable {q L H U te:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
variable {C:BootstrapRegimeGeometry.Constants} {B:Constants} {r:Reference} {Φ Ψ:Phases n} {G F:Graphs n}

theorem on_retained (hg:Regime C B r h H) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (hte:te∈Icc (0:ℝ) H) (hU:H<U) (hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H)
    (old:∀t∈Icc te H,At C B h n Φ G te t) (numbers:Strict C B h te ((H-te)/tau q L n) Φ G)
    (hΨ:PhaseData h n Ψ U) (hF:∀t∈Icc te U,GraphData B h n F t) (same:Agrees q L te H Φ Ψ G F)
    (params:∀m:Fin 2,ContinuousOn (actualParameters q L (tags h m) n (Ψ (Fin.last n) m)) (Icc 0 U))
    (coarse:ContinuousOn (coordinateMaximum q L B.κ B.Λ (tags h) n Ψ F) (Icc 0 U)):
    ∃V∈Ioc H U,∀t∈Icc te V,At C B h n Ψ F te t:=by
  obtain ⟨V,hV,raw⟩:=BootstrapComparisonAnalyticExtension.analytic_on_right hg hu hδ hte hU hc hΨ params coarse
  have hist:=old H ⟨hte.2,le_rfl⟩
  have age:=hist.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨W,hW,more⟩:=BootstrapComparisonOpenness.on_right hte.2 hV.1
    (BootstrapComparisonOpenness.phase_mono hΨ hV.2) (fun t ht=>hF t ⟨ht.1,ht.2.trans hV.2⟩) raw
    (BootstrapRetainedComparisonTrace.strict same ⟨hte.2,le_rfl⟩ numbers) age
  refine ⟨W,⟨hW.1,hW.2.trans hV.2⟩,?_⟩
  intro t ht
  by_cases before:t≤H
  · have htU:=before.trans hU.le
    exact old_at same ⟨ht.1,before⟩ (old t ⟨ht.1,before⟩) (BootstrapComparisonOpenness.phase_mono hΨ htU)
      (fun v hv=>hF v ⟨hv.1,hv.2.trans htU⟩)
  · exact more t ⟨(lt_of_not_ge before).le,ht.2⟩

theorem eventually_retained {q:ℝ} (h3:3≤q) (C:BootstrapRegimeGeometry.Constants) (B:Constants) (hB:B.admissible)
    (hh:0<C.hStar) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16):
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {r:Reference} {H te P A M Z J Cevt tol τmax:ℝ},
    Regime C B r h H → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
    inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H → positive q L N n H C.hStar C.Rout (tags h)≠some H →
    A≤B.CE → A≤B.Cθ → BootstrapStrictComparisonSchedule.Bounds C B h H τmax →
    ‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖≤Z → Proposition51.Step C B h r n H te P A M Z J Cevt tol →
    ∃(Φ:Phases n) (G:Graphs n),(∀t∈Icc te H,At C B h n Φ G te t) ∧
      ∀θ:ℝ,Circle.exp θ=turn h (n+1) te → let S:=(H-te)/tau q L n
      (B.sEnt≤S → ∃z∈Icc psiMinus psiPlus,∃k:ℤ,BootstrapSignedSectionTime.phase h n te θ Φ=z+(k:ℝ)*Real.pi) →
      Strict C B h te S Φ G:=by
  filter_upwards [BootstrapComparisonEarlyAmplitude.eventually_early h3 C B hh hB hu hδ,eventually_gt_atTop (0:ℝ)] with L early hL
  intro N n hq h r H te P A M Z J Cevt tol τmax hg hn hd hc noEvent hE hθ clock near step
  let τ:=tau q L n
  let S:=(H-te)/τ
  have hτ:0<τ:=tau_pos ..
  have hte:=BootstrapOutgoingPairGeometry.entry_mem hg hn hd
  have inv (t:ℝ):time te τ ((t-te)/τ)=t:=by unfold time;rw [mul_div_cancel₀ _ hτ.ne'];ring
  have hS:0≤S:=div_nonneg (sub_nonneg.mpr hte.2) hτ.le
  have hchart:Proposition51.Chart C h n H te S:=⟨hS,(inv H).le,(inv H) ▸ hc⟩
  obtain ⟨Φ,G,rows⟩:=step.1
  obtain ⟨tracks,aux,grow⟩:=rows S hchart
  have hat:=tracks S ⟨hS,le_rfl⟩
  refine ⟨Φ,G,?_,?_⟩
  · intro t ht
    rw [←inv t]
    exact tracks _ ⟨div_nonneg (sub_nonneg.mpr ht.1) hτ.le,(div_le_div_iff_of_pos_right hτ).mpr (sub_le_sub_right ht.2 te)⟩
  · intro θ hturn
    dsimp only
    intro signed
    have phys:BootstrapReceiverEquation.physical h n te S≠C.hStar:=by
      change MaterialCombinedGeometricStop.physicalDifference q L n (tags h) (time te τ ((H-te)/τ))≠C.hStar
      rw [inv H]
      exact BootstrapComparisonStrictContact.physical_ne_of_no_event hg hn hd hc noEvent
    exact BootstrapComparisonStrictContact.strict hg hL hte.1 hchart hat hE hθ (lt_of_le_of_lt (min_le_right ..) (by norm_num : (1/2:ℝ)<1)) aux
      (grow near θ hturn) (fun hs=>early hg hte.1 ⟨hS,hs⟩ hchart.2.1 hchart.2.2 hat) signed phys ((clock.1 n hn te hd).2 S hchart)

end EulerLean.Patch.BootstrapComparisonContactContinuation

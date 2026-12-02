import EulerLean.Patch.Proposition51
import EulerLean.Patch.BootstrapChartClock

/-! At the completed physical endpoint every ordinary receiver has
both prescribed first crossings strictly before its deadlines. The
clock fits inside the unit slab at one scale before all finite cutoffs. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapAllFiniteStepEvents
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry Definition41 BootstrapSectionTimes
open BootstrapChartClock SourceSectionRadius
open private duration_step from EulerLean.Patch.BootstrapChartClock
open scoped Topology

def Events {q L:ℝ} {N:ℕ} {hq:1<q} (C:Constants) (B:BootstrapRegimeComparison.Constants)
    (r:Reference) (h:Pair q L N hq):Prop:=
  ∀n<N,∃te∈Icc (0:ℝ) 1,∃ts∈Ioo te (te+tau q L n*(B.Csched*(1+ell q L n))),
    ∃tout∈Ioo ts (ts+tau q L n*C.Tplus),
    outgoing q L N (n+1) 1 C.hStar C.Rout (tags h)=some te ∧
    positive q L N n 1 C.hStar C.Rout (tags h)=some ts ∧ outgoing q L N n 1 C.hStar C.Rout (tags h)=some tout ∧
    MaterialCombinedGeometricStop.physicalDifference q L n (tags h) ts=C.hStar ∧
    radius (centers h 1 n tout)=(d q L n)^2*C.Rout ∧
    ∃g≥(d q L n)^2/tau q L n*(r.gstar/4),HasDerivAt (fun t=>radius (centers h 1 n t)) g tout

theorem eventually_at_one {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible):
    ∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {P A M Z J Cevt tol:ℝ},Regime C B r h 1 →
      (∀n<N,∀te:ℝ,outgoing q L N (n+1) 1 C.hStar C.Rout (tags h)=some te →
        Proposition51.Step C B h r n 1 te P A M Z J Cevt tol) → Events C B r h:=by
  have hT:=hr.1.2.2.2.2.2.2.2.1
  have hK:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hT.le
  filter_upwards [OriginalSectionSchedule.eventually_inside_unit h3 hK,eventually_ge_atTop (Real.log 8)] with L inside hL
  intro N hq h P A M Z J Cevt tol reg steps n hn
  let K:=B.Csched+C.Tplus
  have cap:=capped_outgoing_le reg hL (show n+1≤N from hn)
  cases ho:outgoing q L N (n+1) 1 C.hStar C.Rout (tags h) with
  | none =>
    simp only [cappedOutgoing,ho,Option.getD_none] at cap
    exact False.elim ((inside (n+1) N).not_ge cap)
  | some te =>
    simp only [cappedOutgoing,ho,Option.getD_some] at cap
    have hte:=BootstrapOutgoingPairGeometry.entry_mem reg (show n+1≤N from hn) ho
    have step:=steps n hn te ho
    have hclock:te+tau q L n*(B.Csched*(1+ell q L n))+tau q L n*C.Tplus≤K*OriginalSectionSchedule.duration q L n N:=by
      rw [duration_step hn]
      dsimp only [K]
      nlinarith only [cap,mul_nonneg (mul_nonneg (tau_pos q L n).le hT.le) (ell_nonneg h3 hL n)]
    obtain ⟨ts,hts,tout,hout,hp,he,rate⟩:=step.2.2.1 (hclock.trans (inside n N).le)
    have pos:=((BootstrapFiniteSections.positive_iff h h3 ⟨zero_le_one,le_rfl⟩ hn ho).mp hp).2.1
    have rad:=(BootstrapArcCoordinates.radius h h3 n (BootstrapOutgoingPairGeometry.entry_mem reg hn.le he)).trans
      (congrArg (fun z=>(d q L n)^2*z) (((BootstrapFiniteSections.outgoing_iff h h3 ⟨zero_le_one,le_rfl⟩ hn hp).mp he).2.1))
    rw [BootstrapArcCoordinates.physical_centers h h3 n (BootstrapOutgoingPairGeometry.entry_mem reg hn.le he)] at rad
    exact ⟨te,hte,ts,hts,tout,hout,rfl,hp,he,pos,rad,rate⟩

end EulerLean.Patch.BootstrapAllFiniteStepEvents

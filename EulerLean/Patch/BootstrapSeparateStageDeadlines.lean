import EulerLean.Patch.BootstrapContinuationOnScale

/-! Each stage needs a quiet history only through its own deadline.
The arc starts at the first measured positive section and inherits the
original shooting direction without any choice at the transition. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSeparateStageDeadlines
open Set Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry Definition41 BootstrapSectionTimes
open BootstrapClosedStopAlternatives BootstrapMeasuredPhysicalDeadline BootstrapMeasuredStepDeadlines
open BootstrapContinuationEstimates BootstrapContinuationOnScale BootstrapSectionRestriction BootstrapSingleStepAdmission
open HierarchySourceCurrentWeightedDefectC1
variable {q L Cfr Cevt tol te:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference} {d:Costs}

def Positive {q L:ℝ} {N:ℕ} {hq:1<q} (C:Constants) (B:BootstrapRegimeComparison.Constants)
    (r:Reference) (h:Pair q L N hq) (n:ℕ) (te ts:ℝ):Prop:=
  ts∈Ioo te (te+tau q L n*(B.Csched*(1+ell q L n))) ∧ Regime C B r h ts ∧
    positive q L N n ts C.hStar C.Rout (tags h)=some ts ∧
    MaterialCombinedGeometricStop.physicalDifference q L n (tags h) ts=C.hStar ∧
    (∀u∈Ico te ts,MaterialCombinedGeometricStop.physicalDifference q L n (tags h) u≠C.hStar) ∧ Reopens C B r h ts

theorem positive_of_quiet (result:Result C B r d h Cfr Cevt tol) (hn:n<N) (old:Regime C B r h te)
    (donor:outgoing q L N (n+1) te C.hStar C.Rout (tags h)=some te) (adm:Admitted h n te)
    (quiet:∀t∈Icc te (te+tau q L n*(B.Csched*(1+ell q L n))),QuietAt C h t):
    ∃ts,Positive C B r h n te ts:=by
  let A:=te+tau q L n*(B.Csched*(1+ell q L n))
  let D:=deadline q L C B n te
  have hAD:A≤D:=le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le old.2.1.1.2.2.2.2.2.2.2.1.le)
  have step:=(result.2.2.2.2.1 n hn te old donor).2 adm
  have source {H:ℝ} (reg:Regime C B r h H) (hle:te≤H):outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te:=
    (clip_some.mp ((outgoing_prefix h old.1 old.2.2.choose_spec.2.1.1.1 reg.2.2.choose_spec.2.1.1 hle).symm.trans donor)).1
  have finish {ts H:ℝ} (times:ts∈Ioo te A) (reg:Regime C B r h H) (hle:ts≤H)
      (hit:positive q L N n H C.hStar C.Rout (tags h)=some ts):Positive C B r h n te ts:=by
    have nonneg:=old.2.2.choose_spec.2.1.1.1.trans times.1.le
    have regStart:=regime_prefix nonneg hle reg
    have pos:positive q L N n ts C.hStar C.Rout (tags h)=some ts:=
      (positive_prefix h old.1 nonneg reg.2.2.choose_spec.2.1.1 hle).trans (clip_some.mpr ⟨hit,le_rfl⟩)
    have state:=(BootstrapFiniteSections.positive_iff h old.1 regStart.2.2.choose_spec.2.1.1 hn (source regStart times.1.le)).mp pos
    refine ⟨times,regStart,pos,state.2.1,state.2.2,step.2.2.2 ts ⟨times.1.le,times.2.le.trans hAD⟩ regStart ?_⟩
    intro u out
    obtain ⟨s,hs,hit',_⟩:=BootstrapSingleStepSectionOrder.predecessor hn out
    exact (Option.some.inj (pos.symm.trans hit')).le.trans hs
  rcases step.2.1 with ⟨ts,times,tout,outTime,reg,pos,_,_,_⟩|⟨H,time,reg,_,_,leaves⟩
  · exact ⟨ts,finish times reg outTime.1.le pos⟩
  have hAH:A≤H:=by
    by_contra bad
    exact leaves A ⟨lt_of_not_ge bad,hAD⟩ (fun t ht=>quiet t ⟨time.1.trans ht.1,ht.2⟩)
  have active:=((result.2.1 H reg).2.2.2.2.2 n hn te (source reg time.1)).2.2
  obtain ⟨ts,times,pos,_,_⟩:=active.2.1 hAH
  exact ⟨ts,finish times reg (times.2.le.trans hAH) pos⟩

theorem outgoing_of_quiet (result:Result C B r d h Cfr Cevt tol) (flight:r.Ta+d.window<C.Tplus)
    (hn:n<N) (old:Regime C B r h te) (donor:outgoing q L N (n+1) te C.hStar C.Rout (tags h)=some te)
    (adm:Admitted h n te) {ts:ℝ} (start:Positive C B r h n te ts)
    (quiet:∀t∈Icc ts (ts+tau q L n*C.Tplus),QuietAt C h t):Reached (n:=n) C B r h te:=by
  have step:=(result.2.2.2.2.1 n hn te old donor).2 adm
  rcases step.2.1 with reached|⟨H,time,reg,_,noOut,leaves⟩
  · exact reached
  have initial:=start.2.1
  have geo:=initial.2.2.choose_spec.2.1
  have endBefore:ts+tau q L n*C.Tplus≤deadline q L C B n te:=(add_le_add_left start.1.2.le _)
  have tsBefore:ts≤H:=by
    by_contra bad
    have time':ts∈Ioc H (deadline q L C B n te):=⟨lt_of_not_ge bad,start.1.2.le.trans
      (le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le reg.2.1.1.2.2.2.2.2.2.2.1.le))⟩
    apply leaves ts time'
    intro t ht k kN
    exact ((geo.2.2 0 k kN t ⟨old.2.2.choose_spec.2.1.1.1.trans (time.1.trans ht.1),ht.2⟩).2.2.2.2.1 (Or.inl rfl)).2.2.2.2.1 rfl
  have elapsed:ts+tau q L n*C.Tplus≤H:=by
    by_contra bad
    exact leaves _ ⟨lt_of_not_ge bad,endBefore⟩ (fun t ht=>quiet t ⟨tsBefore.trans ht.1,ht.2⟩)
  have pos:positive q L N n H C.hStar C.Rout (tags h)=some ts:=(clip_some.mp
    ((positive_prefix h old.1 geo.1.1 reg.2.2.choose_spec.2.1.1 tsBefore).symm.trans start.2.2.1)).1
  have price:ts+tau q L n*(r.Ta+d.window)≤H:=(add_le_add_right (mul_le_mul_of_nonneg_left flight.le (tau_pos q L n).le) ts).trans elapsed
  obtain ⟨tout,when,out,_⟩:=((result.2.1 H reg).1.2 n hn ts pos _ reg.2.2.choose_spec.1).2 price
  exact ((when.2.trans_le price).not_ge (noOut tout out)).elim

def Both {q L:ℝ} {N:ℕ} {hq:1<q} (C:Constants) (B:BootstrapRegimeComparison.Constants)
    (r:Reference) (h:Pair q L N hq):Prop:=
  ∀n<N,∀te:ℝ,Regime C B r h te → outgoing q L N (n+1) te C.hStar C.Rout (tags h)=some te →
    Admitted h n te →
    ((∀t∈Icc te (te+tau q L n*(B.Csched*(1+ell q L n))),QuietAt C h t) → ∃ts,Positive C B r h n te ts) ∧
    ∀ts:ℝ,Positive C B r h n te ts → (∀t∈Icc ts (ts+tau q L n*C.Tplus),QuietAt C h t) →
      Reached (n:=n) C B r h te

theorem both (result:Result C B r d h Cfr Cevt tol) (flight:r.Ta+d.window<C.Tplus):Both C B r h:=
  fun _ hn _ old donor adm=>⟨positive_of_quiet result hn old donor adm,
    fun _ start=>outgoing_of_quiet result flight hn old donor adm start⟩

end EulerLean.Patch.BootstrapSeparateStageDeadlines

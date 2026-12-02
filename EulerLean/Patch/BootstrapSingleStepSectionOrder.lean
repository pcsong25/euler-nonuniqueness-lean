import EulerLean.Patch.BootstrapOriginalRegimeAtContact

/-! Ordering of the actual native options on any tested prefix. A receiver
that is still waiting for its first outgoing section can have no later
active lower-index neighbor. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSingleStepSectionOrder
open Euler Vortex Scales BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeComparison

variable {q L H:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {C:BootstrapRegimeGeometry.Constants}

theorem predecessor (hn:n<N) {tout:ℝ} (out:outgoing q L N n H C.hStar C.Rout (tags h)=some tout):
    ∃ts≤tout,positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
      ∃u≤ts,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some u:=by
  obtain ⟨posForm,outForm⟩:=ordinary_sections (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) hn (tags h)
  rw [outForm] at out
  cases hit:positive q L N n H C.hStar C.Rout (tags h) with
  | none=>simp [hit] at out
  | some ts=>
    have tsle:ts≤tout:=(first_mem (show first (shapeRadius q L n (tags h)) ts H C.Rout=some tout from
      by simpa only [hit,Option.bind_some] using out)).1
    refine ⟨ts,tsle,rfl,?_⟩
    rw [posForm] at hit
    cases donor:outgoing q L N (n+1) H C.hStar C.Rout (tags h) with
    | none=>simp [donor] at hit
    | some u=>
      rw [donor,Option.bind_some] at hit
      exact ⟨u,(first_mem hit).1,rfl⟩

theorem deeper {te:ℝ} (out:outgoing q L N n H C.hStar C.Rout (tags h)=some te) :
    ∀k≥n,k≤N → ∃u≤te,outgoing q L N k H C.hStar C.Rout (tags h)=some u:=by
  intro k hnk
  induction k,hnk using Nat.le_induction with
  | base=>exact fun _=>⟨te,le_rfl,out⟩
  | succ k _ ih=>
    intro hk
    obtain ⟨v,hv,here⟩:=ih (Nat.le_of_succ_le hk)
    obtain ⟨ts,hts,_,u,hu,hit⟩:=predecessor hk here
    exact ⟨u,hu.trans (hts.trans hv),hit⟩

/-- For a donor that exited strictly before the horizon, recursive option
ordering suffices. At the donor horizon itself, the sole extra input is the
separation of each ordinary positive section from its own outgoing section. -/
theorem only_late_receiver {te:ℝ} {B:Constants} (hB:B.admissible) (hn:n<N) (hH:te≤H)
    (donor:outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te)
    (before:∀u:ℝ,outgoing q L N n H C.hStar C.Rout (tags h)=some u → H≤u)
    (seam:H=te → ∀k<N,positive q L N k H C.hStar C.Rout (tags h)=some H →
      outgoing q L N k H C.hStar C.Rout (tags h)≠some H)
    {k:ℕ} {u:ℝ} (act:Active C h H k u H) (late:B.sEnt≤(H-u)/tau q L k):k=n ∧ u=te:=by
  have elapsed:0<(H-u)/tau q L k:=hB.2.2.2.2.2.2.2.2.1.trans_le late
  have prev:u<H:=sub_pos.mp ((div_pos_iff_of_pos_right (tau_pos ..)).mp elapsed)
  obtain hl|eq|hr:=lt_trichotomy k n
  · obtain ⟨v,hv,hit⟩:=deeper act.2.1 n hl hn.le
    exact False.elim (prev.not_ge ((before v hit).trans hv))
  · subst k
    exact ⟨rfl,Option.some.inj (act.2.1.symm.trans donor)⟩
  · obtain ⟨v,hv,out⟩:=deeper donor k hr act.1.le
    obtain ⟨ts,hts,pos,_,_,_⟩:=predecessor act.1 out
    have current: H≤ts:=((act.2.2.2.resolve_left (by decide)).2 ts pos)
    have eq:H=te:=le_antisymm (current.trans (hts.trans hv)) hH
    have vH:v=H:=le_antisymm (hv.trans hH) (current.trans hts)
    have tsH:ts=H:=le_antisymm (hts.trans vH.le) current
    exact False.elim (seam eq k act.1 (pos.trans (congrArg some tsH)) (out.trans (congrArg some vH)))

end EulerLean.Patch.BootstrapSingleStepSectionOrder


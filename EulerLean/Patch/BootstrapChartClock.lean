import EulerLean.Patch.Definition41
import EulerLean.Scales.SourceComparisonShortClock
import EulerLean.Scales.OriginalSectionSchedule

/-! The native pre-entry clock in §4.3, including a finer chain that has
not yet reached an outgoing section. The endpoint is capped by the
actual tested horizon, never by an assumed future crossing. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapChartClock
open Set Filter Scales BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry
open BootstrapRegimeComparison Definition41
open scoped Topology
variable {q L H : ℝ} {N : ℕ} {hq : 1 < q}

def cappedOutgoing (C : BootstrapRegimeGeometry.Constants) (h : Pair q L N hq)
    (H : ℝ) (n : ℕ) : ℝ :=
  (outgoing q L N n H C.hStar C.Rout (tags h)).getD H

private theorem duration_step {q L Csched : ℝ} {n N : ℕ} (hn : n < N) :
    Csched*OriginalSectionSchedule.duration q L n N =
      Csched*OriginalSectionSchedule.duration q L (n+1) N +
        tau q L n*(Csched*(1+ell q L n)) := by
  have hs : OriginalSectionSchedule.duration q L n N =
      tau q L n*(1+ell q L n)+OriginalSectionSchedule.duration q L (n+1) N := by
    exact Finset.sum_eq_sum_Ico_succ_bot hn _
  rw [hs]
  ring

/-- Every section deadline, even if the current prefix stops before the
section occurs, obeys the same physical finite schedule. -/
theorem capped_outgoing_le {C : BootstrapRegimeGeometry.Constants}
    {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}
    (hb : Regime C B r h H) (hL : Real.log 8 ≤ L) {n : ℕ} (hn : n ≤ N) :
    cappedOutgoing C h H n ≤
      (B.Csched+C.Tplus)*OriginalSectionSchedule.duration q L n N := by
  obtain ⟨h3,hr,turn,hMatch,hGeom,hComp⟩ := hb
  have hH := hGeom.1
  have hCs : 0 ≤ B.Csched := hComp.1.2.2.2.2.2.2.2.2.2.1.le
  have hArc : 0 ≤ C.Tplus := hr.1.2.2.2.2.2.2.2.1.le
  have hNonneg : 0 ≤ B.Csched+C.Tplus := add_nonneg hCs hArc
  have hGeomAt := hGeom.2.2
  induction hn using Nat.decreasingInduction with
  | self =>
    simp [cappedOutgoing, (top_pair N (tags h) hH.1).2.1, OriginalSectionSchedule.top]
  | of_succ n hn ih =>
    have hEq := ordinary_sections (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) hn (tags h)
    obtain ⟨Φ,G,hComparison⟩ := hComp.2 n hn
    cases he : outgoing q L N (n+1) H C.hStar C.Rout (tags h) with
    | none =>
      have hp : positive q L N n H C.hStar C.Rout (tags h)=none := by rw [hEq.1,he];rfl
      have ho : outgoing q L N n H C.hStar C.Rout (tags h)=none := by rw [hEq.2,hp];rfl
      have hi : H ≤ (B.Csched+C.Tplus)*OriginalSectionSchedule.duration q L (n+1) N := by
        simpa [cappedOutgoing,he] using ih
      have hz := mul_nonneg (tau_pos q L n).le
        (mul_nonneg hNonneg (by linarith only [ell_nonneg h3 hL n] : 0≤1+ell q L n))
      simp only [cappedOutgoing,ho,Option.getD_none]
      rw [duration_step hn]
      linarith
    | some te =>
      have hte := (section_mem (q:=q) (L:=L) (N:=N) (hStar:=C.hStar) (Rout:=C.Rout)
        hH.1 (tags h) (N-(n+1))).2 te (by simpa [outgoing, Nat.succ_le_iff.mpr hn] using he)
      have hi : te ≤ (B.Csched+C.Tplus)*OriginalSectionSchedule.duration q L (n+1) N := by
        simpa [cappedOutgoing,he] using ih
      cases hp : positive q L N n H C.hStar C.Rout (tags h) with
      | none =>
        have ho : outgoing q L N n H C.hStar C.Rout (tags h)=none := by rw [hEq.2,hp];rfl
        have hAt := hComparison te H ⟨hH.1,le_rfl⟩
          ⟨hn,he,hte.2,Or.inr ⟨hn,fun ts hs => by rw [hp] at hs;cases hs⟩⟩
        have hDeadline := hAt.2.2.2.2.2.2.2.2.2.2.2.1
        have hNative : (H-te)/tau q L n ≤ (B.Csched+C.Tplus)*(1+ell q L n) :=
          hDeadline.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hArc)
            (by linarith only [ell_nonneg h3 hL n]))
        have hh := (div_le_iff₀ (tau_pos q L n)).mp hNative
        simp only [cappedOutgoing,ho,Option.getD_none]
        rw [duration_step hn]
        linarith only [hh,hi]
      | some ts =>
        have hs := (BootstrapFiniteSections.positive_iff h h3 hH hn he).mp hp
        have hAt := hComparison te ts ⟨hte.1.trans hs.1.1,hs.1.2⟩
          ⟨hn,he,hs.1.1,Or.inr ⟨hn,fun u hu => (Option.some.inj (hp.symm.trans hu)).le⟩⟩
        have hDeadline := hAt.2.2.2.2.2.2.2.2.2.2.2.1
        have hApply {t : ℝ} (ht : t ∈ Icc ts H)
            (hOut : ∀ u, outgoing q L N n H C.hStar C.Rout (tags h)=some u → t≤u) :
            t ≤ (B.Csched+C.Tplus)*OriginalSectionSchedule.duration q L n N := by
          have htH : t ∈ Icc 0 H := ⟨hte.1.trans (hs.1.1.trans ht.1),ht.2⟩
          have ha := (hGeomAt 1 n hn.le t htH).2.2.2.2.2.1
            ⟨rfl,hn,⟨ts,ht.1,hp⟩,hOut⟩ ts hp
          have hArcTime := ha.2.1.2
          have hh := OriginalSectionSchedule.advance h3 hL hn hArc le_rfl hi hDeadline hArcTime
          have hevent : te+tau q L n*((ts-te)/tau q L n+(t-ts)/tau q L n)=t := by
            field_simp [(tau_pos q L n).ne']
            ring
          rwa [hevent] at hh
        cases ho : outgoing q L N n H C.hStar C.Rout (tags h) with
        | none =>
          simp only [cappedOutgoing,ho,Option.getD_none]
          exact hApply ⟨hs.1.2,le_rfl⟩ (fun u hu => by rw [ho] at hu;cases hu)
        | some to_ =>
          have ht := (BootstrapFiniteSections.outgoing_iff h h3 hH hn hp).mp ho
          simp only [cappedOutgoing,ho,Option.getD_some]
          exact hApply ht.1 (fun u hu => by rw [ho] at hu;simpa using (Option.some.inj hu).le)

/-- The existing lower chart persists before its actual adjacent donor
section, including a prefix on which that section has not occurred. -/
theorem before_donor_chart {C : BootstrapRegimeGeometry.Constants} {h : Pair q L N hq}
    {n : ℕ} (hn : n < N) {t : ℝ}
    (hBefore : ∀ te, outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → t≤te) :
    inStage q L N n H C.hStar C.Rout (tags h) 1 .chart t := by
  refine Or.inr ⟨hn,?_⟩
  intro ts hp
  have hEq := (ordinary_sections (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) hn (tags h)).1
  cases he : outgoing q L N (n+1) H C.hStar C.Rout (tags h) with
  | none => rw [hEq,he] at hp;cases hp
  | some te =>
    rw [hEq,he] at hp
    exact (hBefore te he).trans (first_mem hp).1

/-- A single scale threshold before every cutoff makes the entire actual
inactive history arbitrarily short on its own original receiver clock.
No future positive/outgoing section is assumed. -/
theorem eventually_preentry_clock {q : ℝ} (h3 : 3≤q)
    (C : BootstrapRegimeGeometry.Constants) (B : BootstrapRegimeComparison.Constants)
    (hCs : 0≤B.Csched+C.Tplus) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hq : 1<q} {h : Pair q L N hq} {H : ℝ}
      {r : Reference}, Regime C B r h H → ∀ {n : ℕ}, n<N →
      ∀ t ∈ Icc (0:ℝ) H,
      (∀ te, outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → t≤te) →
      t/tau q L n<ε := by
  filter_upwards [SourceComparisonShortClock.eventually_finite_schedule h3 hCs hε] with L hClock
  intro N hq h H r hb n hn t ht hBefore
  have hc : t≤cappedOutgoing C h H (n+1) := by
    cases he : outgoing q L N (n+1) H C.hStar C.Rout (tags h) with
    | none => simpa [cappedOutgoing,he] using ht.2
    | some te => simpa [cappedOutgoing,he] using hBefore te he
  have hSchedule := (hc.trans (capped_outgoing_le hb hClock.1 (Nat.succ_le_iff.mpr hn))).trans
    (mul_le_mul_of_nonneg_left (OriginalSectionSchedule.le_inclusive h3 hClock.1 (n+1) N) hCs)
  exact hClock.2.2 n (n+1) N (Nat.lt_succ_self _) t ht.1 hSchedule

end EulerLean.Patch.BootstrapChartClock

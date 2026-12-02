import EulerLean.Patch.BootstrapMeasuredStepDeadlines

/-! A single measured step fits inside the unit interval at one scale
before every finite cutoff. Only the attained donor time is used to
price its deadline. The step at that horizon supplies both actual roots. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapMeasuredPhysicalDeadline
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry Definition41 BootstrapSectionTimes
open BootstrapChartClock BootstrapSectionRestriction BootstrapMeasuredStepDeadlines
open private duration_step from EulerLean.Patch.BootstrapChartClock

def deadline (q L:ℝ) (C:Constants) (B:BootstrapRegimeComparison.Constants) (n:ℕ) (te:ℝ):ℝ:=
  te+tau q L n*(B.Csched*(1+ell q L n))+tau q L n*C.Tplus

/-- The deadline and the identity of the donor at that horizon are known
from the actual regime only up to the measured donor, including te=0. -/
theorem eventually_inside {q:ℝ} (h3:3≤q) (C:Constants) (r:Reference) (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible):
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {te:ℝ},Regime C B r h te → n<N →
      outgoing q L N (n+1) te C.hStar C.Rout (tags h)=some te →
      let D:=deadline q L C B n te
      D∈Ioo te 1 ∧ D≤(B.Csched+C.Tplus)*OriginalSectionSchedule.duration q L n N ∧
        outgoing q L N (n+1) D C.hStar C.Rout (tags h)=some te:=by
  have hT:=hr.1.2.2.2.2.2.2.2.1
  have hC:=hB.2.2.2.2.2.2.2.2.2.1
  have hK:=add_nonneg hC.le hT.le
  filter_upwards [OriginalSectionSchedule.eventually_inside_unit h3 hK,eventually_ge_atTop (Real.log 8)] with L inside hL
  intro N n hq h te reg hn source
  let D:=deadline q L C B n te
  have hτ:=tau_pos q L n
  have hℓ:=ell_nonneg h3 hL n
  have cap:=capped_outgoing_le reg hL (show n+1≤N from hn)
  simp only [cappedOutgoing,source,Option.getD_some] at cap
  have bound:D≤(B.Csched+C.Tplus)*OriginalSectionSchedule.duration q L n N:=by
    rw [duration_step hn]
    dsimp only [D,deadline]
    nlinarith only [cap,mul_nonneg (mul_nonneg hτ.le hT.le) hℓ]
  have endLt:D<1:=bound.trans_lt (inside n N)
  have openTime:te<D:=by
    apply lt_add_of_lt_of_nonneg _ _
    · exact lt_add_of_pos_right _ (mul_pos hτ (mul_pos hC (by linarith only [hℓ])))
    · exact (mul_pos hτ hT).le
  have te0:=reg.2.2.choose_spec.2.1.1.1
  have clipDonor:=outgoing_prefix (n:=n+1) (hStar:=C.hStar) (Rout:=C.Rout) h h3 te0
    ⟨te0.trans openTime.le,endLt.le⟩ openTime.le
  exact ⟨⟨openTime,endLt⟩,bound,(clip_some.mp (clipDonor.symm.trans source)).1⟩

/-- The two measured roots lie strictly inside their own stage budgets.
The same receiver outgoing root is recorded at the deadline and again
on restriction to the physical instant when that root was reached. -/
theorem at_deadline {q L te P A M Z J Cevt tol:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference} (hn:n<N)
    (reg:Regime C B r h (deadline q L C B n te))
    (source:outgoing q L N (n+1) (deadline q L C B n te) C.hStar C.Rout (tags h)=some te)
    (step:Proposition51.Step C B h r n (deadline q L C B n te) te P A M Z J Cevt tol):
    let D:=deadline q L C B n te
    (∃tout∈Ioo te D,outgoing q L N n D C.hStar C.Rout (tags h)=some tout) ∧ Reached (n:=n) C B r h te:=by
  let D:=deadline q L C B n te
  have unit:=reg.2.2.choose_spec.2.1.1
  obtain ⟨ts,times,tout,outs,hp,ho,_⟩:=step.2.2.1 (le_refl D)
  have endLt:tout<D:=outs.2.trans (add_lt_add_left times.2 _)
  have hitTime:=BootstrapOutgoingPairGeometry.entry_mem reg hn.le ho
  have actualP:=((BootstrapFiniteSections.positive_iff h reg.1 unit hn source).mp hp).2.1
  have actualO:=((BootstrapFiniteSections.outgoing_iff h reg.1 unit hn hp).mp ho).2.1
  have pClip:positive q L N n tout C.hStar C.Rout (tags h)=some ts:=
    (positive_prefix h reg.1 hitTime.1 unit hitTime.2).trans (clip_some.mpr ⟨hp,outs.1.le⟩)
  have oClip:outgoing q L N n tout C.hStar C.Rout (tags h)=some tout:=
    (outgoing_prefix h reg.1 hitTime.1 unit hitTime.2).trans (clip_some.mpr ⟨ho,le_rfl⟩)
  exact ⟨⟨tout,⟨times.1.trans outs.1,endLt⟩,ho⟩,ts,times,tout,outs,regime_prefix hitTime.1 hitTime.2 reg,
    pClip,oClip,actualP,actualO⟩

/-- One scale works for every finite donor. The selected step can be
applied using just the longer regime through this physical deadline. -/
theorem eventually_on_donor {q:ℝ} (h3:3≤q) (C:Constants) (r:Reference) (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible):
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {te:ℝ},Regime C B r h te → n<N →
      outgoing q L N (n+1) te C.hStar C.Rout (tags h)=some te →
      let D:=deadline q L C B n te
      D∈Ioo te 1 ∧ outgoing q L N (n+1) D C.hStar C.Rout (tags h)=some te ∧
      ∀{P A M Z J Cevt tol:ℝ},Regime C B r h D →
        (outgoing q L N (n+1) D C.hStar C.Rout (tags h)=some te →
          Proposition51.Step C B h r n D te P A M Z J Cevt tol) →
        (∃tout∈Ioo te D,outgoing q L N n D C.hStar C.Rout (tags h)=some tout) ∧ Reached (n:=n) C B r h te:=by
  filter_upwards [eventually_inside h3 C r hr B hB] with L inside
  intro N n hq h te reg hn source
  obtain ⟨time,_,recorded⟩:=inside reg hn source
  exact ⟨time,recorded,fun later step=>at_deadline hn later recorded (step recorded)⟩

end EulerLean.Patch.BootstrapMeasuredPhysicalDeadline

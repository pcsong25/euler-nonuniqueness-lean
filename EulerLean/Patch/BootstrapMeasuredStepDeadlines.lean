import EulerLean.Patch.BootstrapAllFiniteStepEvents
import EulerLean.Patch.BootstrapArcContact
import EulerLean.Patch.BootstrapStrictComparisonSchedule

/-! The measured step already completed on a shorter prefix obeys
both strict deadlines there, even if the next receiver will use a
different shooting interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapMeasuredStepDeadlines
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry Definition41 BootstrapSectionTimes
open BootstrapArcParametersAll SourceNormalizationJetsC1

def Reached {q L:ℝ} {N n:ℕ} {hq:1<q} (C:Constants) (B:BootstrapRegimeComparison.Constants)
    (r:Reference) (h:Pair q L N hq) (te:ℝ):Prop:=
  ∃ts∈Ioo te (te+tau q L n*(B.Csched*(1+ell q L n))),∃tout∈Ioo ts (ts+tau q L n*C.Tplus),
    Regime C B r h tout ∧ positive q L N n tout C.hStar C.Rout (tags h)=some ts ∧
    outgoing q L N n tout C.hStar C.Rout (tags h)=some tout ∧
    MaterialCombinedGeometricStop.physicalDifference q L n (tags h) ts=C.hStar ∧ shapeRadius q L n (tags h) tout=C.Rout

theorem of_outgoing {q L H te tout w ε P A M Z J Cevt tol g:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference} (reg:Regime C B r h H)
    (timePrice:r.Ta+w<C.Tplus) (arc:ArcOnRegime C r h H w ε) (clock:BootstrapStrictComparisonSchedule.Bounds C B h H g)
    (hn:n<N) (donor:outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te)
    (step:Proposition51.Step C B h r n H te P A M Z J Cevt tol)
    (out:outgoing q L N n H C.hStar C.Rout (tags h)=some tout):Reached (n:=n) C B r h te:=by
  have unit:=reg.2.2.choose_spec.2.1.1
  have teMem:=BootstrapOutgoingPairGeometry.entry_mem reg (show n+1≤N from hn) donor
  have toMem:=BootstrapOutgoingPairGeometry.entry_mem reg hn.le out
  obtain ⟨ts,ht,hp,positiveAt,radiusAt,_⟩:=step.2.2.2 tout out
  let τ:=tau q L n
  let S:=(ts-te)/τ
  have hτ:0<τ:=tau_pos q L n
  have inv:time te τ S=ts:=by dsimp only [S,time];rw [mul_div_cancel₀ _ hτ.ne'];ring
  have chart:Proposition51.Chart C h n H te S:=⟨div_nonneg (sub_nonneg.mpr ht.1.le) hτ.le,
    inv.trans_le (ht.2.le.trans toMem.2),inv ▸ BootstrapPositiveSection.chart_before hn hp le_rfl⟩
  have small:=((clock.1 n hn te donor).2 S chart)
  have bound:=BootstrapArcContact.before_deadline reg arc toMem (BootstrapNativePairEntry.outgoing_arc reg hn out) hp
  have first:ts<te+τ*(B.Csched*(1+ell q L n)):=by
    have lt:=(div_lt_iff₀ hτ).mp small
    linarith only [lt,mul_comm τ (B.Csched*(1+ell q L n))]
  have last:tout<ts+τ*C.Tplus:=by
    have lt:=(div_lt_iff₀ hτ).mp (bound.trans timePrice)
    linarith only [lt,mul_comm τ C.Tplus]
  have keepPos:positive q L N n tout C.hStar C.Rout (tags h)=some ts:=
    (BootstrapSectionRestriction.positive_prefix h reg.1 toMem.1 unit toMem.2).trans
      (BootstrapSectionRestriction.clip_some.mpr ⟨hp,ht.2.le⟩)
  have keepOut:outgoing q L N n tout C.hStar C.Rout (tags h)=some tout:=
    (BootstrapSectionRestriction.outgoing_prefix h reg.1 toMem.1 unit toMem.2).trans
      (BootstrapSectionRestriction.clip_some.mpr ⟨out,le_rfl⟩)
  exact ⟨ts,⟨ht.1,first⟩,tout,⟨ht.2,last⟩,BootstrapSectionRestriction.regime_prefix toMem.1 toMem.2 reg,
    keepPos,keepOut,positiveAt,radiusAt⟩

end EulerLean.Patch.BootstrapMeasuredStepDeadlines

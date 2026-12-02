import EulerLean.Patch.BootstrapMeasuredSectionClock
import EulerLean.Patch.BootstrapMeasuredSectionAmplitude

/-! The signed logarithmic clock for arbitrary boxed original lower
chart data. Its error is expressed directly in the two physical
prices of the source variation-of-constants formula. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSignedSectionTime
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapOutgoingPairReference
open SourceNormalizationJetsC1 BootstrapScatteringDirection BootstrapAdjacentLine
open BootstrapReceiverEquation CurrentWeightedDifferenceIntegral BootstrapSectionDelayEndpoint
open BootstrapRegimeComparison BootstrapMeasuredSectionClock BootstrapMeasuredSectionAmplitude
open ReceiverShootingPhaseInterval

def phase {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (n:ℕ) (te θ:ℝ) (Φ:Phases n) : ℝ :=
  θ+Φ (Fin.last n) 0 te+Real.pi/4-2*Complex.arg (mean h 1 n te-mean h 1 (n+1) te)

def price {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (r:Reference) (n:ℕ)
    (te ts θ:ℝ) (Φ:Phases n) : ℝ :=
  let S:=(ts-te)/tau q L n
  |physical h n te 0| /epsilon q L n+
    (∫v in 0..S,weight (nativeRate h n te) v*|residual h r n te θ Φ v|)/epsilon q L n

private theorem amplitude_floor {q L H te ts:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    (hg:Regime C B r h H) (hL:0<L) (hn:n<N) (hd:outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te)
    (hit:positive q L N n H C.hStar C.Rout (tags h)=some ts) (hLate:B.sEnt≤(ts-te)/tau q L n) :
    B.cw/2≤amplitude h n te ((ts-te)/tau q L n) C.hStar := by
  let S:=(ts-te)/tau q L n
  let W:=weight (nativeRate h n te)
  have hτ:=tau_pos q L n
  have ht:=(BootstrapFiniteSections.positive_iff h hg.1 hg.2.2.choose_spec.2.1.1 hn hd).mp hit
  have hS:0≤S:=div_nonneg (sub_nonneg.mpr ht.1.1) hτ.le
  have he:time te (tau q L n) S=ts:=by dsimp only [time,S];rw [mul_div_cancel₀ _ hτ.ne'];ring
  obtain ⟨_,_,hpre⟩:=current_weighted_guards hg hL hn
  have hrow:=hpre hd hS (he.trans_le ht.1.2) (BootstrapPositiveSection.chart_before hn hit he.le)
  have hw:=((hrow.2.2.2.2.1) S ⟨hLate,le_rfl⟩).1
  have ht1:ts∈Icc (0:ℝ) 1:=⟨(BootstrapOutgoingPairGeometry.entry_mem hg hn hd).1.trans ht.1.1,
    ht.1.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have hD:nativeDifference h n te S=C.hStar:=by
    unfold nativeDifference
    rw [he]
    change (ActualReceiverShapeBounds.state q L n (canonicalTags h 1) ts).2.1-
      (ActualReceiverShapeBounds.state q L n (canonicalTags h 0) ts).2.1=_
    rw [BootstrapSectionDelayIntegral.agrees (n:=n) h hg.1 1 ht1,BootstrapSectionDelayIntegral.agrees (n:=n) h hg.1 0 ht1]
    exact ht.2.1
  rw [hD] at hw
  exact ((le_div_iff₀ (epsilon_pos hL q n)).mpr hw).trans_eq (by unfold amplitude;dsimp only [W,weight];ring)

theorem eventually_clock {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference} (hr:r.valid C)
    (hK:1024≤C.Kout) (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (P:ℝ)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H tout:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq},
      Regime C B r h H → BootstrapOriginalLowerData.Data h P n → BootstrapDonorImpulse.InitiallyZero h → n<N →
      outgoing q L N n H C.hStar C.Rout (tags h)=some tout →
      ∃te∈Icc (0:ℝ) H,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te ∧
      ∃ts∈Ioc te tout,positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
      ∃(Φ:Phases n) (G:Graphs n),At C B h n Φ G te ts ∧
      (∀v∈Icc (0:ℝ) ((ts-te)/tau q L n),At C B h n Φ G te (time te (tau q L n) v)) ∧
      ∀θ:ℝ,Circle.exp θ=turn h (n+1) te →
      let ψ:=phase h n te θ Φ
      let A:=amplitude h n te ((ts-te)/tau q L n) C.hStar
      let E:=price h r n te ts θ Φ
      let D:=SignedCoefficient.H ψ
      (Circle.exp θ:Plane)=ExitMap.exitDirection (centered h 1 (n+1) te) ∧ B.cw/2≤A ∧ |A-D|<E+ε ∧
      ∀z∈Icc psiMinus psiPlus,∀k:ℤ,ψ=z+(k:ℝ)*Real.pi →
        mStar≤D ∧ |tout/tau q L n-predicted q L C r n te D|<
          ε+(lambda*min (B.cw/2) mStar)⁻¹*E := by
  let m:=min (B.cw/2) mStar
  have hm:0<m:=lt_min (half_pos hB.1) properties.1
  let K:=(lambda*m)⁻¹
  have hK0:0<K:=inv_pos.mpr (mul_pos lambda_pos hm)
  let δ:=ε/(2*(1+K))
  have hξ:0<δ:=div_pos hε (by positivity)
  have hξcost:δ*(2*(1+K))=ε:=div_mul_cancel₀ _ (by positivity)
  have hξle:δ≤ε:=by nlinarith only [hξcost,hξ,mul_nonneg hξ.le hK0.le]
  have hsEnt:0<B.sEnt:=hB.2.2.2.2.2.2.2.2.1
  filter_upwards [BootstrapSectionChartOrigin.eventually_lower h3 P,
    BootstrapMeasuredSectionClock.eventually_clock_of_origin h3 hr B hB hU hδ ha hk hξ,
    eventually_amplitude_of_zero h3 hr hK B hB hU hδ ha hk hξ,
    BootstrapEarlySectionRate.eventually_early_of_origin h3 hr B hB hU hδ hsEnt.le zero_lt_one,
    eventually_gt_atTop (0:ℝ)] with L horigin hclock hamp hlate hL
  intro H tout N n hq h hg hLower hz hn hout
  have hi:=horigin hLower
  obtain ⟨te,hte,hd,ts,hts,hit,_,hTime,_⟩:=hclock hg hi hn hout
  obtain ⟨Φ,G,hrows⟩:=hamp hg hz n hn hi
  obtain ⟨hAt,hAll,hψ⟩:=hrows hd hit
  have hA:=amplitude_floor hg hL hn hd hit (hlate hg hi hn hd hit).1.le
  refine ⟨te,hte,hd,ts,hts,hit,Φ,G,hAt,hAll,?_⟩
  intro θ hθ
  let ψ:=phase h n te θ Φ
  let A:=amplitude h n te ((ts-te)/tau q L n) C.hStar
  let E:=price h r n te ts θ Φ
  let D:=SignedCoefficient.H ψ
  obtain ⟨hdir,_,hcoef⟩:=hψ θ hθ
  change |A-D|<E+δ at hcoef
  refine ⟨hdir,hA,hcoef.trans_le (add_le_add le_rfl hξle),?_⟩
  intro z hI k hcong
  have hD:mStar≤D:=by
    have heq:= (MaterialReceiverSectionPhase.at_mod_pi (normalizedShift r) (timeRatio q L n) ψ z k hcong).2
    exact ((properties.2.2.2.2.2.2.2 _ hI).1.trans_eq heq.symm)
  refine ⟨hD,?_⟩
  have hlog:=NeutralLogPotentialDecay.abs_log_sub_le hm ((min_le_left _ _).trans hA) ((min_le_right _ _).trans hD)
  have hdif:|predicted q L C r n te A-predicted q L C r n te D|≤K*|A-D|:=by
    have heq:predicted q L C r n te A-predicted q L C r n te D= -(Real.log A-Real.log D)/lambda:=by unfold predicted;ring
    rw [heq,abs_div,abs_neg,abs_of_pos lambda_pos]
    exact (div_le_div_of_nonneg_right hlog lambda_pos.le).trans_eq (by dsimp only [K];ring)
  have hcost:= (abs_sub_le (tout/tau q L n) (predicted q L C r n te A) (predicted q L C r n te D)).trans_lt
    (add_lt_add_of_lt_of_le hTime hdif)
  have hp:=mul_lt_mul_of_pos_left hcoef hK0
  change |tout/tau q L n-predicted q L C r n te D|<ε+K*E
  linarith only [hcost,hp,hξcost,hε]

end EulerLean.Patch.BootstrapSignedSectionTime

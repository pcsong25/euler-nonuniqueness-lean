import EulerLean.Patch.BootstrapSectionDelayEndpoint
import EulerLean.Patch.BootstrapOutgoingEntryLocalization

/-! Absolute outgoing time on two successive physical sections, with
the positive crossing amplitude measured on the original chart. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapMeasuredSectionClock
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41 BootstrapChartMaterial
open BootstrapSectionDelayEndpoint
open private log_price from EulerLean.Patch.OriginalReceiverLogCoefficient

def timeShift (C:Constants) (r:Reference) : ℝ := (Real.log C.hStar-delay C.hStar)/lambda+r.Ta

def predicted (q L:ℝ) (C:Constants) (r:Reference) (n:ℕ) (te A:ℝ) : ℝ :=
  timeRatio q L n*(te/tau q L (n+1))+ell q L n/lambda+timeShift C r-Real.log A/lambda

theorem eventually_clock_of_origin {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H tout:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq},
      Regime C B r h H → BootstrapSectionChartOrigin.AtOrigin h n → n<N → outgoing q L N n H C.hStar C.Rout (tags h)=some tout →
      ∃te∈Icc (0:ℝ) H,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te ∧
      ∃ts∈Ioc te tout,positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
        let A:=amplitude h n te ((ts-te)/tau q L n) C.hStar
        0<A ∧ |tout/tau q L n-predicted q L C r n te A|<ε ∧
        ∀{m target:ℝ},0<m → m≤target → |A-target|≤m/2 →
          |tout/tau q L n-predicted q L C r n te target|<ε+2/(lambda*m)*|A-target| := by
  filter_upwards [on_section_of_origin h3 hr B hB hU hδ (mul_pos (half_pos hε) lambda_pos),
    BootstrapOutgoingEntryLocalization.eventually_ordinary h3 hr B hU hδ ha hk (half_pos hε)] with L hsec hArc
  intro H tout N n hq h hg hp hn hout
  obtain ⟨ts,hts,hit,hFlight,_⟩:=hArc hg hn hout hg.2.2.choose hg.2.2.choose_spec.1
  obtain ⟨te,hte,hd,_,_,_,_⟩:=BootstrapPositiveSection.donor hg hn hit
  obtain ⟨hS,_,hA,hId,hDelay⟩:=hsec hg hp hn hd hit
  let τ:=tau q L n
  let S:=(ts-te)/τ
  let A:=amplitude h n te S C.hStar
  let I:=∫s in 0..S,nativeRate h n te s-lambda
  have hτ:=tau_pos q L n
  have hteS:te<ts:=(sub_pos.mp ((div_pos_iff_of_pos_right hτ).mp hS))
  have hscale:timeRatio q L n*(te/tau q L (n+1))=te/τ:=by
    dsimp only [timeRatio,τ];field_simp [(tau_pos q L (n+1)).ne',hτ.ne']
  have he:(tout/τ-predicted q L C r n te A)=((tout-ts)/τ-r.Ta)-(I-delay C.hStar)/lambda:=by
    unfold predicted timeShift
    rw [hscale]
    change lambda*S+I=ell q L n+Real.log C.hStar-Real.log A at hId
    have hS':S=(ell q L n+Real.log C.hStar-Real.log A-I)/lambda:=
      (eq_div_iff lambda_pos.ne').mpr (by linarith only [hId])
    have hv:tout/τ=(tout-ts)/τ+S+te/τ:=by dsimp only [S];ring
    rw [hv,hS'];ring
  have hBound:|tout/τ-predicted q L C r n te A|<ε:=by
    rw [he]
    have hnrm:|(I-delay C.hStar)/lambda|<ε/2:=by
      rw [abs_div,abs_of_pos lambda_pos]
      exact (div_lt_iff₀ lambda_pos).mpr hDelay
    exact (abs_sub _ _).trans_lt ((add_lt_add hFlight hnrm).trans_eq (add_halves ε))
  refine ⟨te,hte,hd,ts,⟨hteS,hts.2⟩,hit,hA,hBound,?_⟩
  intro m target hm htarget hsmall
  have hlog:|Real.log A-Real.log target|≤(2/m)*|A-target|:=(log_price hm htarget le_rfl hsmall).2
  have hdif:|predicted q L C r n te A-predicted q L C r n te target|≤2/(lambda*m)*|A-target|:=by
    have heq:predicted q L C r n te A-predicted q L C r n te target=
        -(Real.log A-Real.log target)/lambda:=by unfold predicted;ring
    rw [heq,abs_div,abs_neg,abs_of_pos lambda_pos]
    exact (div_le_div_of_nonneg_right hlog lambda_pos.le).trans_eq (by ring)
  exact (abs_sub_le _ (predicted q L C r n te A) _).trans_lt (add_lt_add_of_lt_of_le hBound hdif)


theorem eventually_clock {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (P:ℝ)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H tout ψ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {w:VortexState},
      Regime C B r h H → Prepared h P w ψ → n<N → outgoing q L N n H C.hStar C.Rout (tags h)=some tout →
      ∃te∈Icc (0:ℝ) H,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te ∧
      ∃ts∈Ioc te tout,positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
        let A:=amplitude h n te ((ts-te)/tau q L n) C.hStar
        0<A ∧ |tout/tau q L n-predicted q L C r n te A|<ε ∧
        ∀{m target:ℝ},0<m → m≤target → |A-target|≤m/2 →
          |tout/tau q L n-predicted q L C r n te target|<ε+2/(lambda*m)*|A-target| := by
  filter_upwards [eventually_clock_of_origin h3 hr B hB hU hδ ha hk hε,BootstrapSectionChartOrigin.eventually_prepared h3 P] with L hgen hinit
  intro H tout ψ N n hq h w hg hp hn
  exact hgen hg (hinit hp hn) hn

end EulerLean.Patch.BootstrapMeasuredSectionClock

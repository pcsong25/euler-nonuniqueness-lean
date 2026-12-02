import EulerLean.Patch.BootstrapSectionDelayIntegral
import EulerLean.Patch.OriginalReceiverLogCoefficient

/-! The manuscript delay at the first positive section, measured from the
actual preceding donor event. The inherited initial shape is paid on its
original clock, and the signed difference at the upper endpoint is exact. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSectionDelayEndpoint
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1 BootstrapSectionDelayResidual
open SourceSectionDelayPrimitive BootstrapChartMaterial BootstrapPositiveSection
open private exists_lipschitz_Q from EulerLean.Patch.OriginalReceiverDelayEndpoint
open private entry_Q_small from EulerLean.Patch.OriginalReceiverLogCoefficient
open private clock_identity from EulerLean.Patch.OriginalReceiverCorrectedClock
open scoped Topology

def delay (hStar:ℝ) : ℝ := ∫v in (0:ℝ)..hStar,sourceD v

def amplitude {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (n:ℕ) (te S hStar:ℝ) : ℝ :=
  (epsilon q L n)⁻¹*hStar*Real.exp (-(∫s in 0..S,nativeRate h n te s))

theorem shifted_rate {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (n:ℕ) (te s:ℝ) :
    nativeRate h n te s=nativeRate h n 0 (te/tau q L n+s) := by
  have ht:time te (tau q L n) s=time 0 (tau q L n) (te/tau q L n+s):=by
    rw [time,time,zero_add,mul_add,mul_div_cancel₀ _ (tau_pos q L n).ne']
  unfold nativeRate
  rw [ht]

theorem unstable_at {q L:ℝ} {N n:ℕ} {hq:1<q} (h:Pair q L N hq) (h3:3≤q) (mode:Fin 2)
    {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    (shape h mode n (t/tau q L n)).2.1=unstable q L n (tags h mode) t:=by
  unfold shape
  rw [time,zero_add,mul_div_cancel₀ _ (tau_pos q L n).ne']
  exact congrArg (fun z:SourceSaddleRateDifference.Shape=>z.2.1)
    (BootstrapSectionDelayIntegral.agrees (n:=n) h h3 mode ht)

theorem on_section_of_origin {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H te ts:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq},
      Regime C B r h H → BootstrapSectionChartOrigin.AtOrigin h n → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      positive q L N n H C.hStar C.Rout (tags h)=some ts →
      let S:=(ts-te)/tau q L n
      let rate:=nativeRate h n te
      let amp:=amplitude h n te S C.hStar
      0<S ∧ ContinuousOn rate (Icc (0:ℝ) S) ∧ 0<amp ∧
      lambda*S+(∫s in 0..S,rate s-lambda)=ell q L n+Real.log C.hStar-Real.log amp ∧
      |(∫s in 0..S,rate s-lambda)-delay C.hStar|<ε := by
  obtain ⟨Cd,hCd,hLip⟩:=exists_lipschitz_Q
  have hCd0:=zero_le_one.trans hCd
  have hStar:=hr.1.2.2.1
  have hcw:=hB.1.trans hB.2.1
  have hqtr:0<ε/4:=by positivity
  filter_upwards [BootstrapSectionDelayIntegral.on_schedule_of_origin h3 hr (1+B.Csched) hU hδ hqtr,
    BootstrapCrossingIntegral.eventually_age h3 C B hr.1 hB,
    BootstrapPositiveStart.eventually_strict h3 C B hStar hcw hU hδ,
    BootstrapPositiveSection.eventually_error h3 C Cd hqtr,
    entry_Q_small (B:=C.BRef) h3 hCd0 (by positivity:0≤2*B.Cw) (div_pos hqtr lambda_pos),
    eventually_ge_atTop (Real.log 8)] with L hpath hage hstrict hquiet hentry hl
  intro H te ts N n hq h hg hp hn hd hit
  let τ:=tau q L n
  let S:=(ts-te)/τ
  let a:=te/τ
  let b:=ts/τ
  let U:=fun s=>(shape h 1 n s).2.1
  let rate:=nativeRate h n te
  have hτ:=tau_pos q L n
  have hL:=L_pos_of_log_eight_le hl
  obtain ⟨te',hte,hde,hts,_,_,_⟩:=donor hg hn hit
  have hevent : te'=te:=Option.some.inj (hde.symm.trans hd)
  subst te'
  have hT:=hte.1.trans_lt (hstrict hg hn hd hit)
  have htunit {t:ℝ} (ht:t∈Icc (0:ℝ) H):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have ha:a∈Icc (0:ℝ) b:=⟨div_nonneg hte.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr hts.1⟩
  have hS:0<S:=div_pos (sub_pos.mpr (hstrict hg hn hd hit)) hτ
  have hsch:b≤(1+B.Csched)*(1+ell q L n):=(hage hg hn hd hit).2.2.trans
    (by nlinarith only [ell_nonneg h3 hl n])
  obtain ⟨hcont,hsmall,hFTC⟩:=hpath hg hp hT hts.2 hn (fun _ ht=>chart_before hn hit ht.2) hsch
  have hb:b∈Icc (0:ℝ) b:=⟨ha.1.trans ha.2,le_rfl⟩
  have he {t:ℝ} (ht:t∈Icc (0:ℝ) H):U (t/τ)=unstable q L n (tags h 1) t:=
    unstable_at (n:=n) h h3 1 (htunit ht)
  have htsH:ts∈Icc (0:ℝ) H:=⟨hT.le,hts.2⟩
  have hUs (s:ℝ) (hs:s∈Icc (0:ℝ) b):U s∈Icc (-(1:ℝ)/16) (1/16):=by
    simpa only [mem_Icc,neg_div] using abs_le.mp (hsmall s hs)
  have hhs:C.hStar∈Icc (-(1:ℝ)/16) (1/16):=by constructor <;> linarith only [hStar,hU]
  have hQend:|Q (U b)-Q C.hStar|<ε/4:=by
    have hx:=exit_unstable hg hn hit
    rw [←he htsH] at hx
    exact ((hLip _ (hUs b hb) _ hhs).trans (mul_le_mul_of_nonneg_left hx hCd0)).trans_lt
      (by simpa only [abs_of_nonneg hCd0] using (hquiet n ts (htunit htsH)).2.2)
  have hQin:|Q (U a)|≤ε/4:=by
    have hh:=BootstrapPositiveStart.initial_difference hg hL hU hδ hn hd
    have hq₀:=((hg.2.2.choose_spec.2.1.2.2 0 n hn.le te hte).2.2.2.2.1 (Or.inl rfl)).2.2.2.2.1 rfl
    change |unstable q L n (tags h 1) te-unstable q L n (tags h 0) te|≤_ at hh
    have hI:|U a|≤2*B.Cw*epsilon q L n+|C.BRef| *ReferenceBox.width q L n:=by
      rw [he hte]
      let u:=unstable q L n (tags h 1) te
      let v:=unstable q L n (tags h 0) te
      have htri:|u|≤|u-v|+|v|:=by simpa only [sub_add_cancel] using abs_add_le (u-v) v
      exact htri.trans (add_le_add hh (hq₀.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (by positivity [tau_pos q L n,Scales.h_pos L]))))
    have hh':=hLip _ (hUs a ha) 0 (by norm_num)
    rw [Q_zero,sub_zero,sub_zero] at hh'
    exact ((hh'.trans (mul_le_mul_of_nonneg_left hI hCd0)).trans (hentry n)).trans_eq (mul_div_cancel₀ _ lambda_pos.ne')
  have hsum:a+S=b:=by dsimp only [a,b,S];rw [sub_div];ring
  have hmap:MapsTo (fun s:ℝ=>a+s) (Icc (0:ℝ) S) (Icc (0:ℝ) b):=fun s hs=>
    ⟨add_nonneg ha.1 hs.1,(add_le_add le_rfl hs.2).trans_eq hsum⟩
  have hrc:ContinuousOn rate (Icc (0:ℝ) S):=(hcont.comp (continuous_const.add continuous_id).continuousOn hmap).congr
    (fun s _=>shifted_rate h n te s)
  have hI:(∫s in 0..S,rate s-lambda)=(∫s in a..b,nativeRate h n 0 s-lambda):=by
    calc
      _=∫s in (0:ℝ)..S,nativeRate h n 0 (a+s)-lambda:=intervalIntegral.integral_congr (fun s _=>congrArg (·-lambda) (shifted_rate h n te s))
      _=_:=by simpa only [add_zero,hsum] using intervalIntegral.integral_comp_add_left (a:=0) (b:=S) (fun s=>nativeRate h n 0 s-lambda) a
  have hclock:=clock_identity (lam:=lambda) (epsilon_pos hL q n) hStar rate (hrc.intervalIntegrable_of_Icc hS.le)
  refine ⟨hS,hrc,hclock.1,?_,?_⟩
  · change lambda*S+(∫s in 0..S,rate s-lambda)=Real.log (1/epsilon q L n)+Real.log C.hStar-
      Real.log ((epsilon q L n)⁻¹*C.hStar*Real.exp (-(∫s in 0..S,rate s)))
    simpa only [sub_zero] using hclock.2
  rw [hI,delay,←Q_eq_source_integral hStar.le hhs.2]
  have hdiff:=hFTC a ha b ⟨ha.2,le_rfl⟩
  change |(∫s in a..b,nativeRate h n 0 s-lambda)-(Q (U b)-Q (U a))|<ε/4 at hdiff
  rw [abs_lt] at hdiff hQend ⊢;rw [abs_le] at hQin
  constructor <;> linarith only [hdiff.1,hdiff.2,hQend.1,hQend.2,hQin.1,hQin.2,hε]


theorem on_section {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (P:ℝ)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H te ts ψ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {w:VortexState},
      Regime C B r h H → Prepared h P w ψ → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      positive q L N n H C.hStar C.Rout (tags h)=some ts →
      let S:=(ts-te)/tau q L n
      let rate:=nativeRate h n te
      let amp:=amplitude h n te S C.hStar
      0<S ∧ ContinuousOn rate (Icc (0:ℝ) S) ∧ 0<amp ∧
      lambda*S+(∫s in 0..S,rate s-lambda)=ell q L n+Real.log C.hStar-Real.log amp ∧
      |(∫s in 0..S,rate s-lambda)-delay C.hStar|<ε := by
  filter_upwards [on_section_of_origin h3 hr B hB hU hδ hε,BootstrapSectionChartOrigin.eventually_prepared h3 P] with L hgen hinit
  intro H te ts ψ N n hq h w hg hp hn
  exact hgen hg (hinit hp hn) hn

end EulerLean.Patch.BootstrapSectionDelayEndpoint

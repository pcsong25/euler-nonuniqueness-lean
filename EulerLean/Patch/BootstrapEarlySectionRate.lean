import EulerLean.Patch.BootstrapWeightedChartDifference
import EulerLean.Patch.BootstrapSectionDelayEndpoint

/-! On every fixed early normalized interval the effective-rate
primitive tends uniformly to zero. The same upper estimate forces
the actual positive section beyond every such interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapEarlySectionRate
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapPositiveSection
open BootstrapReceiverEquation HierarchySourceCurrentWeightedDefectC1 CurrentWeightedDifferenceIntegral
open SourceNormalizationJetsC1 SourceSaddleRateDifference
open private fixed_price_small from EulerLean.Patch.OriginalReceiverUniformAmplitude

private theorem rate_at {q L H t ts:ℝ} {N n:ℕ} {hq:1<q} {C:Constants}
    {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}
    (hg:Regime C B r h H) (hn:n<N) (hit:positive q L N n H C.hStar C.Rout (tags h)=some ts)
    (ht:t∈Icc (0:ℝ) ts) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) {Cr M:ℝ} (hCr:0≤Cr)
    (hb:∀p∈smallSaddleBox,∀v∈smallSaddleBox,effectiveRate p v≤M ∧
      (Cr*|v.2.1|≤1/16 → lambda/2≤effectiveRate p v) ∧
      |effectiveRate p v-lambda|≤Cr*(|p.1-1|+|p.2.1-v.2.1|+|p.2.2|+2*|v.2.1|)) :
    let p:=fun m=>ActualReceiverShapeBounds.state q L n (canonicalTags h m) t
    effectiveRate (p 1) (p 0)≤M ∧ |effectiveRate (p 1) (p 0)-lambda|≤
      Cr*(4*error q L C n t+|MaterialCombinedGeometricStop.physicalDifference q L n (tags h) t|) := by
  let p:=fun m=>ActualReceiverShapeBounds.state q L n (canonicalTags h m) t
  have hg0:=hg.2.2.choose_spec.2.1
  obtain ⟨_,_,_,hts,_,_,_⟩:=donor hg hn hit
  have htH:t∈Icc (0:ℝ) H:=⟨ht.1,ht.2.trans hts.2⟩
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,htH.2.trans hg0.1.2⟩
  have hbox (m:Fin 2):p m∈smallSaddleBox:=by
    apply OriginalReceiverStoppedCharts.state_mem
    rw [canonical_axes h hg.1 m n ht1]
    exact source_box_of_chart hU hδ ((hg0.2.2 m n hn.le t htH).2.2.2.2.1
      (BootstrapCoarserCharts.charts_on_prefix (chart_before hn hit ht.2) le_rfl le_rfl m)).1
  have hv:=hb (p 1) (hbox 1) (p 0) (hbox 0)
  refine ⟨hv.1,hv.2.2.trans (mul_le_mul_of_nonneg_left ?_ hCr)⟩
  dsimp only [p]
  rw [BootstrapSectionDelayIntegral.agrees (n:=n) h hg.1 1 ht1,
    BootstrapSectionDelayIntegral.agrees (n:=n) h hg.1 0 ht1]
  obtain ⟨hA,hV,_,hQ⟩:=pointwise hg hn hit ht
  unfold ActualReceiverShapeBounds.state MaterialCombinedGeometricStop.physicalDifference
  linarith only [hA,hV,hQ]

private theorem undo_weight {a x:ℝ→ℝ} {s S M b U:ℝ} (hs:s∈Icc (0:ℝ) S) (hsb:s≤b)
    (hM:0≤M) (hU:0≤U) (hc:ContinuousOn a (Icc (0:ℝ) S))
    (hm:∀z∈Icc (0:ℝ) S,a z≤M) (hw:weight a s*|x s|≤U) : |x s|≤U*Real.exp (M*b) := by
  let I:=∫z in 0..s,a z
  have hi:=intervalIntegral.integral_mono_on (μ:=volume) hs.1
    ((hc.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1) (intervalIntegrable_const (c:=M))
    (fun z hz=>hm z ⟨hz.1,hz.2.trans hs.2⟩)
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hi
  have hx:=mul_le_mul_of_nonneg_right hw (Real.exp_pos I).le
  change Real.exp (-I)*|x s| *Real.exp I≤U*Real.exp I at hx
  rw [Real.exp_neg,show (Real.exp I)⁻¹*|x s| *Real.exp I=|x s| by field_simp] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (hi.trans ((mul_comm s M).trans_le (mul_le_mul_of_nonneg_left hsb hM)))) hU)

theorem eventually_early_of_origin {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) {b ε:ℝ} (hb:0≤b) (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H te ts:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq},
      Regime C B r h H → BootstrapSectionChartOrigin.AtOrigin h n → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      positive q L N n H C.hStar C.Rout (tags h)=some ts →
      let S:=(ts-te)/tau q L n
      let a:=nativeRate h n te
      b<S ∧ ContinuousOn a (Icc (0:ℝ) S) ∧ (∀s∈Icc (0:ℝ) S,lambda/2≤a s) ∧
      ∀s∈Icc (0:ℝ) (min b S),|∫v in 0..s,a v-lambda|<ε := by
  obtain ⟨Cr,hCr,M,hM,hbox⟩:=StoppedReceiverEffectiveRate.on_box
  let U:=2*B.Cw
  have hU0:0≤U:=mul_nonneg (by norm_num) (hB.1.trans hB.2.1).le
  let K:=U*Real.exp (M*b)
  have hK:0≤K:=mul_nonneg hU0 (Real.exp_pos _).le
  have hCr0:=zero_le_one.trans hCr
  let d:=ε/(4*(1+b))
  have hd:0<d:=div_pos hε (by positivity)
  have hstar:=hr.1.2.2.1
  filter_upwards [BootstrapSectionDelayEndpoint.on_section_of_origin h3 hr B hB hU hδ zero_lt_one,
    BootstrapComparisonRateFloor.eventually_rates h3 C hr.1 hU hδ,
    eventually_ge_atTop (Real.log 8),eventually_error h3 C (4*Cr) hd,
    fixed_price_small h3 (mul_nonneg hCr0 hK) hd,fixed_price_small h3 hK (half_pos hstar)]
    with L hsec hfloor hL hErr hEarly hLate
  intro H te ts N n hq h hg hp hn hout hit
  let τ:=tau q L n
  let S:=(ts-te)/τ
  let a:=nativeRate h n te
  have ht:=((BootstrapFiniteSections.positive_iff h h3 hg.2.2.choose_spec.2.1.1 hn hout).mp hit)
  have hte:=(BootstrapOutgoingPairGeometry.entry_mem hg hn hout).1
  have hτ:=tau_pos q L n
  have hclock:time te τ S=ts:=by dsimp only [time,S];rw [mul_div_cancel₀ _ hτ.ne'];ring
  have hpath (s:ℝ) (hs:s∈Icc (0:ℝ) S):time te τ s∈Icc (0:ℝ) ts:=
    ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans_eq hclock⟩
  obtain ⟨hS,hc,_,_,_⟩:=hsec hg hp hn hout hit
  have hh:=BootstrapWeightedChartDifference.upper hg (L_pos_of_log_eight_le hL) hU hδ hn hout hS.le
    (hclock.trans_le ht.1.2) (chart_before hn hit hclock.le)
  have hεn:=(epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have hwidth:0≤ReferenceBox.width q L n:=by unfold ReferenceBox.width;positivity [tau_pos q L n,h_pos L]
  have hR (s:ℝ) (hs:s∈Icc (0:ℝ) S):a s≤M ∧ |a s-lambda|≤Cr*(4*error q L C n (time te τ s)+|physical h n te s|):=
    rate_at hg hn hit (hpath s hs) hU hδ hCr0 hbox
  have hGrow (s:ℝ) (hs:s∈Icc (0:ℝ) S) (hsb:s≤b):|physical h n te s|≤K*epsilon q L n:=
    (undo_weight hs hsb hM.le (mul_nonneg hU0 hεn) hc (fun s hs=>(hR s hs).1) (hh s hs)).trans_eq (by dsimp only [K];ring)
  have hlast:b<S:=by
    by_contra! hf
    have hbound:=hGrow S ⟨hS.le,le_rfl⟩ hf
    change |MaterialCombinedGeometricStop.physicalDifference q L n (tags h) (time te τ S)|≤_ at hbound
    rw [hclock,ht.2.1,abs_of_pos hstar] at hbound
    exact (not_le_of_gt (half_lt_self hstar)) ((hbound.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hwidth) hK)).trans (hLate n))
  refine ⟨hlast,hc,fun s hs=>(hfloor hg ⟨(hpath s hs).1,(hpath s hs).2.trans ht.1.2⟩
    (chart_before hn hit (hpath s hs).2)).1,?_⟩
  intro s hs
  have hbd (v:ℝ) (hv:v∈Icc (0:ℝ) s):|a v-lambda|≤2*d:=by
    have hvS:v∈Icc (0:ℝ) S:=⟨hv.1,hv.2.trans (hs.2.trans (min_le_right _ _))⟩
    have hv1:time te τ v∈Icc (0:ℝ) 1:=⟨(hpath v hvS).1,((hpath v hvS).2.trans ht.1.2).trans hg.2.2.choose_spec.2.1.1.2⟩
    have hE:4*Cr*error q L C n (time te τ v)<d:=by
      simpa only [abs_of_nonneg (mul_nonneg (by norm_num:0≤(4:ℝ)) hCr0)] using (hErr n _ hv1).2.2
    have hPaid:Cr*K*epsilon q L n≤d:=(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hwidth)
      (mul_nonneg hCr0 hK)).trans (hEarly n)
    have hG:=mul_le_mul_of_nonneg_left (hGrow v hvS (hv.2.trans (hs.2.trans (min_le_left _ _)))) hCr0
    linarith only [(hR v hvS).2,hE,hPaid,hG]
  have hI:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=s) (f:=fun v=>a v-lambda) (C:=2*d)
    (fun v hv=>by rw [uIoc_of_le hs.1] at hv;exact hbd v ⟨hv.1.le,hv.2⟩)
  simp only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hs.1] at hI
  have hdb:d*(4*(1+b))=ε:=div_mul_cancel₀ _ (by positivity)
  have hsbd:=mul_le_mul_of_nonneg_left (hs.2.trans (min_le_left _ _)) hd.le
  linarith only [hI,hsbd,hdb,hd,mul_nonneg hd.le hb]


theorem eventually_early {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (P:ℝ)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) {b ε:ℝ} (hb:0≤b) (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H te ts ψ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {w:VortexState},
      Regime C B r h H → Prepared h P w ψ → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      positive q L N n H C.hStar C.Rout (tags h)=some ts →
      let S:=(ts-te)/tau q L n
      let a:=nativeRate h n te
      b<S ∧ ContinuousOn a (Icc (0:ℝ) S) ∧ (∀s∈Icc (0:ℝ) S,lambda/2≤a s) ∧
      ∀s∈Icc (0:ℝ) (min b S),|∫v in 0..s,a v-lambda|<ε := by
  filter_upwards [eventually_early_of_origin h3 hr B hB hU hδ hb hε,BootstrapSectionChartOrigin.eventually_prepared h3 P] with L hgen hinit
  intro H te ts ψ N n hq h w hg hp hn
  exact hgen hg (hinit hp hn) hn

end EulerLean.Patch.BootstrapEarlySectionRate

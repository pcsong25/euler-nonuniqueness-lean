import EulerLean.Patch.BootstrapSectionDelayResidual
import EulerLean.Vortex.ClosedSectionDelayPath

/-! On the original receiver and quiet chart, the integrated effective
rate differs from the increment of the delay primitive by an error tending
to zero uniformly in the cutoff, index and both subinterval endpoints. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSectionDelayIntegral
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1 BootstrapSectionDelayResidual
open SourceSectionDelayPrimitive BootstrapChartMaterial
open private budget_eventually_small from EulerLean.Patch.OriginalReceiverDelayIntegral
open scoped Topology

theorem agrees {q L:ℝ} {N n:ℕ} {hq:1<q} (h:Pair q L N hq) (h3:3≤q) (mode:Fin 2) {t:ℝ}
    (ht:t∈Icc (0:ℝ) 1) : ActualReceiverShapeBounds.state q L n (canonicalTags h mode) t=
      ActualReceiverShapeBounds.state q L n (tags h mode) t := by
  unfold ActualReceiverShapeBounds.state action unstable stable
  rw [canonical_axes h h3 mode n ht]

theorem on_schedule_of_origin {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C) (D:ℝ)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H T:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
      {B:BootstrapRegimeComparison.Constants},Regime C B r h H → BootstrapSectionChartOrigin.AtOrigin h n →
      0<T → T≤H → n<N → (∀t∈Icc (0:ℝ) T,inStage q L N n H C.hStar C.Rout (tags h) 1 .chart t) →
      let S:=T/tau q L n
      let U:=fun s=>(shape h 1 n s).2.1
      S≤D*(1+ell q L n) → ContinuousOn (nativeRate h n 0) (Icc (0:ℝ) S) ∧
        (∀s∈Icc (0:ℝ) S,|U s|≤1/16) ∧ ∀a∈Icc (0:ℝ) S,∀b∈Icc a S,
        |(∫s in a..b,nativeRate h n 0 s-lambda)-(Q (U b)-Q (U a))|<ε := by
  obtain ⟨Ct,hCt,hFTC⟩:=ClosedSectionDelayPath.exists_bound
  let C₁:=2*C.CA
  let C₂:=|2*C.CV|+|HierarchySourceStableBoundC1.stableConstant (2*C.Crot)|
  have hc₂:0≤C₂:=add_nonneg (abs_nonneg _) (abs_nonneg _)
  filter_upwards [BootstrapSectionDelayResidual.on_chart_of_origin h3 hr hU hδ,
    budget_eventually_small h3 (half_pos hε) (zero_lt_one.trans_le hCt) C₁ C₂ C.BRef D] with L hpaths hpaid
  intro H T N n hq h B hg hp hT hTH hn hc
  dsimp only
  intro hSchedule
  let τ:=tau q L n
  let S:=T/τ
  let p:=shape h 1 n
  let p₀:=shape h 0 n
  let U:=fun s=>(p s).2.1
  let z:=fun s=>deriv U s-coordinateRate (p s)*U s
  let cost:=fun s=>|(p s).1-1|+|(p s).2.2|+|z s|+|(p₀ s).2.1|
  let width:=ReferenceBox.width q L n
  let F:=(|C₁| *S+2*|C₂|+|C.BRef|)*width
  have hτ:=tau_pos q L n
  have hS:0≤S:=div_nonneg hT.le hτ.le
  have hw:0≤width:=by dsimp only [width,ReferenceBox.width];positivity [h_pos L]
  obtain ⟨hpC,hbox,hUac,hres⟩:=hpaths hg hp hT hTH hn 1 hc
  obtain ⟨h₀C,hbox₀,_,_⟩:=hpaths hg hp hT hTH hn 0 (fun _ _=>Or.inl rfl)
  have hi:=hFTC hS p p₀ hpC h₀C (fun s hs=>⟨hbox s hs,hbox₀ s hs⟩) hUac
  have hrate:ContinuousOn (nativeRate h n 0) (Icc (0:ℝ) S):=by
    simpa only [Function.uncurry] using! SourceSaddleRateDifference.continuousOn_effectiveRate.comp (hpC.prodMk h₀C)
      (fun s hs=>⟨hbox s hs,hbox₀ s hs⟩)
  refine ⟨hrate,fun s hs=>abs_le.mpr ⟨by linarith only [(hbox s hs).2.1.1],(hbox s hs).2.1.2⟩,?_⟩
  have hcost:∀ᵐs∂(volume:Measure ℝ).restrict (Icc 0 S),cost s≤F:=by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    let t:=time 0 τ s
    have ht:t∈Icc (0:ℝ) T:=by
      simp only [t,time,zero_add]
      exact ⟨mul_nonneg hτ.le hs.1.le,by simpa only [mul_comm] using (le_div_iff₀ hτ).mp hs.2.le⟩
    have htH:t∈Icc (0:ℝ) H:=⟨ht.1,ht.2.trans hTH⟩
    have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,htH.2.trans hg.2.2.choose_spec.2.1.1.2⟩
    have he (mode:Fin 2):shape h mode n s=ActualReceiverShapeBounds.state q L n (tags h mode) t:=agrees h h3 mode ht1
    have htr:=(hg.2.2.choose_spec.2.1.2.2 1 n hn.le t htH).2.2.2.2.1 (hc t ht)
    have hqu:=((hg.2.2.choose_spec.2.1.2.2 0 n hn.le t htH).2.2.2.2.1 (Or.inl rfl)).2.2.2.2.1 rfl
    have hCA:=hr.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hA:|action q L n (tags h 1) t-1|≤C₁*S*width:=by
      have hcoeff:0≤2*C.CA*(Scales.h L^beta q+(eta q L n)^2/τ):=by positivity [h_pos L]
      apply (htr.2.2.1.trans (mul_le_mul_of_nonneg_left ht.2 hcoeff)).trans_eq
      dsimp only [C₁,S,width,ReferenceBox.width,τ];field_simp [hτ.ne']
    have hV:=htr.2.1
    have hR:=hres s hs
    change |z s|≤|HierarchySourceStableBoundC1.stableConstant (2*C.Crot)| *width at hR
    dsimp only [cost,p,p₀]
    rw [he 1,he 0]
    change |action q L n (tags h 1) t-1|+|stable q L n (tags h 1) t|+|z s|+|unstable q L n (tags h 0) t|≤F
    have hav:=mul_le_mul_of_nonneg_right (le_abs_self (2*C.CV)) hw
    have hcr:=mul_le_mul_of_nonneg_right (le_abs_self C.BRef) hw
    dsimp only [F];rw [abs_of_nonneg hc₂,abs_of_nonneg (by dsimp only [C₁];positivity:0≤C₁)]
    dsimp only [C₂,width,ReferenceBox.width] at *
    nlinarith only [hA,hV,hR,hqu,hav,hcr,mul_nonneg (abs_nonneg (2*C.CV)) hw,
      mul_nonneg (abs_nonneg (HierarchySourceStableBoundC1.stableConstant (2*C.Crot))) hw]
  intro a ha b hb
  have hsub:uIcc a b⊆uIcc (0:ℝ) S:=by simpa only [uIcc_of_le hb.1,uIcc_of_le hS] using Icc_subset_Icc ha.1 hb.2
  have hI:=intervalIntegral.integral_mono_ae_restrict hb.1 (hi.2.1.mono_set hsub) (intervalIntegrable_const (c:=F))
    (hcost.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc ha.1 hb.2) le_rfl)))
  have hle:|_ - (Q (U b)-Q (U a))|≤Ct*F*(b-a):=
    (hi.2.2.2 a ha b hb).trans ((mul_le_mul_of_nonneg_left hI (zero_le_one.trans hCt)).trans_eq
      (by rw [intervalIntegral.integral_const,smul_eq_mul];ring))
  exact hle.trans_lt ((hpaid n S hS hSchedule a b ha.1 hb.1 hb.2).trans_lt (half_lt_self hε))


theorem on_schedule {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C) (P D:ℝ)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H T ψ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
      {B:BootstrapRegimeComparison.Constants} {w:VortexState},Regime C B r h H → Prepared h P w ψ →
      0<T → T≤H → n<N → (∀t∈Icc (0:ℝ) T,inStage q L N n H C.hStar C.Rout (tags h) 1 .chart t) →
      let S:=T/tau q L n
      let U:=fun s=>(shape h 1 n s).2.1
      S≤D*(1+ell q L n) → ContinuousOn (nativeRate h n 0) (Icc (0:ℝ) S) ∧
        (∀s∈Icc (0:ℝ) S,|U s|≤1/16) ∧ ∀a∈Icc (0:ℝ) S,∀b∈Icc a S,
        |(∫s in a..b,nativeRate h n 0 s-lambda)-(Q (U b)-Q (U a))|<ε := by
  filter_upwards [on_schedule_of_origin h3 hr D hU hδ hε,BootstrapSectionChartOrigin.eventually_prepared h3 P] with L hgen hinit
  intro H T ψ N n hq h B w hg hp hT hTH hn
  exact hgen hg (hinit hp hn) hT hTH hn

end EulerLean.Patch.BootstrapSectionDelayIntegral

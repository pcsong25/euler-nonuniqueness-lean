import EulerLean.Patch.BootstrapPrimitiveChartHistory
import EulerLean.Patch.OriginalReceiverAngularIntegral

/-! Uniform payment of the corrected phase integral over the full
physical-zero chart history, including the donor's earlier lifetime. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPrimitivePayment
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1 BootstrapPrimitiveChartHistory
open private squared_offset_clock_eq from EulerLean.Patch.HierarchySourceMidpointScaleC1

def majorant (q L T:ℝ) (C:Constants) (n:ℕ) : ℝ :=
  let τ:=tau q L n
  let S:=T/τ
  (|2*C.CV|+|2*C.CA| *S)*ReferenceBox.width q L n+
    (|(2*C.Cχ)^2| *Scales.h L^(3*beta q)*R L n^(9*alpha q)+Scales.h L^beta q)*τ+
    (4*(2*C.Crot)*(8192+256))*(eta q L n)^2

theorem pointwise {q L H T:ℝ} {N n:ℕ} {hq:1<q} {C:Constants} {r:Reference}
    {B:BootstrapRegimeComparison.Constants} {h:Pair q L N hq} (hg:Regime C B r h H)
    (hTH:T≤H) (hn:n≤N) (mode:Fin 2)
    (hc:∀t∈Icc (0:ℝ) T,inStage q L N n H C.hStar C.Rout (tags h) mode .chart t)
    {s:ℝ} (hs:s∈Icc (0:ℝ) (T/tau q L n)) : price h mode C n s≤majorant q L T C n := by
  let τ:=tau q L n
  let t:=time 0 τ s
  have hτ:0<τ:=tau_pos q L n
  have ht:t∈Icc (0:ℝ) T:=by
    simp only [t,time,zero_add]
    exact ⟨mul_nonneg hτ.le hs.1,by simpa only [mul_comm] using (le_div_iff₀ hτ).mp hs.2⟩
  have hTH':t∈Icc (0:ℝ) H:=⟨ht.1,ht.2.trans hTH⟩
  have hrow:=(hg.2.2.choose_spec.2.1.2.2 mode n hn t hTH').2.2.2.2.1 (hc t ht)
  have hxy:axesPath h mode n s=axes q L n (tags h mode) t:=
    BootstrapChartMaterial.canonical_axes h hg.1 mode n ⟨ht.1,hTH'.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have hA:0<C.CA:=hg.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hV:0<C.CV:=hg.2.1.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hAP:0≤2*C.CA*((Scales.h L)^beta q+(eta q L n)^2/τ):=by positivity [h_pos L]
  have hact:=hrow.2.2.1.trans (mul_le_mul_of_nonneg_left ht.2 hAP)
  have hAV:|action q L n (tags h mode) t-1|+|stable q L n (tags h mode) t|≤
      (|2*C.CV|+|2*C.CA| *(T/τ))*ReferenceBox.width q L n:=by
    rw [abs_of_nonneg (show 0≤2*C.CV by positivity),abs_of_nonneg (show 0≤2*C.CA by positivity)]
    refine (add_le_add hact hrow.2.1).trans_eq ?_
    dsimp only [ReferenceBox.width,τ]
    field_simp [(tau_pos q L n).ne']
    ring
  have hoff:‖offset q L n (tags h mode) t‖^2≤
      |(2*C.Cχ)^2| *(Scales.h L)^(3*beta q)*(R L n)^(9*alpha q)*τ:=by
    have hscale:((Scales.h L)^(beta q+1)*R L n^(5*alpha q))^2=
        ((Scales.h L)^(3*beta q)*R L n^(9*alpha q))*τ:=
      (div_eq_iff hτ.ne').mp (squared_offset_clock_eq q L n)
    have he:=pow_le_pow_left₀ (norm_nonneg _) hrow.2.2.2.1 2
    refine he.trans_eq ?_
    rw [mul_assoc (2*C.Cχ),mul_pow,hscale,abs_of_nonneg (sq_nonneg _)]
    ring
  dsimp only [price,majorant]
  rw [hxy,←hrow.1.2.2.1]
  change |action q L n (tags h mode) t-1|+|stable q L n (tags h mode) t|+‖offset q L n (tags h mode) t‖^2+
    τ*Scales.h L^beta q+_≤_
  linarith only [hAV,hoff,mul_comm τ (Scales.h L^beta q)]

theorem on_schedule {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (D:ℝ) {ε:ℝ} (hε:0<ε) :
    ∃A>(0:ℝ),∀ᶠ L:ℝ in atTop,∀{H T:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
      {B:BootstrapRegimeComparison.Constants},Regime C B r h H → 0<T → T≤H → n≤N → ∀mode:Fin 2,
      (∀t∈Icc (0:ℝ) T,inStage q L N n H C.hStar C.Rout (tags h) mode .chart t) →
      T/tau q L n≤D*(1+ell q L n) → ∃θ,Data h mode C n T A θ ∧ ∀s∈Icc (0:ℝ) (T/tau q L n),
        let R:=fun v=>θ v+v-PhasePrimitive.P (unstablePath h mode n v)
        (∫v in 0..s,|deriv R v|)<ε ∧ |R s-R 0|<ε := by
  obtain ⟨A,hA,hpath⟩:=on_chart h3 hr hU hδ
  refine ⟨A,hA,?_⟩
  filter_upwards [hpath,OriginalReceiverAngularIntegral.angular_price_small_uniform h3 (half_pos hε) hA
    (2*C.CA) (2*C.CV) ((2*C.Cχ)^2) (4*(2*C.Crot)*(8192+256)) D] with L hp hpay
  intro H T N n hq h B hg hT hTH hn mode hchart hsched
  obtain ⟨θ,hθ⟩:=hp hg hT hTH hn mode hchart
  refine ⟨θ,hθ,?_⟩
  intro s hs
  let p:=price h mode C n
  let M:=majorant q L T C n
  let S:=T/tau q L n
  have hS:0<S:=div_pos hT (tau_pos q L n)
  have hM:0≤M:=by
    dsimp only [M,majorant,ReferenceBox.width]
    have hrot:0<C.Crot:=hr.1.2.2.2.2.2.2.2.2.1
    positivity [tau_pos q L n,h_pos L,R_pos L n]
  obtain ⟨_,_,_,_,_,_,_,hcost,_,hFTC⟩:=hθ
  have hi:IntervalIntegrable p volume 0 s:=hcost.mono_set (by
    rw [uIcc_of_le hs.1,uIcc_of_le hS.le]
    exact Icc_subset_Icc le_rfl hs.2)
  have hmono:=intervalIntegral.integral_mono_on hs.1 hi (intervalIntegrable_const (c:=M))
    (fun v hv=>pointwise hg hTH hn mode hchart ⟨hv.1,hv.2.trans hs.2⟩)
  have hint:(∫v in 0..s,p v)≤M*S:=by
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm M] using
      hmono.trans (show (∫_ : ℝ in 0..s,M)≤S*M by
        rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
        exact mul_le_mul_of_nonneg_right hs.2 hM)
  have hpaid:A*M*S≤ε/2:=hpay n T hT (hTH.trans hg.2.2.choose_spec.2.1.1.2) hsched
  have hfinal:A*(∫v in 0..s,p v)<ε:=(mul_le_mul_of_nonneg_left hint hA.le).trans_lt
    (by rw [←mul_assoc];exact hpaid.trans_lt (half_lt_self hε))
  exact ⟨(hFTC s hs).1.trans_lt hfinal,(hFTC s hs).2.trans_lt hfinal⟩

end EulerLean.Patch.BootstrapPrimitivePayment

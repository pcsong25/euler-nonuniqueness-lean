import EulerLean.Patch.BootstrapEarlySectionRate
import EulerLean.Patch.BootstrapMeasuredReceiverSystem

/-! Early effective rate on each active chart prefix, including intervals
which terminate before a positive section exists. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapGrowthRatePrefix
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapPositiveSection
open BootstrapReceiverEquation HierarchySourceCurrentWeightedDefectC1 CurrentWeightedDifferenceIntegral
open SourceNormalizationJetsC1 SourceSaddleRateDifference SelectedTriggeredLevelErrorSmallHelper
open private undo_weight from EulerLean.Patch.BootstrapEarlySectionRate
open private fixed_price_small from EulerLean.Patch.OriginalReceiverUniformAmplitude

private theorem shape_bound {q L H t:ℝ} {N n:ℕ} {hq:1<q} {C:Constants}
    {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}
    (hg:Regime C B r h H) (ht:t∈Icc (0:ℝ) H) (hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart t) :
    |action q L n (tags h 1) t-1|≤error q L C n t ∧ |stable q L n (tags h 1) t|≤error q L C n t ∧
      |unstable q L n (tags h 0) t|≤error q L C n t := by
  have hn:=(hc.resolve_left (by decide)).1
  obtain ⟨_,hv,_,_,geom,_⟩:=hg
  obtain ⟨_,hV,hA,_,_⟩:=(geom.2.2 1 n hn.le t ht).2.2.2.2.1 hc
  have hQ:=((geom.2.2 0 n hn.le t ht).2.2.2.2.1 (Or.inl rfl)).2.2.2.2.1 rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hCV,hCA,hCχ,_,hB,_,_,_⟩:=hv.1
  simp only [error,stateError,abs_of_pos hB,abs_of_pos (mul_pos (by norm_num:0<(2:ℝ)) hCV),
    abs_of_pos (mul_pos (by norm_num:0<(2:ℝ)) hCA),abs_of_pos (mul_pos (by norm_num:0<(2:ℝ)) hCχ)]
  exact ⟨hA.trans (le_max_left _ _),hV.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    hQ.trans ((le_max_left _ _).trans (le_max_right _ _))⟩

theorem eventually_early {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (hK:16≤C.Kout)
    (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) {b ε:ℝ} (hb:0≤b) (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H te S:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq},
      Regime C B r h H → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
      let T:=time te (tau q L n) S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      let a:=nativeRate h n te
      ContinuousOn a (Icc (0:ℝ) S) ∧ (∀s∈Icc (0:ℝ) S,lambda/2≤a s) ∧
        ∀s∈Icc (0:ℝ) (min b S),|∫v in 0..s,a v-lambda|<ε := by
  obtain ⟨Cr,hCr,M,hM,hbox⟩:=StoppedReceiverEffectiveRate.on_box
  let U:=2*B.Cw
  have hU:0≤U:=mul_nonneg (by norm_num) (hB.1.trans hB.2.1).le
  let K:=U*Real.exp (M*b)
  have hK0:0≤K:=mul_nonneg hU (Real.exp_pos _).le
  have hCr0:=zero_le_one.trans hCr
  let d:=ε/(4*(1+b))
  have hd:0<d:=div_pos hε (by positivity)
  filter_upwards [eventually_scale_admissible h3,BootstrapComparisonRateFloor.eventually_rates h3 C hr.1 hu hδ,
    eventually_error h3 C (4*Cr) hd,fixed_price_small h3 (mul_nonneg hCr0 hK0) hd] with L hl floor herr hearly
  intro H te S N n hq h hg hn hd' hS
  dsimp only
  intro hend hc
  let τ:=tau q L n
  let a:=nativeRate h n te
  let t:=time te τ
  let T:=t S
  obtain ⟨Φ,_,hAt⟩:=hg.2.2.choose_spec.2.2.2 n hn
  have hte:=(BootstrapOutgoingPairGeometry.entry_mem hg hn hd').1
  have ht (z:ℝ) (hz:z∈Icc (0:ℝ) S):t z∈Icc (0:ℝ) H:=⟨add_nonneg hte (mul_nonneg (tau_pos q L n).le hz.1),
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.2 (tau_pos q L n).le)).trans hend⟩
  have hchart (z:ℝ) (hz:z∈Icc (0:ℝ) S):inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (t z):=
    BootstrapCoarserCharts.charts_on_prefix hc le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.2 (tau_pos q L n).le)) 1
  have hinit:=hAt te T (ht S ⟨hS,le_rfl⟩) ⟨hn,hd',le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le hS),hc⟩
  have hcont:ContinuousOn a (Icc (0:ℝ) S):=(BootstrapReceiverEquation.on_prefix hg hl.1 hl.2 hK hu hδ hte hS hend hc hinit.1 0).2.1
  have hrates (z:ℝ) (hz:z∈Icc (0:ℝ) S):a z≤M ∧ |a z-lambda|≤Cr*(4*error q L C n (t z)+|physical h n te z|):=by
    let p:=fun m=>ActualReceiverShapeBounds.state q L n (canonicalTags h m) (t z)
    have hnrm:t z∈Icc (0:ℝ) 1:=⟨(ht z hz).1,(ht z hz).2.trans hg.2.2.choose_spec.2.1.1.2⟩
    have hb' (m:Fin 2):p m∈smallSaddleBox:=by
      apply OriginalReceiverStoppedCharts.state_mem
      rw [canonical_axes h h3 m n hnrm]
      exact source_box_of_chart hu hδ ((hg.2.2.choose_spec.2.1.2.2 m n hn.le _ (ht z hz)).2.2.2.2.1
        (BootstrapCoarserCharts.charts_on_prefix (hchart z hz) le_rfl le_rfl m)).1
    have row:=hbox (p 1) (hb' 1) (p 0) (hb' 0)
    refine ⟨row.1,row.2.2.trans (mul_le_mul_of_nonneg_left ?_ hCr0)⟩
    dsimp only [p]
    rw [BootstrapSectionDelayIntegral.agrees (n:=n) h h3 1 hnrm,BootstrapSectionDelayIntegral.agrees (n:=n) h h3 0 hnrm]
    obtain ⟨hA,hV,hQ⟩:=shape_bound hg (ht z hz) (hchart z hz)
    unfold ActualReceiverShapeBounds.state physical MaterialCombinedGeometricStop.physicalDifference
    change _≤4*error q L C n (t z)+|unstable q L n (tags h 1) (t z)-unstable q L n (tags h 0) (t z)|
    linarith only [hA,hV,hQ]
  have hupper:=BootstrapWeightedChartDifference.upper hg (L_pos_of_log_eight_le hl.1) hu hδ hn hd' hS hend hc
  have hwidth:0≤ReferenceBox.width q L n:=by unfold ReferenceBox.width;positivity [tau_pos q L n,h_pos L]
  have heps:0≤epsilon q L n:=(epsilon_pos (L_pos_of_log_eight_le hl.1) q n).le
  have hgrowth (v:ℝ) (hv:v∈Icc (0:ℝ) S) (hv1:v≤b):|physical h n te v|≤K*epsilon q L n:=
    (undo_weight hv hv1 hM.le (mul_nonneg hU heps) hcont (fun z hz=>(hrates z hz).1) (hupper v hv)).trans_eq
      (by dsimp only [K];ring)
  refine ⟨hcont,fun z hz=>(floor hg (ht z hz) (hchart z hz)).1,?_⟩
  intro s hs
  have hbd (v:ℝ) (hv:v∈Icc (0:ℝ) s):|a v-lambda|≤2*d:=by
    have hvS:v∈Icc (0:ℝ) S:=⟨hv.1,hv.2.trans (hs.2.trans (min_le_right _ _))⟩
    have hnrm:t v∈Icc (0:ℝ) 1:=⟨(ht v hvS).1,(ht v hvS).2.trans hg.2.2.choose_spec.2.1.1.2⟩
    have hE:4*Cr*error q L C n (t v)<d:=by
      simpa only [abs_of_nonneg (mul_nonneg (by norm_num:0≤(4:ℝ)) hCr0)] using (herr n _ hnrm).2.2
    have hPaid:Cr*K*epsilon q L n≤d:=(mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hwidth) (mul_nonneg hCr0 hK0)).trans (hearly n)
    have hX:=mul_le_mul_of_nonneg_left (hgrowth v hvS (hv.2.trans (hs.2.trans (min_le_left _ _)))) hCr0
    linarith only [(hrates v hvS).2,hE,hPaid,hX]
  have hi:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=s) (f:=fun v=>a v-lambda) (C:=2*d)
    (fun v hv=>by rw [uIoc_of_le hs.1] at hv;exact hbd v ⟨hv.1.le,hv.2⟩)
  simp only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hs.1] at hi
  have hcst:d*(4*(1+b))=ε:=div_mul_cancel₀ _ (by positivity)
  have hsd:=mul_le_mul_of_nonneg_left (hs.2.trans (min_le_left _ _)) hd.le
  linarith only [hi,hsd,hcst,hd,mul_nonneg hd.le hb]

end EulerLean.Patch.BootstrapGrowthRatePrefix

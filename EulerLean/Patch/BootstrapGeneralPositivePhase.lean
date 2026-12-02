import EulerLean.Patch.BootstrapPrimitivePayment
import EulerLean.Patch.SourceShapePathRegularity
import EulerLean.Patch.BootstrapRetainedParameters

/-! The physical-zero primitive for any initial real chart angle. The
size of the initial unstable coordinate is the sole initial error in
the primitive, independently of the representative of the rotation. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapGeneralPositivePhase
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1 BootstrapPrimitiveChartHistory
open BootstrapPositiveSection
open private same_angle from EulerLean.Patch.BootstrapRetainedParameters
open private primitive_bound from EulerLean.Patch.OriginalMeasuredDirection

theorem on_section {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (P:ℝ)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H ts:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {u φ:ℝ},
      Regime C B r h H → |u|≤P*ReferenceBox.width q L n →
      axes q L n (tags h 1) 0=FullChartSmooth.inverseTuple ((1,u,0),(φ,0)) → n<N →
      positive q L N n H C.hStar C.Rout (tags h)=some ts →
      let S:=ts/tau q L n
      ∃A>0,∃θ:ℝ→ℝ,Data h 1 C n ts A θ ∧ Circle.exp (θ 0)=Circle.exp φ ∧
        (∀p:ℕ→Circle,Matched C r h H p → Circle.exp (θ S)=p n) ∧
        |θ S-(θ 0-S+PhasePrimitive.P C.hStar)|<ε := by
  obtain ⟨Cp,hCp,hLip,hPabs⟩:=primitive_bound
  have hε':0<ε/4:=by positivity
  obtain ⟨A,hA,hpath⟩:=BootstrapPrimitivePayment.on_schedule h3 hr hU hδ (1+B.Csched) hε'
  have hHW:=hr.1.2.2.1
  have hcw:=hB.1.trans hB.2.1
  filter_upwards [hpath,BootstrapCrossingIntegral.eventually_age h3 C B hr.1 hB,
    BootstrapPositiveStart.eventually_strict h3 C B hHW hcw hU hδ,
    BootstrapPositiveSection.eventually_error h3 C Cp hε',eventually_ge_atTop (Real.log 8),
    ReferenceBox.eventually_all_small h3 (abs_nonneg P) (by norm_num:(0:ℝ)<1/16),
    ReferenceBox.eventually_all_small h3 (mul_nonneg hCp.le (abs_nonneg P)) hε'] with L
      hpath hage hstrict herr hL hbw hbp
  intro H ts N n hq h u φ hg hu hinit hn hit
  let τ:=tau q L n
  let S:=ts/τ
  let γ:=axes q L n (tags h 1)
  have hτ:0<τ:=tau_pos q L n
  obtain ⟨te,hte,hout,hts,_,_,_⟩:=donor hg hn hit
  have hts0:0<ts:=hte.1.trans_lt (hstrict hg hn hout hit)
  have ht1:ts∈Icc (0:ℝ) 1:=⟨hts0.le,hts.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have hS:0≤S:=div_nonneg hts0.le hτ.le
  have hSchedule:S≤(1+B.Csched)*(1+ell q L n):=
    (hage hg hn hout hit).2.2.trans (by nlinarith only [ell_nonneg h3 hL n])
  obtain ⟨θ,hθ,hsmall⟩:=hpath hg hts0 hts.2 hn.le 1 (fun _ ht=>chart_before hn hit ht.2) hSchedule
  have hγ0:axesPath h 1 n 0=γ 0:=by
    simpa only [axesPath,time,mul_zero,zero_add] using BootstrapChartMaterial.canonical_axes h h3 1 n (by simp:0∈Icc (0:ℝ) 1)
  have hγS:axesPath h 1 n S=γ ts:=by
    simpa only [axesPath,S,τ,time,zero_add,mul_div_cancel₀ _ (tau_pos q L n).ne'] using
      BootstrapChartMaterial.canonical_axes h h3 1 n ht1
  have hwidth:0≤ReferenceBox.width q L n:=by unfold ReferenceBox.width;positivity [tau_pos q L n,h_pos L]
  have huB:=hu.trans (mul_le_mul_of_nonneg_right (le_abs_self P) hwidth)
  have huSmall:|u|≤1/16:=huB.trans (hbw.2 n).le
  let p₀:FullChartSmooth.Parameters:=((1,u,0),(φ,0))
  have hbox:p₀.1∈smallSaddleBox:=by
    refine ⟨by norm_num,?_,by norm_num⟩
    simpa only [mem_Icc,neg_div] using abs_le.mp huSmall
  obtain ⟨hA₀,hUinit,hV₀⟩:=SourceShapePathRegularity.coordinates_eq p₀ hbox hinit
  have hu₀:unstablePath h 1 n 0=u:=by
    unfold unstablePath
    rw [hγ0]
    exact hUinit
  have hθ₀:Circle.exp (θ 0)=Circle.exp φ:=by
    have he:=congrArg Prod.fst (hθ.2.2.2.1 0 ⟨le_rfl,hS⟩)
    change (axesPath h 1 n 0).1=Reconstruction.fromSaddle _ (unstablePath h 1 n 0) _ (θ 0) at he
    rw [hγ0,hu₀] at he
    change Intrinsic.A (γ 0).1.1 (γ 0).1.2=1 at hA₀
    change ActualSaddle.V (γ 0).1.1 (γ 0).1.2=0 at hV₀
    rw [hA₀,hV₀] at he
    exact same_angle zero_lt_one (he.symm.trans (congrArg Prod.fst hinit))
  have hU₀:|PhasePrimitive.P (unstablePath h 1 n 0)|<ε/4:=by
    rw [hu₀]
    have hh:=hPabs u (by simpa only [mem_Icc,neg_div] using abs_le.mp huSmall)
    exact (hh.trans (mul_le_mul_of_nonneg_left huB hCp.le)).trans_lt (by rw [←mul_assoc];exact hbp.2 n)
  have hchart:=((hg.2.2.choose_spec.2.1.2.2 1 n hn.le ts ⟨hts0.le,hts.2⟩).2.2.2.2.1
    (chart_before hn hit le_rfl)).1
  have hUs:unstablePath h 1 n S=unstable q L n (tags h 1) ts:=by
    unfold unstablePath;rw [hγS];exact hchart.2.1.symm
  have hUB:|unstablePath h 1 n S|≤1/16:=by unfold unstablePath;rw [hγS];exact hchart.2.2.2.1.trans hU
  have hHstar:C.hStar∈Icc (-(1:ℝ)/16) (1/16):=by constructor <;> linarith only [hHW,hU]
  have hUe:|PhasePrimitive.P (unstablePath h 1 n S)-PhasePrimitive.P C.hStar|<ε/4:=by
    have hh:=hLip _ (by simpa only [mem_Icc,neg_div] using abs_le.mp hUB) _ hHstar
    have hx:=exit_unstable hg hn hit
    rw [←hUs] at hx
    have hpay:=(herr n ts ht1).2.2
    rw [abs_of_pos hCp] at hpay
    exact (hh.trans (mul_le_mul_of_nonneg_left hx hCp.le)).trans_lt hpay
  have hrecon:=hθ.2.2.2.1 S ⟨hS,le_rfl⟩
  refine ⟨A,hA,θ,hθ,hθ₀,?_,?_⟩
  · intro p hm
    obtain ⟨a,ha,he⟩:=hm.2.1 n hn ts hit
    have hApos:0<Intrinsic.A (γ ts).1.1 (γ ts).1.2:=by
      linarith only [(abs_le.mp hchart.2.2.2.2.2.1).1,hδ]
    have eqS:(γ ts).1=Reconstruction.fromSaddle (Intrinsic.A (γ ts).1.1 (γ ts).1.2)
        (ActualSaddle.U (γ ts).1.1 (γ ts).1.2) (ActualSaddle.V (γ ts).1.1 (γ ts).1.2) (θ S):=by
      unfold unstablePath at hrecon
      rw [hγS] at hrecon
      exact congrArg Prod.fst hrecon
    exact (same_angle hApos (eqS.symm.trans ha)).trans he.symm
  · have hphase:=(hsmall S ⟨hS,le_rfl⟩).2
    change |(θ S+S-PhasePrimitive.P (unstablePath h 1 n S))-(θ 0+0-PhasePrimitive.P (unstablePath h 1 n 0))|<ε/4 at hphase
    rw [abs_lt] at hphase hU₀ hUe ⊢
    constructor <;> linarith only [hphase.1,hphase.2,hU₀.1,hU₀.2,hUe.1,hUe.2,hε]

end EulerLean.Patch.BootstrapGeneralPositivePhase

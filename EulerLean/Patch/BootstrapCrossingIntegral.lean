import EulerLean.Patch.BootstrapPositiveSection
import EulerLean.Scales.BootstrapSectionIntegral

/-! The absolute stable/action integral at the actual positive section.
The action starts at physical zero, including the age before donor entry. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCrossingIntegral
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41 BootstrapPositiveSection
open HierarchySourceCurrentWeightedDefectC1 SourceNormalizationJetsC1

theorem on_section {q L H te ts : ℝ} {N n : ℕ} {hq : 1 < q} {C : Constants}
    {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}
    (hg : Regime C B r h H) (hn : n < N) (hit : positive q L N n H C.hStar C.Rout (tags h) = some ts)
    (hte : te ∈ Icc 0 ts) (hts : ts ≤ H) :
    let τ := tau q L n
    let S := (ts-te)/τ
    let f := fun s => |stable q L n (tags h 1) (time te τ s)| + |action q L n (tags h 1) (time te τ s)-1|
    IntervalIntegrable f volume 0 S ∧
      (∫ s in 0..S, f s) ≤ (2*C.CV+2*C.CA*(ts/τ))*ReferenceBox.width q L n*S := by
  obtain ⟨h3,hv,_,_,geom,_⟩ := hg
  let τ := tau q L n
  let S := (ts-te)/τ
  let w := ReferenceBox.width q L n
  let f := fun s => |stable q L n (tags h 1) (time te τ s)| + |action q L n (tags h 1) (time te τ s)-1|
  have hτ : 0 < τ := tau_pos q L n
  have hS : 0 ≤ S := div_nonneg (sub_nonneg.mpr hte.2) hτ.le
  have htime (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : time te τ s ∈ Icc 0 ts := by
    refine ⟨add_nonneg hte.1 (mul_nonneg hτ.le hs.1),?_⟩
    have he := (le_div_iff₀ hτ).mp hs.2
    change te+τ*s ≤ ts
    linarith only [he,mul_comm s τ]
  have hm : MapsTo (time te τ) (Icc 0 S) (Icc 0 1) :=
    fun s hs => ⟨(htime s hs).1,(htime s hs).2.trans (hts.trans geom.1.2)⟩
  have htimeC : Continuous (time te τ) := by unfold time; fun_prop
  have hc := (BootstrapFiniteSections.axes_continuous h h3 1 n).comp htimeC.continuousOn hm
  have hA : ContinuousOn (fun s => action q L n (tags h 1) (time te τ s)) (Icc 0 S) :=
    (Complex.continuous_normSq.comp_continuousOn hc.fst.fst).sub (Complex.continuous_normSq.comp_continuousOn hc.fst.snd)
  have hV : ContinuousOn (fun s => stable q L n (tags h 1) (time te τ s)) (Icc 0 S) :=
    ContinuousUnstableObservable.continuous_value.comp_continuousOn (hc.fst.fst.prodMk hc.fst.snd.neg)
  have hInt : IntervalIntegrable f volume 0 S := (hV.abs.add ((hA.sub continuousOn_const).abs)).intervalIntegrable_of_Icc hS
  have ha : 0 ≤ 2*C.CA*((Scales.h L)^beta q+(eta q L n)^2/τ) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hCA,_⟩ := hv.1
    positivity [Scales.h_pos L]
  have hbound (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : f s ≤ (2*C.CV+2*C.CA*(ts/τ))*w := by
    have ht := htime s hs
    have hrow := (geom.2.2 1 n hn.le _ ⟨ht.1,ht.2.trans hts⟩).2.2.2.2.1 (chart_before hn hit ht.2)
    have hact := hrow.2.2.1.trans (mul_le_mul_of_nonneg_left ht.2 ha)
    apply (add_le_add hrow.2.1 hact).trans_eq
    dsimp only [w,ReferenceBox.width]
    change _ = (2*C.CV+2*C.CA*(ts/τ))*(τ*Scales.h L^beta q+(eta q L n)^2)
    dsimp only [τ]
    field_simp [ne_of_gt (tau_pos q L n)]
  have hi := intervalIntegral.integral_mono_on hS hInt
    (intervalIntegrable_const (c:=(2*C.CV+2*C.CA*(ts/τ))*w)) hbound
  exact ⟨hInt,by simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using hi⟩

theorem eventually_age {q : ℝ} (h3 : 3 ≤ q) (C : Constants) (B : BootstrapRegimeComparison.Constants)
    (hpos : C.positive) (hadm : B.admissible) :
    ∀ᶠ L : ℝ in atTop, ∀ {H te ts : ℝ} {N n : ℕ} {hq : 1 < q} {r : Reference} {h : Pair q L N hq},
      Regime C B r h H → n < N → outgoing q L N (n+1) H C.hStar C.Rout (tags h) = some te →
      positive q L N n H C.hStar C.Rout (tags h) = some ts →
      let τ := tau q L n
      let S := (ts-te)/τ
      0 ≤ S ∧ S ≤ ts/τ ∧ ts/τ ≤ 1+B.Csched*(1+ell q L n) := by
  obtain ⟨_,_,_,_,_,_,_,hT,_⟩ := hpos
  have hC := hadm.2.2.2.2.2.2.2.2.2.1
  filter_upwards [BootstrapChartClock.eventually_preentry_clock h3 C B (add_nonneg hC.le hT.le) zero_lt_one]
    with L hpre
  intro H te ts N n hq r h hg hn hout hit
  obtain ⟨t,ht,he,hs,_,_,hbudget⟩ := donor hg hn hit
  have heq := Option.some.inj (he.symm.trans hout)
  subst t
  have hshort := hpre hg hn te ht (fun t he => (Option.some.inj (hout.symm.trans he)).le)
  have hτ := tau_pos q L n
  have hS := div_nonneg (sub_nonneg.mpr hs.1) hτ.le
  have hSH : (ts-te)/tau q L n ≤ ts/tau q L n := (div_le_div_iff_of_pos_right hτ).mpr (sub_le_self _ ht.1)
  have hH : ts/tau q L n ≤ 1+B.Csched*(1+ell q L n) := by
    rw [sub_div] at hbudget
    linarith only [hshort,hbudget]
  exact ⟨hS,hSH,hH⟩

end EulerLean.Patch.BootstrapCrossingIntegral

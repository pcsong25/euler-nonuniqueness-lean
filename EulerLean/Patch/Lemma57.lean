import EulerLean.Patch.BootstrapCrossingIntegral
import EulerLean.Patch.BootstrapCrossingState

/-! Lemma 5.7, PDF pp. 59–60. The common error is an explicit function of
the hierarchy scale and level. The integral uses the donor clock and the
state bounds use the age of the original disks. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.Lemma57
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open HierarchySourceCurrentWeightedDefectC1 SourceNormalizationJetsC1 BootstrapPositiveSection
open scoped Topology

def allowance (q L : ℝ) (C : Constants) (B : BootstrapRegimeComparison.Constants) (n : ℕ) : ℝ :=
  let D := 1+B.Csched*(1+ell q L n)
  (2*C.CV+2*C.CA*D)*ReferenceBox.width q L n*D + 3*error q L C n 1

theorem allowance_small {q : ℝ} (h3 : 3 ≤ q) (C : Constants) (B : BootstrapRegimeComparison.Constants)
    (hpos : C.positive) (hadm : B.admissible) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, 0 ≤ allowance q L C B n ∧ allowance q L C B n < ε := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hCV,hCA,_⟩ := hpos
  have hC := hadm.2.2.2.2.2.2.2.2.2.1
  filter_upwards [BootstrapSectionIntegral.eventually_small h3 (by positivity : 0 ≤ 2*C.CV)
      (by positivity : 0 ≤ 2*C.CA) hC.le (show 0 < ε/4 by positivity),
    eventually_error h3 C 1 (show 0 < ε/8 by positivity),eventually_ge_atTop (Real.log 8)]
    with L hcost herr hL
  intro n
  let D := 1+B.Csched*(1+ell q L n)
  have hD : 0 ≤ D := by dsimp only [D]; positivity [ell_nonneg h3 hL n]
  have hw : 0 ≤ ReferenceBox.width q L n := by unfold ReferenceBox.width; positivity [h_pos L,tau_pos q L n]
  obtain ⟨he0,he,_⟩ := herr n 1 ⟨zero_le_one,le_rfl⟩
  have hp := hcost n D D hD le_rfl le_rfl
  change 0 ≤ (2*C.CV+2*C.CA*D)*ReferenceBox.width q L n*D+3*error q L C n 1 ∧ _
  exact ⟨by positivity,by change (2*C.CV+2*C.CA*D)*ReferenceBox.width q L n*D+3*error q L C n 1 < ε
                          linarith only [hp,he,hε]⟩

theorem sup_allowance_tendsto {q : ℝ} (h3 : 3 ≤ q) (C : Constants)
    (B : BootstrapRegimeComparison.Constants) (hpos : C.positive) (hadm : B.admissible) :
    Tendsto (fun L : ℝ => ⨆ n : ℕ, allowance q L C B n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [allowance_small h3 C B hpos hadm (show 0 < ε/2 by positivity)] with L hL
  have hb : BddAbove (range (allowance q L C B)) := ⟨ε/2,by rintro _ ⟨n,rfl⟩; exact (hL n).2.le⟩
  have h0 := (hL 0).1.trans (le_ciSup hb 0)
  have hupper := ciSup_le (fun n => (hL n).2.le)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
  linarith only [hupper,hε]

private theorem error_le_one {q L t : ℝ} (C : Constants) (n : ℕ) (ht : t ≤ 1) :
    error q L C n t ≤ error q L C n 1 := by
  unfold error SelectedTriggeredLevelErrorSmallHelper.stateError
  apply max_le_max_right
  exact mul_le_mul_of_nonneg_left ht (by positivity [h_pos L,tau_pos q L n])

/-- The integral and the supremum are on the very same physical stop.
The level error is independent of the cutoff, pair, entry angle and donor discrepancy. -/
theorem on_positive {q : ℝ} (h3 : 3 ≤ q) (C : Constants) (B : BootstrapRegimeComparison.Constants)
    (hpos : C.positive) (hadm : B.admissible) :
    ∀ᶠ L : ℝ in atTop, ∀ {H ts : ℝ} {N n : ℕ} {hq : 1 < q} {r : Reference} {h : Pair q L N hq},
      Regime C B r h H → n < N → positive q L N n H C.hStar C.Rout (tags h) = some ts →
      ∃ te ∈ Icc (0:ℝ) H, outgoing q L N (n+1) H C.hStar C.Rout (tags h) = some te ∧
        ts ∈ Icc te H ∧ MaterialCombinedGeometricStop.physicalDifference q L n (tags h) ts = C.hStar ∧
        (∀ t ∈ Ico te ts, MaterialCombinedGeometricStop.physicalDifference q L n (tags h) t ≠ C.hStar) ∧
        let τ := tau q L n
        let S := (ts-te)/τ
        let t := time te τ
        let μ := tags h 1
        let f := fun s => |stable q L n μ (t s)| + |action q L n μ (t s)-1|
        IntervalIntegrable f volume 0 S ∧
          (∫ s in 0..S, f s) + sSup ((fun s => f s + ‖offset q L n μ (t s)‖) '' Icc 0 S) ≤
            allowance q L C B n := by
  filter_upwards [BootstrapCrossingIntegral.eventually_age h3 C B hpos hadm] with L hage
  intro H ts N n hq r h hg hn hit
  obtain ⟨te,ht,he,hs,hD,hfirst,_⟩ := donor hg hn hit
  refine ⟨te,ht,he,hs,hD,hfirst,?_⟩
  let τ := tau q L n
  let S := (ts-te)/τ
  let D := 1+B.Csched*(1+ell q L n)
  let μ := tags h 1
  let f := fun s => |stable q L n μ (time te τ s)| + |action q L n μ (time te τ s)-1|
  obtain ⟨hS,hSH,hageD⟩ := hage hg hn he hit
  obtain ⟨hi,hint⟩ := BootstrapCrossingIntegral.on_section hg hn hit ⟨ht.1,hs.1⟩ hs.2
  refine ⟨hi,add_le_add (hint.trans ?_) ?_⟩
  · have hτ := tau_pos q L n
    have hCV := hpos.2.2.2.2.2.2.2.2.2.2.2.1
    have hCA := hpos.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hD0 := hS.trans (hSH.trans hageD)
    have hw : 0 ≤ ReferenceBox.width q L n := by unfold ReferenceBox.width; positivity [Scales.h_pos L]
    apply mul_le_mul _ (hSH.trans hageD) hS (mul_nonneg (by positivity) hw)
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hageD (by positivity : 0 ≤ 2*C.CA))) hw
  · have hT : ts ≤ 1 := hs.2.trans hg.2.2.choose_spec.2.1.1.2
    apply csSup_le ((nonempty_Icc.mpr hS).image _)
    rintro _ ⟨s,hst,rfl⟩
    have hτ : 0 < τ := tau_pos q L n
    have heS := (le_div_iff₀ hτ).mp hst.2
    have ht' : time te τ s ∈ Icc 0 ts := by
      refine ⟨add_nonneg ht.1 (mul_nonneg hτ.le hst.1),?_⟩
      change te+τ*s ≤ ts
      linarith only [heS,mul_comm s τ]
    have hc := pointwise hg hn hit ht'
    have hm := error_le_one (q:=q) (L:=L) C n (ht'.2.trans hT)
    exact (add_le_add (add_le_add hc.2.1 hc.1) hc.2.2.1).trans
      (by linarith only [hm])

/-- Coordinate and full-state convergence at the same signed first hit.
The estimate holds for every rotation satisfying the native matching condition. -/
theorem crossing_converges {q : ℝ} (h3 : 3 ≤ q) (C : Constants) (B : BootstrapRegimeComparison.Constants)
    (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {H ts : ℝ} {N n : ℕ} {hq : 1 < q} {r : Reference} {h : Pair q L N hq},
      Regime C B r h H → n < N → positive q L N n H C.hStar C.Rout (tags h) = some ts →
      let μ := tags h 1
      |unstable q L n μ ts-C.hStar| + |stable q L n μ ts| + |action q L n μ ts-1| +
        ‖offset q L n μ ts‖ < ε ∧
      ∀ turn : ℕ → Circle, Matched C r h H turn →
        ‖centered h 1 n ts-RotationNormalization.rotateConfiguration (turn n) (r.config 0)‖ < ε := by
  obtain ⟨M,hM,hmatch⟩ := BootstrapCrossingState.exists_bound
  filter_upwards [eventually_error h3 C M (show 0 < ε/8 by positivity)] with L herr
  intro H ts N n hq r h hg hn hit
  obtain ⟨_,ht,_,hs,_,_,_⟩ := donor hg hn hit
  have ht0 := ht.1.trans hs.1
  obtain ⟨_,he,hMe⟩ := herr n ts ⟨ht0,hs.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  obtain ⟨hA,hV,hξ,_⟩ := pointwise hg hn hit ⟨ht0,le_rfl⟩
  have heU := exit_unstable hg hn hit
  dsimp only
  refine ⟨by linarith only [hA,hV,hξ,heU,he,hε],fun turn hm => ?_⟩
  rw [abs_of_pos hM] at hMe
  exact (hmatch hU hδ hg hn hit turn hm).trans_lt (by linarith only [hMe,hε])

end EulerLean.Patch.Lemma57

namespace EulerLean.Patch
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open HierarchySourceCurrentWeightedDefectC1 SourceNormalizationJetsC1
open scoped Topology

/-- Absolute shape and rotation-matched centroid state at the first positive section (5.7). -/
theorem lemma_5_7 {q : ℝ} (h3 : 3 ≤ q) (C : Constants) (B : BootstrapRegimeComparison.Constants)
    (hpos : C.positive) (hadm : B.admissible) (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16) :
    ∃ εout : ℝ → ℕ → ℝ, Tendsto (fun L => ⨆ n, εout L n) atTop (𝓝 0) ∧
      ∀ ε > (0:ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {H ts : ℝ} {N n : ℕ} {hq : 1 < q} {r : Reference} {h : Pair q L N hq},
        Regime C B r h H → n < N → positive q L N n H C.hStar C.Rout (tags h) = some ts →
        ∃ te ∈ Icc (0:ℝ) H, outgoing q L N (n+1) H C.hStar C.Rout (tags h) = some te ∧
          ts ∈ Icc te H ∧ MaterialCombinedGeometricStop.physicalDifference q L n (tags h) ts = C.hStar ∧
          (∀ t ∈ Ico te ts, MaterialCombinedGeometricStop.physicalDifference q L n (tags h) t ≠ C.hStar) ∧
          let τ := tau q L n
          let S := (ts-te)/τ
          let t := time te τ
          let μ := tags h 1
          let f := fun s => |stable q L n μ (t s)| + |action q L n μ (t s)-1|
          IntervalIntegrable f volume 0 S ∧
          (∫ s in 0..S, f s) + sSup ((fun s => f s + ‖offset q L n μ (t s)‖) '' Icc 0 S) ≤ εout L n ∧
          |unstable q L n μ ts-C.hStar| + |stable q L n μ ts| + |action q L n μ ts-1| +
            ‖offset q L n μ ts‖ < ε ∧
          ∀ turn : ℕ → Circle, Matched C r h H turn →
            ‖centered h 1 n ts-RotationNormalization.rotateConfiguration (turn n) (r.config 0)‖ < ε := by
  refine ⟨fun L n => Lemma57.allowance q L C B n,Lemma57.sup_allowance_tendsto h3 C B hpos hadm,?_⟩
  intro ε hε
  filter_upwards [Lemma57.on_positive h3 C B hpos hadm,Lemma57.crossing_converges h3 C B hU hδ hε]
    with L hcost hstate
  intro H ts N n hq r h hg hn hit
  obtain ⟨te,ht,he,hs,hD,hfirst,hI,hbudget⟩ := hcost hg hn hit
  exact ⟨te,ht,he,hs,hD,hfirst,hI,hbudget,hstate hg hn hit⟩

end EulerLean.Patch

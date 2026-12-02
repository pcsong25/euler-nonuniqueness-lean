import EulerLean.Patch.BootstrapPositiveDeadline
import EulerLean.Scales.EarlyReceiverClock

/-! At an actual donor event the incoming difference remains small
even if its inherited value is nonzero. The forced positive crossing
occurs strictly later than that event and strictly before its deadline. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPositiveStart
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1

theorem initial_difference {q L H te : ℝ} {N n : ℕ} {hq : 1 < q} {h : Pair q L N hq}
    {C : Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    (hg : Regime C B r h H) (hL : 0 < L) (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16)
    (hn : n < N) (hd : outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te) :
    |MaterialCombinedGeometricStop.physicalDifference q L n (tags h) te| ≤ 2*B.Cw*epsilon q L n := by
  have geo := hg.2.2.choose_spec.2.1
  have hte := (section_mem (q:=q) (L:=L) (N:=N) (hStar:=C.hStar) (Rout:=C.Rout)
    geo.1.1 (tags h) (N-(n+1))).2 te (by simpa [outgoing,hn] using hd)
  have hc : inStage q L N n H C.hStar C.Rout (tags h) 1 .chart te :=
    Or.inr ⟨hn,fun ts hit => ((BootstrapFiniteSections.positive_iff h hg.1 geo.1 hn hd).mp hit).1.1⟩
  obtain ⟨Φ,G,hCmp⟩ := hg.2.2.choose_spec.2.2.2 n hn
  have hAt := hCmp te te hte ⟨hn,hd,le_rfl,hc⟩
  let a := BootstrapRegimeComparison.rate h te n Φ
  let D := ReceiverFineWeightedIntegral.actualDifference q L te n (tags h) Φ
  have hi : IntegrableOn a (Icc (0:ℝ) 0) := by simpa only [sub_self,zero_div] using hAt.2.2.1
  have hcont : ContinuousOn (fun u => (D u).1.2.1) (Icc (0:ℝ) 0) := by
    simpa only [sub_self,zero_div] using hAt.2.2.2.1.fst.snd.fst
  have hW := (ReceiverMaterialSupremum.norm_le_iff le_rfl hi hcont).mp (le_refl _) 0 ⟨le_rfl,le_rfl⟩
  have hUp := hAt.2.2.2.2.2.2.1
  simp only [sub_self,zero_div,ReceiverMaterialSupremum.errors,ReceiverMaterialSupremum.components] at hUp
  have hUpper : ReceiverMaterialSupremum.weightedNorm a 0 (fun s => (D s).1.2.1) ≤
      2*B.Cw*epsilon q L n := ((inv_mul_le_iff₀ (epsilon_pos hL q n)).mp hUp).trans_eq (mul_comm _ _)
  have hb (mode : Fin 2) : axes q L n (tags h mode) (time te (tau q L n) 0) ∈ SourceQuietChartClosure.sourceBox := by
    rw [time,mul_zero,add_zero]
    apply BootstrapChartMaterial.source_box_of_chart hU hδ
    fin_cases mode
    · exact ((geo.2.2 0 n hn.le te hte).2.2.2.2.1 (Or.inl rfl)).1
    · exact ((geo.2.2 1 n hn.le te hte).2.2.2.2.1 hc).1
  have he := MaterialCombinedGeometricStop.actualDifference_trace Φ hb
  rw [time,mul_zero,add_zero] at he
  rw [he]
  simpa only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_same,neg_zero,
    Real.exp_zero,one_mul,Real.norm_eq_abs] using hW.trans hUpper

theorem eventually_strict {q : ℝ} (h3 : 3 ≤ q) (C : Constants) (B : BootstrapRegimeComparison.Constants)
    (hpos : 0 < C.hStar) (hCW : 0 < B.Cw) (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16) :
    ∀ᶠ L : ℝ in atTop, ∀ {H te ts : ℝ} {N n : ℕ} {hq : 1 < q} {h : Pair q L N hq} {r : Reference},
      Regime C B r h H → n < N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      positive q L N n H C.hStar C.Rout (tags h)=some ts → te < ts := by
  let a := C.hStar/(2*B.Cw)
  have hp : 0 < 2*B.Cw := mul_pos (by norm_num) hCW
  have ha : 0 < a := div_pos hpos hp
  filter_upwards [EarlyReceiverClock.eventually_base h3,
    EarlyReceiverClock.eventually_log_distance h3 (1+|Real.log a|),eventually_gt_atTop (0:ℝ)] with L hε hdist hL
  intro H te ts N n hq h r hg hn hd hit
  have hh := initial_difference hg hL hU hδ hn hd
  have hroot := (BootstrapFiniteSections.positive_iff h h3 hg.2.2.choose_spec.2.1.1 hn hd).mp hit
  apply lt_of_le_of_ne hroot.1.1
  intro heq
  have hsmall : epsilon q L n < a := by
    have hh' := hdist n
    have hx : -4*Real.log (Scales.D q L n) < Real.log a := by
      linarith only [hh',neg_abs_le (Real.log a),abs_nonneg (Real.log a)]
    exact (hε n).2.1.trans_lt ((Real.exp_lt_exp.mpr hx).trans_eq (Real.exp_log ha))
  have hcost : 2*B.Cw*epsilon q L n < C.hStar := by
    rw [mul_comm]; exact (lt_div_iff₀ hp).mp hsmall
  rw [heq,hroot.2.1,abs_of_pos hpos] at hh
  exact (hh.trans_lt hcost).false

end EulerLean.Patch.BootstrapPositiveStart

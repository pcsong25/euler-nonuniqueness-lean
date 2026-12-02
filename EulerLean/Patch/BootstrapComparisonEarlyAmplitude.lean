import EulerLean.Patch.BootstrapComparisonRunningErrors
import EulerLean.Patch.BootstrapCoarserCharts
import EulerLean.Scales.EarlyReceiverClock

/-! The absolute cutoff cannot be reached anywhere on the fixed initialization
interval, even at its right endpoint. This uses the original chart norm and a
uniform upper bound for the actual effective coefficient, with no phase sign. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapComparisonEarlyAmplitude
open Set Filter MeasureTheory Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open BootstrapComparisonRunningErrors SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 ReceiverMaterialSupremum CurrentWeightedDifferenceIntegral
open scoped Topology

/-- All ordinary forcing amplitudes shrink at one scale. -/
theorem eventually_epsilon_lt {q x:ℝ} (h3:3≤q) (hx:0<x):∀ᶠL:ℝ in atTop,∀n:ℕ,epsilon q L n<x:=by
  filter_upwards [EarlyReceiverClock.eventually_base h3,EarlyReceiverClock.eventually_log_distance h3 (1+|Real.log x|)] with L base logBound
  intro n
  apply (base n).2.1.trans_lt
  rw [←Real.exp_log hx]
  exact Real.exp_lt_exp.mpr (by linarith only [logBound n,neg_abs_le (Real.log x),abs_nonneg (Real.log x)])

theorem eventually_early {q:ℝ} (h3:3≤q) (C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants)
    (hh:0<C.hStar) (hB:B.admissible) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16):
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {r:Reference} {H te S:ℝ} {Φ:Phases n} {G:Graphs n},
    Regime C B r h H → 0≤te → S∈Icc 0 B.sEnt → let T:=time te (tau q L n) S
    T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → At C B h n Φ G te T →
    |(diff h te Φ S).1.2.1|<C.hStar:=by
  obtain ⟨D,bound⟩:=(isCompact_smallSaddleBox.prod isCompact_smallSaddleBox).exists_bound_of_continuousOn
    SourceSaddleRateDifference.continuousOn_effectiveRate
  let M:=max D 0
  let A:=2*B.Cw*Real.exp (M*B.sEnt)
  have hM:0≤M:=le_max_right ..
  have hA:0<A:=mul_pos (mul_pos (by norm_num) (hB.1.trans hB.2.1)) (Real.exp_pos _)
  filter_upwards [eventually_epsilon_lt h3 (div_pos hh hA),eventually_gt_atTop (0:ℝ)] with L paid hL
  intro N n hq h r H te S Φ G hg hte hS
  dsimp only
  intro hend hc hat
  let τ:=tau q L n
  let T:=time te τ S
  let a:=rate h te n Φ
  let d:=diff h te Φ
  have hτ:0<τ:=tau_pos ..
  have eqS:(T-te)/τ=S:=by unfold T time;rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  have hi:IntegrableOn a (Icc 0 S):=by rw [←eqS];exact hat.2.2.1
  have hd:ContinuousOn d (Icc 0 S):=by rw [←eqS];exact hat.2.2.2.1
  have hrow:=BootstrapCoarserCharts.chart_rows hg hu hδ hend hc hat.1 (Fin.last n)
  have ab:∀s∈Icc (0:ℝ) S,a s≤M:=by
    intro s hs
    let t:=time te τ s
    have ht:t∈Icc 0 T:=⟨add_nonneg hte (mul_nonneg hτ.le hs.1),add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)⟩
    let p:=fun m:Fin 2=>(actualParameters q L (tags h m) n (Φ (Fin.last n) m) t).1
    exact (le_abs_self (a s)).trans ((bound (p 1,p 0) ⟨(hrow t ht 1).2.1,(hrow t ht 0).2.1⟩).trans (le_max_left ..))
  let I:=∫s in 0..S,a s
  have hI:I≤M*B.sEnt:=by
    have hh:=intervalIntegral.integral_mono_on hS.1 ((intervalIntegrable_iff_integrableOn_Icc_of_le hS.1).mpr hi)
      (g:=fun _ : ℝ=>M) intervalIntegrable_const ab
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using
      hh.trans (by simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using mul_le_mul_of_nonneg_left hS.2 hM)
  have hε:=epsilon_pos hL q n
  have sup:(weightedNorm a S (fun s=>(d s).1.2.1):ℝ)≤2*B.Cw*epsilon q L n:=by
    have he:=hat.2.2.2.2.2.2.1
    change (epsilon q L n)⁻¹*(weightedNorm a ((T-te)/τ) (fun s=>(d s).1.2.1):ℝ)≤2*B.Cw at he
    rw [eqS] at he
    exact ((inv_mul_le_iff₀ hε).mp he).trans_eq (mul_comm ..)
  have huS:weight a S*|(d S).1.2.1|≤2*B.Cw*epsilon q L n:=by
    simpa only [Real.norm_eq_abs] using (norm_le_iff hS.1 hi hd.fst.snd.fst).mp sup S ⟨hS.1,le_rfl⟩
  have huS':|(d S).1.2.1|≤Real.exp I*(2*B.Cw*epsilon q L n):=by
    calc
      _ = Real.exp I*(Real.exp (-I)*|(d S).1.2.1|):=by rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
      _ ≤ _:=mul_le_mul_of_nonneg_left huS (Real.exp_pos _).le
  have hx:=huS'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hI)
    (mul_nonneg (mul_nonneg (by norm_num) (hB.1.trans hB.2.1).le) hε.le))
  have price:Real.exp (M*B.sEnt)*(2*B.Cw*epsilon q L n)=epsilon q L n*A:=by dsimp only [A];ring
  exact (hx.trans_eq price).trans_lt ((lt_div_iff₀ hA).mp (paid n))

end EulerLean.Patch.BootstrapComparisonEarlyAmplitude

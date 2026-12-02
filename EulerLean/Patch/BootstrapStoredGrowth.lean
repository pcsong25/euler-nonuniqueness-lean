import EulerLean.Patch.BootstrapGrowthImprovement

/-! Conversion of the physical expanding difference and its current weight
to the stored closed-time supremum in Definition 4.1. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapStoredGrowth
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapOutgoingPairReference
open SourceNormalizationJetsC1 BootstrapScatteringDirection BootstrapReceiverEquation BootstrapRegimeComparison
open CurrentWeightedDifferenceIntegral ReceiverShootingPhaseInterval ReceiverMaterialSupremum ReceiverFineWeightedIntegral
open scoped Topology

theorem identify {q L H te S:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    (hg:Regime C B r h H) (hte:0≤te) (hT:time te (tau q L n) S≤H)
    (hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (time te (tau q L n) S)) (Φ:Phases n) :
    ∀s∈Icc (0:ℝ) S,let a:=rate h te n Φ
      a s=nativeRate h n te s ∧ weight a s=weight (nativeRate h n te) s ∧
        (actualDifference q L te n (tags h) Φ s).1.2.1=physical h n te s := by
  let t:=time te (tau q L n)
  have hn:=(hc.resolve_left (by decide)).1
  have data (s:ℝ) (hs:s∈Icc (0:ℝ) S):rate h te n Φ s=nativeRate h n te s ∧
      (actualDifference q L te n (tags h) Φ s).1.2.1=physical h n te s:=by
    have hτ:0≤tau q L n:=(tau_pos q L n).le
    have hst:t s≤t S:=add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ)
    have ht:t s∈Icc (0:ℝ) H:=⟨add_nonneg hte (mul_nonneg hτ hs.1),hst.trans hT⟩
    have point (b:Fin 2):InChart C h b n (t s):=((hg.2.2.choose_spec.2.1.2.2 b n hn.le (t s) ht).2.2.2.2.1
      (BootstrapCoarserCharts.charts_on_prefix hc le_rfl hst b)).1
    have shp (b:Fin 2):=canonical_shape_parameters h hg.1 b n (Φ (Fin.last n) b)
      ⟨ht.1,ht.2.trans hg.2.2.choose_spec.2.1.1.2⟩ (point b)
    refine ⟨congrArg₂ SourceSaddleRateDifference.effectiveRate (shp 1).symm (shp 0).symm,?_⟩
    exact congrArg₂ (·-·) (point 1).2.1.symm (point 0).2.1.symm
  intro s hs
  refine ⟨(data s hs).1,?_,(data s hs).2⟩
  unfold weight
  congr 2
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hs.1] at hv
  exact (data v ⟨hv.1,hv.2.trans hs.2⟩).1

theorem supremum {q L H te S A:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference} {Φ:Phases n} {G:Graphs n}
    (hg:Regime C B r h H) (hL:0<L) (hte:0≤te) (hS:0≤S) (hT:time te (tau q L n) S≤H)
    (hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (time te (tau q L n) S))
    (hat:At C B h n Φ G te (time te (tau q L n) S))
    (hb:∀s∈Icc (0:ℝ) S,|weight (nativeRate h n te) s*physical h n te s|≤A*epsilon q L n) :
    (errors (epsilon q L n) (components q L B.κ B.Λ te S n (tags h) Φ G (rate h te n Φ))).1≤A := by
  let a:=rate h te n Φ
  let D:=actualDifference q L te n (tags h) Φ
  have hτ:=tau_pos q L n
  have hObs:(time te (tau q L n) S-te)/tau q L n=S:=by
    change (te+tau q L n*S-te)/tau q L n=S
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  have hi:IntegrableOn a (Icc 0 S):=by simpa only [hObs] using hat.2.2.1
  have hCont:ContinuousOn D (Icc 0 S):=by simpa only [hObs] using hat.2.2.2.1
  have hp:(weightedNorm a S (fun v=>(D v).1.2.1):ℝ)≤A*epsilon q L n:=
    (norm_le_iff hS hi hCont.fst.snd.fst).mpr fun s hs=>by
      obtain ⟨_,hw,hd⟩:=identify hg hte hT hc Φ s hs
      simpa only [Real.norm_eq_abs,D,a,hw,hd,abs_mul,abs_of_pos (show 0<weight (nativeRate h n te) s from Real.exp_pos _)] using hb s hs
  exact (inv_mul_le_iff₀ (epsilon_pos hL q n)).mpr (hp.trans_eq (mul_comm ..))

end EulerLean.Patch.BootstrapStoredGrowth

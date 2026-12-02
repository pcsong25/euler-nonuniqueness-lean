import EulerLean.Patch.BootstrapComparisonSuprema
import EulerLean.Patch.BootstrapReceiverEquation
import EulerLean.Patch.StoppedReceiverEffectiveRate

/-! The retained chart paths, native integrating factor and provisional difference on the
same receiver prefix. The upper rate and comparison constants are independent of the cutoff. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapMeasuredChartPaths
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapRegimeComparison BootstrapSectionTimes BootstrapChartMaterial SourceNormalizationJetsC1
open Definition41 CurrentWeightedDifferenceIntegral HierarchyQuietSelectedLowerCoordinateC1
open ReceiverFineWeightedIntegral ReceiverMaterialSupremum

def comparisonCoefficient (B:BootstrapRegimeComparison.Constants) : ℝ :=
  BootstrapComparisonSuprema.coefficient B*(1+2*B.Cw)

theorem coefficient_nonneg {B:BootstrapRegimeComparison.Constants} (hB:B.admissible) : 0≤comparisonCoefficient B := by
  unfold comparisonCoefficient BootstrapComparisonSuprema.coefficient
  exact mul_nonneg (by linarith only [hB.2.2.1,hB.2.2.2.1]) (by linarith only [hB.1,hB.2.1])

theorem eventually_paths {q:ℝ} (h3:3≤q) (C:BootstrapRegimeGeometry.Constants) (hC:C.positive)
    (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) :
    ∃M>0,∀ᶠ L:ℝ in atTop,∀ {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {B:BootstrapRegimeComparison.Constants}
      {r:Reference} {Φ:Phases n} {G:Graphs n},Regime C B r h H → n<N → 0≤te → 0≤S →
      let T:=time te (tau q L n) S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → At C B h n Φ G te T →
      let p:=fun b s=>actualParameters q L (canonicalTags h b) n (Φ (Fin.last n) b) (time te (tau q L n) s)
      let a:=nativeRate h n te
      (∀b:Fin 2,ContinuousOn (p b) (Icc (0:ℝ) S) ∧ ∀s∈Icc (0:ℝ) S,(p b s).1∈smallSaddleBox ∧ ‖(p b s).2.2‖≤1/16) ∧
      IntegrableOn a (Icc 0 S) ∧ (∀s∈Icc (0:ℝ) S,lambda/2≤a s ∧ a s≤M) ∧
      ∀s∈Icc (0:ℝ) S,weight a s*‖p 1 s-p 0 s‖≤comparisonCoefficient B*(epsilon q L n+(eta q L n)^2) := by
  obtain ⟨_,_,M,hM,hupper⟩:=StoppedReceiverEffectiveRate.on_box
  refine ⟨M,hM,?_⟩
  filter_upwards [BootstrapComparisonRateFloor.eventually_rates h3 C hC hu hδ,eventually_scale_admissible h3] with L floors hl
  intro N n hq h H te S B r Φ G hg hn hte hS
  dsimp only
  intro hend hc hat
  let τ:=tau q L n
  let t:=time te τ
  let T:=t S
  let p:=fun b s=>actualParameters q L (canonicalTags h b) n (Φ (Fin.last n) b) (t s)
  let a:=nativeRate h n te
  let aΦ:=rate h te n Φ
  let V:=components q L B.κ B.Λ te S n (tags h) Φ G aΦ
  let E:=(errors (epsilon q L n) V).1
  have hB:=hg.2.2.choose_spec.2.2.1
  have hτ:0<τ:=tau_pos q L n
  have hT:0≤T:=add_nonneg hte (mul_nonneg hτ.le hS)
  have ht (s:ℝ) (hs:s∈Icc (0:ℝ) S):t s∈Icc (0:ℝ) T:=
    ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)⟩
  have htH (s:ℝ) (hs:s∈Icc (0:ℝ) S):t s∈Icc (0:ℝ) H:=⟨(ht s hs).1,(ht s hs).2.trans hend⟩
  have htc:Continuous t:=by unfold t time;fun_prop
  obtain ⟨rows,closed,_⟩:=BootstrapNativeParameterJets.on_chart hg hl.1 hl.2 hu hδ ⟨hT,hend⟩ hc hat.1
  have hbox (b:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) S):(p b s).1∈smallSaddleBox ∧ ‖(p b s).2.2‖≤1/16:=
    ⟨(rows (Fin.last n) _ (ht s hs) b).2.1,(rows (Fin.last n) _ (ht s hs) b).2.2.1⟩
  have hEq (b:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) S):p b s=actualParameters q L (tags h b) n (Φ (Fin.last n) b) (t s):=
    BootstrapCoarserParameterFlow.parameters_eq h h3 ⟨(ht s hs).1,(htH s hs).2.trans hg.2.2.choose_spec.2.1.1.2⟩ b n _
  have hState (b:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) S):(p b s).1=ActualReceiverShapeBounds.state q L n (canonicalTags h b) (t s):=by
    rw [hEq b s hs]
    exact (canonical_shape_parameters h h3 b n (Φ (Fin.last n) b)
      ⟨(ht s hs).1,(htH s hs).2.trans hg.2.2.choose_spec.2.1.1.2⟩
      ((hg.2.2.choose_spec.2.1.2.2 b n hn.le _ (htH s hs)).2.2.2.2.1
        (BootstrapCoarserCharts.charts_on_prefix hc le_rfl (ht s hs).2 b)).1).symm
  have heq (s:ℝ) (hs:s∈Icc (0:ℝ) S):aΦ s=a s:=by
    change SourceSaddleRateDifference.effectiveRate _ _=SourceSaddleRateDifference.effectiveRate _ _
    exact congrArg₂ SourceSaddleRateDifference.effectiveRate ((congrArg Prod.fst (hEq 1 s hs)).symm.trans (hState 1 s hs))
      ((congrArg Prod.fst (hEq 0 s hs)).symm.trans (hState 0 s hs))
  have hNorm:(time te (tau q L n) S-te)/tau q L n=S:=by change (te+τ*S-te)/τ=S;rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  have hi:IntegrableOn aΦ (Icc 0 S):=by simpa only [hNorm] using hat.2.2.1
  have hEU:E≤2*B.Cw:=by simpa only [hNorm] using hat.2.2.2.2.2.2.1
  refine ⟨fun b=>⟨((closed (Fin.last n)).1 b).2.comp htc.continuousOn (fun s hs=>ht s hs),hbox b⟩,
    hi.congr ((ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Icc).mono (fun _ hs=>heq _ hs)),?_,?_⟩
  · intro s hs
    refine ⟨(floors hg (htH s hs) (BootstrapCoarserCharts.charts_on_prefix hc le_rfl (ht s hs).2 1)).1,?_⟩
    change SourceSaddleRateDifference.effectiveRate (ActualReceiverShapeBounds.state q L n (canonicalTags h 1) (t s))
      (ActualReceiverShapeBounds.state q L n (canonicalTags h 0) (t s))≤M
    rw [←hState 1 s hs,←hState 0 s hs]
    exact (hupper _ (hbox 1 s hs).1 _ (hbox 0 s hs).1).1
  · intro s hs
    have hw:weight a s=weight aΦ s:=by
      unfold weight
      congr 2
      apply intervalIntegral.integral_congr
      intro u hu
      have hv:u∈Icc (0:ℝ) s:=by simpa only [uIcc_of_le hs.1] using hu
      exact (heq u ⟨hv.1,hv.2.trans hs.2⟩).symm
    have hprice:=(BootstrapComparisonSuprema.on_prefix h3 hl.1 hB hS hat s hs).1
    have hD:p 1 s-p 0 s=actualDifference q L te n (tags h) Φ s:=by rw [hEq 1 s hs,hEq 0 s hs];rfl
    have hE:0≤HierarchyQuietSelectedLowerCoordinateC1.coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (t s):=NNReal.coe_nonneg _
    have hco:0≤BootstrapComparisonSuprema.coefficient B:=by unfold BootstrapComparisonSuprema.coefficient;linarith only [hB.2.2.1,hB.2.2.2.1]
    have hsize:0≤epsilon q L n+(eta q L n)^2:=add_nonneg (epsilon_pos (L_pos_of_log_eight_le hl.1) q n).le (sq_nonneg _)
    rw [hw,hD]
    have hsmall:1+E≤1+2*B.Cw:=by linarith only [hEU]
    exact ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE) (Real.exp_pos _).le).trans hprice).trans
      ((mul_le_mul_of_nonneg_left hsmall (mul_nonneg hco hsize)).trans_eq (by unfold comparisonCoefficient;ring))

end EulerLean.Patch.BootstrapMeasuredChartPaths

import EulerLean.Patch.BootstrapComparisonSuprema
import EulerLean.Patch.BootstrapMeasuredChartPaths

/-! The six true weighted component suprema at the current endpoint, before any
provisional aggregate estimate or choice of guard heights. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapReceiverComponentCaps
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapRegimeComparison BootstrapChartMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open ReceiverMaterialSupremum ReceiverFineWeightedIntegral CurrentWeightedDifferenceIntegral
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open private chart_norm_le from EulerLean.Patch.ReceiverMaterialSupremum

def shape (v:Components) : ℝ := (v.action:ℝ)+v.expanding+v.stable
def total (v:Components) : ℝ := shape v+v.angle+v.impulse+v.coarse

def values {q L:ℝ} {N:ℕ} {hq:1<q} (B:BootstrapRegimeComparison.Constants) (h:Pair q L N hq)
    (n:ℕ) (Φ:Phases n) (G:Graphs n) (te S:ℝ) : Components :=
  components q L B.κ B.Λ te S n (tags h) Φ G (rate h te n Φ)

theorem six {q L te S:ℝ} {N n:ℕ} {hq:1<q} {C:BootstrapRegimeGeometry.Constants}
    {B:BootstrapRegimeComparison.Constants} {h:Pair q L N hq} {Φ:Phases n} {G:Graphs n}
    (hS:0≤S) (hat:At C B h n Φ G te (time te (tau q L n) S)) :
    let v:=values B h n Φ G te S
    let d:=actualDifference q L te n (tags h) Φ
    let E:=fun s=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (time te (tau q L n) s)
    let α:=positionRatio q L n
    let w:=weight (rate h te n Φ)
    ∀s∈Icc (0:ℝ) S,w s*|(d s).1.1|≤v.action ∧ w s*|(d s).1.2.1|≤v.expanding ∧
      w s*|(d s).1.2.2|≤v.stable ∧ w s*|(d s).2.1|≤v.angle ∧
      w s*‖α⁻¹ • (d s).2.2‖≤v.impulse ∧ w s*E s≤v.coarse := by
  let v:=values B h n Φ G te S
  let d:=actualDifference q L te n (tags h) Φ
  let E:=fun s=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (time te (tau q L n) s)
  let α:=positionRatio q L n
  let a:=rate h te n Φ
  have hClock:(time te (tau q L n) S-te)/tau q L n=S:=by
    rw [time,add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos q L n).ne']
  have ha:IntegrableOn a (Icc 0 S):=by simpa only [hClock] using hat.2.2.1
  have hd:ContinuousOn d (Icc 0 S):=by simpa only [hClock] using hat.2.2.2.1
  have hE:ContinuousOn E (Icc 0 S):=by simpa only [hClock] using hat.2.2.2.2.1
  have hx:ContinuousOn (fun s=>α⁻¹ • (d s).2.2) (Icc 0 S):=(continuousOn_const (c:=α⁻¹)).smul hd.snd.snd
  dsimp only
  intro s hs
  let w:=weight a s
  have point {T:Type} [SeminormedAddCommGroup T] {f:ℝ→T} (hf:ContinuousOn f (Icc (0:ℝ) S)):=
    (norm_le_iff hS ha hf).mp le_rfl s hs
  have hA:w*|(d s).1.1|≤v.action:=by
    have hh:w*‖(d s).1.1‖≤v.action:=point hd.fst.fst
    simpa only [Real.norm_eq_abs] using hh
  have hU:w*|(d s).1.2.1|≤v.expanding:=by
    have hh:w*‖(d s).1.2.1‖≤v.expanding:=point hd.fst.snd.fst
    simpa only [Real.norm_eq_abs] using hh
  have hV:w*|(d s).1.2.2|≤v.stable:=by
    have hh:w*‖(d s).1.2.2‖≤v.stable:=point hd.fst.snd.snd
    simpa only [Real.norm_eq_abs] using hh
  have hP:w*|(d s).2.1|≤v.angle:=by
    have hh:w*‖(d s).2.1‖≤v.angle:=point hd.snd.fst
    simpa only [Real.norm_eq_abs] using hh
  have hX:w*‖α⁻¹ • (d s).2.2‖≤v.impulse:=point hx
  have hC:w*E s≤v.coarse:=by
    have hh:w*‖E s‖≤v.coarse:=point hE
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤E s from NNReal.coe_nonneg _)] using hh
  exact ⟨hA,hU,hV,hP,hX,hC⟩

theorem bounds {q L te S:ℝ} {N n:ℕ} {hq:1<q} {C:BootstrapRegimeGeometry.Constants}
    {B:BootstrapRegimeComparison.Constants} {h:Pair q L N hq} {Φ:Phases n} {G:Graphs n}
    (h3:3≤q) (hL:Real.log 8≤L) (hS:0≤S) (hat:At C B h n Φ G te (time te (tau q L n) S)) :
    let v:=values B h n Φ G te S
    let d:=actualDifference q L te n (tags h) Φ
    let E:=fun s=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (time te (tau q L n) s)
    let α:=positionRatio q L n
    let w:=weight (rate h te n Φ)
    ∀s∈Icc (0:ℝ) S,w s*|(d s).1.1|≤v.action ∧ w s*|(d s).1.2.1|≤v.expanding ∧
      w s*|(d s).1.2.2|≤v.stable ∧ w s*(‖d s‖+E s)≤total v ∧ w s*‖α⁻¹ • (d s).2.2‖≤total v := by
  let v:=values B h n Φ G te S
  let d:=actualDifference q L te n (tags h) Φ
  let E:=fun s=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (time te (tau q L n) s)
  let α:=positionRatio q L n
  let a:=rate h te n Φ
  have hp:0<α:=positionRatio_pos q L n
  have hp1:α≤1:=(positionRatio_le_one_eighth h3 hL n).trans (by norm_num)
  dsimp only
  intro s hs
  let w:=weight a s
  have hw:0≤w:=(Real.exp_pos _).le
  obtain ⟨hA,hU,hV,hP,hX,hC⟩:=six hS hat s hs
  change w*|(d s).1.1|≤v.action at hA
  change w*|(d s).1.2.1|≤v.expanding at hU
  change w*|(d s).1.2.2|≤v.stable at hV
  change w*|(d s).2.1|≤v.angle at hP
  change w*‖α⁻¹ • (d s).2.2‖≤v.impulse at hX
  change w*E s≤v.coarse at hC
  have hScaled:α*(w*‖α⁻¹ • (d s).2.2‖)≤v.impulse:=(mul_le_mul_of_nonneg_left hX hp.le).trans
    (mul_le_of_le_one_left v.impulse.coe_nonneg hp1)
  have dB:=mul_le_mul_of_nonneg_left (chart_norm_le (d s) hp) hw
  refine ⟨hA,hU,hV,?_,?_⟩
  · change w*(‖d s‖+E s)≤total v
    dsimp only [total,shape]
    nlinarith only [dB,hA,hU,hV,hP,hC,hScaled]
  · apply hX.trans
    dsimp only [total,shape]
    linarith only [v.action.coe_nonneg,v.expanding.coe_nonneg,v.stable.coe_nonneg,v.angle.coe_nonneg,v.coarse.coe_nonneg]

theorem physical {q L te S H:ℝ} {N n:ℕ} {hq:1<q} {C:BootstrapRegimeGeometry.Constants}
    {B:BootstrapRegimeComparison.Constants} {h:Pair q L N hq} {r:Reference} (hg:Regime C B r h H)
    (hn:n<N) (hte:0≤te) (hend:time te (tau q L n) S≤H)
    (hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (time te (tau q L n) S)) (Φ:Phases n) :
    EqOn (rate h te n Φ) (nativeRate h n te) (Icc (0:ℝ) S) ∧
      EqOn (actualDifference q L te n (canonicalTags h) Φ) (actualDifference q L te n (tags h) Φ) (Icc (0:ℝ) S) := by
  have point (s:ℝ) (hs:s∈Icc (0:ℝ) S):rate h te n Φ s=nativeRate h n te s ∧
      actualDifference q L te n (canonicalTags h) Φ s=actualDifference q L te n (tags h) Φ s:=by
    let t:=time te (tau q L n) s
    have hτ:0≤tau q L n:=(tau_pos q L n).le
    have hstop:t≤time te (tau q L n) S:=add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ)
    have htH:t∈Icc (0:ℝ) H:=⟨add_nonneg hte (mul_nonneg hτ hs.1),hstop.trans hend⟩
    have ht:t∈Icc (0:ℝ) 1:=⟨htH.1,htH.2.trans hg.2.2.choose_spec.2.1.1.2⟩
    have hp (b:Fin 2):=BootstrapCoarserParameterFlow.parameters_eq h hg.1 ht b n (Φ (Fin.last n) b)
    have hshape (b:Fin 2):=canonical_shape_parameters h hg.1 b n (Φ (Fin.last n) b) ht
      ((hg.2.2.choose_spec.2.1.2.2 b n hn.le _ htH).2.2.2.2.1
        (BootstrapCoarserCharts.charts_on_prefix hc le_rfl hstop b)).1
    refine ⟨congrArg₂ SourceSaddleRateDifference.effectiveRate (hshape 1).symm (hshape 0).symm,?_⟩
    exact congrArg₂ (·-·) (hp 1) (hp 0)
  exact ⟨fun s hs=>(point s hs).1,fun s hs=>(point s hs).2⟩

end EulerLean.Patch.BootstrapReceiverComponentCaps

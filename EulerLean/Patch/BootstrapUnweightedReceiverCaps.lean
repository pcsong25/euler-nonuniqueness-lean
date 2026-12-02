import EulerLean.Patch.BootstrapWeightedFineRows
import EulerLean.Patch.OriginalUnweightedFineFeedback

/-! The actual unweighted component maxima over one stopped chart, including its
entrance and endpoint. The expanding stop bounds only the expanding coordinate. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapUnweightedReceiverCaps
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapRegimeComparison BootstrapChartMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open ReceiverMaterialSupremum ReceiverFineWeightedIntegral CurrentWeightedDifferenceIntegral
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1 BootstrapReceiverComponentCaps
open private chart_norm_le from EulerLean.Patch.ReceiverMaterialSupremum
open OriginalUnweightedFineFeedback (auxiliary)

def values {q L:ℝ} {N:ℕ} {hq:1<q} (B:BootstrapRegimeComparison.Constants) (h:Pair q L N hq)
    (n:ℕ) (Φ:Phases n) (G:Graphs n) (te S:ℝ) : Components :=
  components q L B.κ B.Λ te S n (tags h) Φ G (fun _=>0)

theorem weight_zero (s:ℝ) : weight (fun _=>0) s=1:=by simp [weight]

theorem caps {q L te S:ℝ} {N n:ℕ} {hq:1<q} {C:BootstrapRegimeGeometry.Constants}
    {B:BootstrapRegimeComparison.Constants} {h:Pair q L N hq} {Φ:Phases n} {G:Graphs n}
    (h3:3≤q) (hL:Real.log 8≤L) (hS:0≤S)
    (hats:∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) :
    let v:=values B h n Φ G te S
    let d:=actualDifference q L te n (tags h) Φ
    let E:=fun s=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (time te (tau q L n) s)
    let α:=positionRatio q L n
    (v.expanding:ℝ)≤C.hStar ∧
      ∀s∈Icc (0:ℝ) S,|(d s).1.1|≤v.action ∧ |(d s).1.2.1|≤v.expanding ∧ |(d s).1.2.2|≤v.stable ∧
        |(d s).2.1|≤v.angle ∧ ‖α⁻¹ • (d s).2.2‖≤v.impulse ∧ E s≤v.coarse ∧ ‖d s‖+E s≤total v := by
  let v:=values B h n Φ G te S
  let d:=actualDifference q L te n (tags h) Φ
  let E:=fun s=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (time te (tau q L n) s)
  let α:=positionRatio q L n
  have hClock (s:ℝ):(time te (tau q L n) s-te)/tau q L n=s:=by
    rw [time,add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos q L n).ne']
  have hat:=hats S ⟨hS,le_rfl⟩
  have hd:ContinuousOn d (Icc 0 S):=by simpa only [hClock] using hat.2.2.2.1
  have hE:ContinuousOn E (Icc 0 S):=by simpa only [hClock] using hat.2.2.2.2.1
  have hx:ContinuousOn (fun s=>α⁻¹ • (d s).2.2) (Icc 0 S):=(continuousOn_const (c:=α⁻¹)).smul hd.snd.snd
  have hi:IntegrableOn (fun _:ℝ=>(0:ℝ)) (Icc 0 S):=(intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp intervalIntegrable_const
  have hp:0<α:=positionRatio_pos q L n
  have hp1:α≤1:=(positionRatio_le_one_eighth h3 hL n).trans (by norm_num)
  refine ⟨(norm_le_iff hS hi hd.fst.snd.fst).mpr ?_,?_⟩
  · intro s hs
    simpa only [hClock,weight_zero,one_mul,Real.norm_eq_abs] using (hats s hs).2.2.2.2.2.1
  · intro s hs
    have point {X:Type} [SeminormedAddCommGroup X] {f:ℝ→X} (hf:ContinuousOn f (Icc 0 S)):
        ‖f s‖≤weightedNorm (fun _=>0) S f:=by
      simpa only [weight_zero,one_mul] using (norm_le_iff hS hi hf).mp le_rfl s hs
    have hA:‖(d s).1.1‖≤v.action:=point hd.fst.fst
    have hU:‖(d s).1.2.1‖≤v.expanding:=point hd.fst.snd.fst
    have hV:‖(d s).1.2.2‖≤v.stable:=point hd.fst.snd.snd
    have hP:‖(d s).2.1‖≤v.angle:=point hd.snd.fst
    have hX:‖α⁻¹ • (d s).2.2‖≤v.impulse:=point hx
    have hC:‖E s‖≤v.coarse:=point hE
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤E s from NNReal.coe_nonneg _)] at hC
    simp only [Real.norm_eq_abs] at hA hU hV hP
    refine ⟨hA,hU,hV,hP,hX,hC,?_⟩
    change ‖d s‖+E s≤total v
    have hScaled:α*‖α⁻¹ • (d s).2.2‖≤v.impulse:=(mul_le_mul_of_nonneg_left hX hp.le).trans
      (mul_le_of_le_one_left v.impulse.coe_nonneg hp1)
    dsimp only [total,shape]
    linarith only [chart_norm_le (d s) hp,hA,hU,hV,hP,hC,hScaled]

theorem size {h:ℝ} {v:Components} (hu:(v.expanding:ℝ)≤h) :
    total v≤h+(auxiliary v:ℝ)+v.angle+v.impulse ∧ shape v≤h+(auxiliary v:ℝ) := by
  simp only [total,shape,auxiliary,NNReal.coe_add]
  exact ⟨by linarith only [hu],by linarith only [hu,v.coarse.coe_nonneg]⟩

end EulerLean.Patch.BootstrapUnweightedReceiverCaps

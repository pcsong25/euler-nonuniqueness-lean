import EulerLean.Patch.BootstrapPhysicalComparison

/-! The suprema on the actual receiver interval control the full chart,
the coarser maximum and the scaled impulse in (5.20). -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapComparisonSuprema
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41
open BootstrapRegimeComparison ReceiverMaterialSupremum HierarchyQuietSelectedLowerCoordinateC1
open SourceNormalizationJetsC1 CurrentWeightedDifferenceIntegral ReceiverFineWeightedIntegral
open private chart_norm_le from EulerLean.Patch.ReceiverMaterialSupremum

def coefficient (B:BootstrapRegimeComparison.Constants) : ℝ := 1+2*B.CE+2*B.Cθ

theorem on_prefix {q L te S:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants}
    {Φ:Phases n} {G:Graphs n} (h3:3≤q) (hL:Real.log 8≤L) (hB:B.admissible) (hS:0≤S)
    (hAt:At C B h n Φ G te (time te (tau q L n) S)) :
    let α:=positionRatio q L n
    let ε:=epsilon q L n
    let η:=eta q L n
    let a:=rate h te n Φ
    let v:=components q L B.κ B.Λ te S n (tags h) Φ G a
    let EU:=(errors ε v).1
    let D:=actualDifference q L te n (tags h) Φ
    let E:=fun s=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (time te (tau q L n) s)
    ∀s∈Icc (0:ℝ) S,weight a s*(‖D s‖+E s)≤coefficient B*(ε+η^2)*(1+EU) ∧
      weight a s*‖α⁻¹ • (D s).2.2‖≤coefficient B*(ε+η^2)*(1+EU) := by
  let α:=positionRatio q L n
  let ε:=epsilon q L n
  let η:=eta q L n
  let a:=rate h te n Φ
  let v:=components q L B.κ B.Λ te S n (tags h) Φ G a
  let EU:=(errors ε v).1
  let b:=(ε+η^2)*(1+EU)
  let D:=actualDifference q L te n (tags h) Φ
  let E:=fun s=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (time te (tau q L n) s)
  have he:0<ε:=epsilon_pos (L_pos_of_log_eight_le hL) q n
  have hα:0<α:=positionRatio_pos q L n
  have hα₁:α≤1:=(positionRatio_le_one_eighth h3 hL n).trans (by norm_num)
  have hClock:(time te (tau q L n) S-te)/tau q L n=S:=by
    unfold time
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos q L n).ne']
  unfold At at hAt
  dsimp only at hAt
  rw [hClock] at hAt
  obtain ⟨_,_,ha,hD,hE,_,_,_,hAux,hAngle,_⟩:=hAt
  change ContinuousOn D (Icc 0 S) at hD
  change ContinuousOn E (Icc 0 S) at hE
  rw [mul_assoc (2*B.CE)] at hAux
  rw [mul_assoc (2*B.Cθ)] at hAngle
  change (v.stable:ℝ)+v.action+v.impulse+v.coarse≤2*B.CE*b at hAux
  change (v.angle:ℝ)≤2*B.Cθ*b at hAngle
  have hEU:0≤EU:=mul_nonneg (inv_nonneg.mpr he.le) v.expanding.coe_nonneg
  have hb:0≤b:=mul_nonneg (add_nonneg he.le (sq_nonneg η)) (by linarith)
  have hExp:(v.expanding:ℝ)≤b:=by
    have hid:ε*EU=(v.expanding:ℝ):=by
      change ε*(ε⁻¹*_)=_
      rw [←mul_assoc,mul_inv_cancel₀ he.ne',one_mul]
    rw [←hid]
    exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg η)) (le_add_of_nonneg_left zero_le_one) hEU
      (add_nonneg he.le (sq_nonneg η))
  have hXI:ContinuousOn (fun s=>α⁻¹ • (D s).2.2) (Icc 0 S):=
    (continuousOn_const (c:=α⁻¹)).smul hD.snd.snd
  dsimp only
  intro s hs
  let m:=weight a s
  have hm:0≤m:=(Real.exp_pos _).le
  have point {Z:Type} [SeminormedAddCommGroup Z] {f:ℝ→Z} (hf:ContinuousOn f (Icc 0 S)):=
    (norm_le_iff hS ha hf).mp le_rfl s hs
  have hA:m*|(D s).1.1|≤v.action:=by
    have hh:m*‖(D s).1.1‖≤v.action:=point hD.fst.fst
    simpa only [Real.norm_eq_abs] using hh
  have hU:m*|(D s).1.2.1|≤v.expanding:=by
    have hh:m*‖(D s).1.2.1‖≤v.expanding:=point hD.fst.snd.fst
    simpa only [Real.norm_eq_abs] using hh
  have hV:m*|(D s).1.2.2|≤v.stable:=by
    have hh:m*‖(D s).1.2.2‖≤v.stable:=point hD.fst.snd.snd
    simpa only [Real.norm_eq_abs] using hh
  have hP:m*|(D s).2.1|≤v.angle:=by
    have hh:m*‖(D s).2.1‖≤v.angle:=point hD.snd.fst
    simpa only [Real.norm_eq_abs] using hh
  have hX:m*‖α⁻¹ • (D s).2.2‖≤v.impulse:=point hXI
  have hn:0≤E s:=NNReal.coe_nonneg _
  have hC:m*E s≤v.coarse:=by
    have hh:m*‖E s‖≤v.coarse:=point hE
    simpa only [Real.norm_eq_abs,abs_of_nonneg hn] using hh
  have hDX:=mul_le_mul_of_nonneg_left (chart_norm_le (D s) hα) hm
  have hi:α*(v.impulse:ℝ)≤v.impulse:=mul_le_of_le_one_left v.impulse.coe_nonneg hα₁
  have hScaled:α*(m*‖α⁻¹ • (D s).2.2‖)≤v.impulse:=(mul_le_mul_of_nonneg_left hX hα.le).trans hi
  simp only [mul_assoc (coefficient B)]
  change m*(‖D s‖+E s)≤coefficient B*b ∧ m*‖α⁻¹ • (D s).2.2‖≤coefficient B*b
  unfold coefficient
  constructor
  · nlinarith only [hDX,hA,hU,hV,hP,hScaled,hC,hExp,hAux,hAngle]
  · nlinarith only [hX,hAux,v.stable.coe_nonneg,v.action.coe_nonneg,v.coarse.coe_nonneg,
      hb,mul_nonneg hB.2.2.2.1.le hb]

end EulerLean.Patch.BootstrapComparisonSuprema

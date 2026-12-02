import EulerLean.Patch.BootstrapComparisonEarlyAmplitude
import EulerLean.Patch.BootstrapStoredEntrance
import EulerLean.Patch.ReceiverFineFeedbackPayment

/-! At a newly reached donor section the literal original six suprema reduce to
their entrance values. The true pre-entry discrepancy gives strict margins even
for a positive physical entrance with a nonzero inherited discrepancy. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapComparisonDonorEntrance
open Set Filter MeasureTheory Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open BootstrapComparisonRunningErrors SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open BootstrapSectionTimes Definition41 ReceiverMaterialSupremum

variable {q L te:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {B:Constants} {C:BootstrapRegimeGeometry.Constants}
variable {Φ:Phases n} {G:Graphs n}

def entranceAllowance (B:Constants):ℝ:=min 1 (min B.Cw (min (B.CE/4) B.Cθ))

theorem strict_of_entrance (h3:3≤q) (hL:Real.log 8≤L) (hB:B.admissible)
    (hεh:epsilon q L n<C.hStar) (hε1:epsilon q L n<1)
    (paid:PresectionEntryDiscrepancy.size q L B.κ B.Λ n (tags h) Φ G te≤entranceAllowance B*epsilon q L n):
    Strict C B h te 0 Φ G:=by
  let ε:=epsilon q L n
  let v:=components q L B.κ B.Λ te 0 n (tags h) Φ G (rate h te n Φ)
  let E:=err B h te Φ G 0
  let d:=diff h te Φ 0
  let W:=PresectionEntryDiscrepancy.size q L B.κ B.Λ n (tags h) Φ G te
  have hε:0<ε:=epsilon_pos (L_pos_of_log_eight_le hL) q n
  have hCW:=hB.1.trans hB.2.1
  have he:=hB.2.2.1
  have hp:=hB.2.2.2.1
  have hEnt:=hB.2.2.2.2.2.2.2.2.1
  have hSched:=hB.2.2.2.2.2.2.2.2.2.1
  have tolone:entranceAllowance B≤1:=min_le_left ..
  have tolCW:entranceAllowance B≤B.Cw:=(min_le_right ..).trans (min_le_left ..)
  have tolE:entranceAllowance B≤B.CE/4:=(min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have tolP:entranceAllowance B≤B.Cθ:=(min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  have wle (x:ℝ) (hx:entranceAllowance B≤x):W≤x*ε:=paid.trans (mul_le_mul_of_nonneg_right hx hε.le)
  have hw:W≤ε:=by simpa only [one_mul] using wle 1 tolone
  obtain ⟨ha,hu,hv,hp₀,hx,hc⟩:=ReceiverFineFeedbackPayment.entry_components q L B.κ B.Λ te n (tags h) Φ G
  have eu:E.1=ε⁻¹*|d.1.2.1|:=by simp only [E,errors,components,BootstrapRunningWeightedNorm.at_zero,Real.norm_eq_abs];rfl
  have ea:E.2.1=|d.2.1|:=by simp only [E,errors,components,BootstrapRunningWeightedNorm.at_zero,Real.norm_eq_abs];rfl
  have emin:0≤coordinateMaximum q L B.κ B.Λ (tags h) n Φ G te:=NNReal.coe_nonneg _
  have eaux:E.2.2≤4*W:=by
    change (v.stable:ℝ)+v.action+v.impulse+v.coarse≤4*W
    simp only [v,components,BootstrapRunningWeightedNorm.at_zero,Real.norm_eq_abs,time,mul_zero,add_zero,abs_of_nonneg emin]
    linarith only [hv,ha,hx,hc]
  have eupos:0≤E.1:=eu.symm ▸ mul_nonneg (inv_nonneg.mpr hε.le) (abs_nonneg _)
  have cost:ε≤(ε+(eta q L n)^2)*(1+E.1):=by nlinarith only [hε,eupos,sq_nonneg (eta q L n),mul_nonneg (add_nonneg hε.le (sq_nonneg (eta q L n))) eupos]
  have enlarge (c:ℝ) (hpos:0<c):c*ε<2*c*(ε+(eta q L n)^2)*(1+E.1):=by
    have hp':=mul_pos hpos hε
    have hc':=mul_le_mul_of_nonneg_left cost hpos.le
    nlinarith only [hp',hc']
  refine ⟨hu.trans_lt (hw.trans_lt hεh),?_,hx.trans_lt (hw.trans_lt hε1),?_,?_,fun he=>False.elim (not_le_of_gt hEnt he),?_⟩
  · change E.1<2*B.Cw
    rw [eu]
    exact ((inv_mul_le_iff₀ hε).mpr (hu.trans ((wle B.Cw tolCW).trans_eq (mul_comm ..)))).trans_lt (by linarith only [hCW])
  · change E.2.2<2*B.CE*(ε+(eta q L n)^2)*(1+E.1)
    apply LT.lt.trans_le' (enlarge _ he)
    linarith only [eaux,wle (B.CE/4) tolE]
  · change E.2.1<2*B.Cθ*(ε+(eta q L n)^2)*(1+E.1)
    exact ea.trans_lt ((hp₀.trans (wle _ tolP)).trans_lt (enlarge _ hp))
  · exact mul_pos hSched (add_pos_of_pos_of_nonneg zero_lt_one (ell_nonneg h3 hL n))

theorem eventually_on_hit {κ q:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) (h3:3≤q)
    (C:BootstrapRegimeGeometry.Constants) (r:Reference) (hr:r.valid C)
    (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    (B:Constants) (hB:B.admissible) (hcs:C.cstar=1/8) (hκeq:B.κ=κ) (hΛ:B.Λ=(BootstrapCommonGraphs.selected hκ hκmax).Λ):
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te:ℝ} {Φ:Phases n} {G:Graphs n},
    Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → BootstrapOriginalLowerData.Matching h n → n<N →
    outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → PhaseData h n Φ te → GraphData B h n G te → Strict C B h te 0 Φ G:=by
  have ht:0<entranceAllowance B:=lt_min zero_lt_one (lt_min (hB.1.trans hB.2.1) (lt_min (div_pos hB.2.2.1 (by norm_num)) hB.2.2.2.1))
  filter_upwards [BootstrapStoredEntrance.eventually_small hκ hκmax h3 C r hr hu hδ ha hk B hB hcs hκeq hΛ (entranceAllowance B) ht,
    BootstrapComparisonEarlyAmplitude.eventually_epsilon_lt h3 hr.1.2.2.1,
    BootstrapComparisonEarlyAmplitude.eventually_epsilon_lt h3 zero_lt_one,eventually_ge_atTop (Real.log 8)] with L entry small one hL
  intro N n hq h H te Φ G hg hz hm hn hit hΦ hG
  exact strict_of_entrance h3 hL hB (small n) (one n) (entry hg hz hm hn hit hΦ hG)

end EulerLean.Patch.BootstrapComparisonDonorEntrance

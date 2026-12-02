import EulerLean.Patch.ReceiverMaterialSupremum
import Mathlib.Topology.Order.Compact

/-! The original weighted supremum depends continuously on the right
endpoint, including the singleton. The same integrating factor is used
on every subinterval of the fixed physical path. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapRunningWeightedNorm
open Set Filter MeasureTheory ReceiverMaterialSupremum CurrentWeightedDifferenceIntegral

theorem running {f:ℝ→ℝ} {S:ℝ} (hf:ContinuousOn f (Icc 0 S)):
    ContinuousOn (fun s=>sSup (f '' Icc 0 s)) (Icc 0 S) := by
  let J:=Icc (0:ℝ) S
  let F:=fun (u v:J)=>f (min (u:ℝ) (v:ℝ))
  have ψ:Continuous (fun uv:J×J=>(⟨min (uv.1:ℝ) (uv.2:ℝ),
      le_min uv.1.2.1 uv.2.2.1,(min_le_left ..).trans uv.1.2.2⟩:J)):=by fun_prop
  have hF:Continuous (Function.uncurry F):=(continuousOn_iff_continuous_domRestrict.mp hf).comp ψ
  have hM:Continuous (fun u:J=>sSup (F u '' univ)):=isCompact_univ.continuous_sSup hF
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hM.congr
  intro u
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨v,_,rfl⟩
    exact ⟨min (u:ℝ) (v:ℝ),⟨le_min u.2.1 v.2.1,min_le_left ..⟩,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    refine ⟨⟨v,⟨hv.1,hv.2.trans u.2.2⟩⟩,mem_univ _,?_⟩
    change f (min (u:ℝ) v)=f v
    rw [min_eq_right hv.2]

theorem weight_continuous {S:ℝ} {a:ℝ→ℝ} (hS:0≤S) (ha:IntegrableOn a (Icc 0 S)):
    ContinuousOn (weight a) (Icc 0 S) := by
  have hi:IntervalIntegrable a volume 0 S:=(intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr ha
  have h:AbsolutelyContinuousOnInterval (weight a) 0 S:=
    IntegratedGronwall.absolutelyContinuous_exp (hi.absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp)).neg
  exact h.continuousOn.mono Icc_subset_uIcc

theorem continuous {E:Type*} [SeminormedAddCommGroup E] {S:ℝ} {a:ℝ→ℝ} {f:ℝ→E}
    (hS:0≤S) (ha:IntegrableOn a (Icc 0 S)) (hf:ContinuousOn f (Icc 0 S)):
    ContinuousOn (fun s=>(weightedNorm a s f:ℝ)) (Icc 0 S) := by
  exact ((continuous_subtype_val.comp continuous_real_toNNReal).comp_continuousOn (running ((weight_continuous hS ha).mul hf.norm)))

theorem at_zero {E:Type*} [SeminormedAddCommGroup E] (a:ℝ→ℝ) (f:ℝ→E):
    (weightedNorm a 0 f:ℝ)=‖f 0‖:=by
  simp only [weightedNorm,Icc_self,image_singleton,csSup_singleton,weight,intervalIntegral.integral_same,
    neg_zero,Real.exp_zero,one_mul,Real.coe_toNNReal _ (norm_nonneg _)]

theorem weight_eq {S:ℝ} {a b:ℝ→ℝ} (hab:EqOn a b (Icc 0 S)):
    EqOn (weight a) (weight b) (Icc 0 S) := by
  intro v hv
  unfold weight
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hv.1]
  exact hab.mono (Icc_subset_Icc le_rfl hv.2)

theorem congr {E:Type*} [SeminormedAddCommGroup E] {S:ℝ} {a b:ℝ→ℝ} {f g:ℝ→E}
    (hab:EqOn a b (Icc 0 S)) (hfg:EqOn f g (Icc 0 S)):
    weightedNorm a S f=weightedNorm b S g := by
  unfold weightedNorm
  rw [Set.image_congr (show EqOn (fun s=>weight a s*‖f s‖) (fun s=>weight b s*‖g s‖) (Icc 0 S) from
    fun s hs=>congrArg₂ (·*·) (weight_eq hab hs) (congrArg _ (hfg hs)))]

end EulerLean.Patch.BootstrapRunningWeightedNorm

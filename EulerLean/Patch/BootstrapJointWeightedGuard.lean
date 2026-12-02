import EulerLean.Patch.BootstrapStrictAuxiliaryGuards

/-! The norm in (5.24) is the attained weighted supremum of the sum
of the five physical errors at one time on the stopped interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapJointWeightedGuard
open Set MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open SourceNormalizationJetsC1 ReceiverMaterialSupremum BootstrapReceiverComponentCaps
open HierarchyQuietSelectedLowerCoordinateC1 ReceiverFineWeightedIntegral ReceiverImpulseWeightedIntegral
open CurrentWeightedDifferenceIntegral

def quantity {q L:ℝ} {N:ℕ} {hq:1<q} (B:BootstrapRegimeComparison.Constants) (h:Pair q L N hq)
    (n:ℕ) (Φ:Phases n) (G:Graphs n) (te s:ℝ) : ℝ :=
  let d:=actualDifference q L te n (tags h) Φ s
  let X:=actualImpulse q L te n (tags h) Φ s
  let E:=coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (time te (tau q L n) s)
  |d.1.2.2|+|d.1.1|+|d.2.1|+‖X‖+E

theorem norm_le {q L te S A M Cevt tol:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants} {Φ:Phases n} {G:Graphs n}
    (hS:0≤S) (hat:At C B h n Φ G te (time te (tau q L n) S))
    (paid:BootstrapStrictAuxiliaryGuards.Bounds C B h A M Cevt tol n Φ G te S):
    let J:=quantity B h n Φ G te
    let a:=rate h te n Φ
    let E:=errors (epsilon q L n) (values B h n Φ G te S)
    (weightedNorm a S J:ℝ)≤A*((epsilon q L n+(eta q L n)^2)*(1+E.1)) ∧
      ∃s∈Icc (0:ℝ) S,(weightedNorm a S J:ℝ)=weight a s*J s ∧
        ∀u∈Icc (0:ℝ) S,weight a u*J u≤weight a s*J s := by
  let D:=actualDifference q L te n (tags h) Φ
  let X:=actualImpulse q L te n (tags h) Φ
  let E:=fun s=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (time te (tau q L n) s)
  let J:=quantity B h n Φ G te
  let a:=rate h te n Φ
  have clock:(time te (tau q L n) S-te)/tau q L n=S:=by
    rw [time,add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos q L n).ne']
  have hi:IntegrableOn a (Icc 0 S):=by simpa only [clock] using hat.2.2.1
  have hD:ContinuousOn D (Icc 0 S):=by simpa only [clock] using hat.2.2.2.1
  have hE:ContinuousOn E (Icc 0 S):=by simpa only [clock] using hat.2.2.2.2.1
  have hX:ContinuousOn X (Icc 0 S):=(continuousOn_const (c:=(positionRatio q L n)⁻¹)).smul hD.snd.snd
  have hc:ContinuousOn J (Icc 0 S):=(((hD.fst.snd.snd.abs.add hD.fst.fst.abs).add hD.snd.fst.abs).add hX.norm).add hE
  have hJ (s:ℝ):0≤J s:=add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (abs_nonneg _)) (norm_nonneg _)) (NNReal.coe_nonneg _)
  have hn (s:ℝ):‖J s‖=J s:=by rw [Real.norm_eq_abs,abs_of_nonneg (hJ s)]
  obtain ⟨s,hs,he,hm⟩:=attained hS hi hc
  have heq:(weightedNorm a S J:ℝ)=weight a s*J s:=by simpa only [hn] using he
  refine ⟨heq.trans_le (paid.2.2.1 s hs),s,hs,heq,?_⟩
  intro u hu
  simpa only [hn,heq] using hm u hu

end EulerLean.Patch.BootstrapJointWeightedGuard

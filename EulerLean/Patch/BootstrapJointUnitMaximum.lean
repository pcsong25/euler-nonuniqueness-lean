import EulerLean.Patch.BootstrapUnweightedReceiverCaps

/-! The joint auxiliary maximum in the unweighted three-row argument is
attained on the original retained chart, including a singleton interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapJointUnitMaximum
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open SourceNormalizationJetsC1 ReceiverFineWeightedIntegral ReceiverMaterialSupremum
open HierarchyQuietSelectedLowerCoordinateC1 BootstrapUnweightedReceiverCaps OriginalUnweightedFineFeedback

theorem attained_on_prefix {q L te S:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants} {Φ:Phases n} {G:Graphs n}
    (h3:3≤q) (hL:Real.log 8≤L) (hS:0≤S)
    (hats:∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) :
    let D:=actualDifference q L te n (tags h) Φ
    let v:=values B h n Φ G te S
    let Y:=sourceY q L B.κ B.Λ te S n (tags h) Φ G
    (∃s∈Icc (0:ℝ) S,(Y:ℝ)=|(D s).1.2.2|+|(D s).1.1|+
      coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (time te (tau q L n) s)) ∧
    (Y:ℝ)≤auxiliary v ∧ (auxiliary v:ℝ)≤3*Y := by
  let D := actualDifference q L te n (tags h) Φ
  let E := fun s=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (time te (tau q L n) s)
  let J := fun s=>|(D s).1.2.2|+|(D s).1.1|+E s
  let Y := sourceY q L B.κ B.Λ te S n (tags h) Φ G
  let v := components q L B.κ B.Λ te S n (tags h) Φ G (fun _=>0)
  have hZeroI : IntegrableOn (fun _:ℝ=>(0:ℝ)) (Icc 0 S) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp intervalIntegrable_const
  have hclock:(time te (tau q L n) S-te)/tau q L n=S:=by
    rw [time,add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos q L n).ne']
  have hat:=hats S ⟨hS,le_rfl⟩
  have hD:ContinuousOn D (Icc 0 S):=by simpa only [hclock] using hat.2.2.2.1
  have hE:ContinuousOn E (Icc 0 S):=by simpa only [hclock] using hat.2.2.2.2.1
  have hJC : ContinuousOn J (Icc (0:ℝ) S) := (hD.fst.snd.snd.abs.add hD.fst.fst.abs).add hE
  have hJ₀ (s : ℝ) : 0 ≤ J s := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (NNReal.coe_nonneg _)
  have hCaps0:=(caps h3 hL hS hats).2
  have hJoint (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : J s ≤ Y := by
    have h := (norm_le_iff hS hZeroI hJC).mp (le_refl (weightedNorm (fun _=>0) S J:ℝ)) s hs
    simpa only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,
      one_mul,Real.norm_eq_abs,abs_of_nonneg (hJ₀ s),Y,sourceY,J,D,E] using h
  obtain ⟨s,hs,hEq,_⟩ := attained hS hZeroI hJC
  refine ⟨⟨s,hs,?_⟩,?_,?_⟩
  · simpa only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,
      one_mul,Real.norm_eq_abs,abs_of_nonneg (hJ₀ s),Y,sourceY,J,D,E] using hEq
  · apply (norm_le_iff hS hZeroI hJC).2
    intro s hs
    obtain ⟨hA,_,hV,_,_,hE,_⟩ := hCaps0 s hs
    have h := add_le_add (add_le_add hV hA) hE
    simpa only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,
      one_mul,Real.norm_eq_abs,abs_of_nonneg (hJ₀ s),auxiliary,NNReal.coe_add] using h.trans_eq (by ring)
  · have hA : (v.action:ℝ) ≤ Y := by
      apply (norm_le_iff hS hZeroI hD.fst.fst).2
      intro s hs
      have h := hJoint s hs
      have he : 0 ≤ E s := NNReal.coe_nonneg _
      simp only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,
        Real.exp_zero,one_mul,Real.norm_eq_abs]
      change |(D s).1.1| ≤ Y
      dsimp only [J] at h
      linarith only [h,he,abs_nonneg (D s).1.2.2]
    have hV : (v.stable:ℝ) ≤ Y := by
      apply (norm_le_iff hS hZeroI hD.fst.snd.snd).2
      intro s hs
      have h := hJoint s hs
      have he : 0 ≤ E s := NNReal.coe_nonneg _
      simp only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,
        Real.exp_zero,one_mul,Real.norm_eq_abs]
      change |(D s).1.2.2| ≤ Y
      dsimp only [J] at h
      linarith only [h,he,abs_nonneg (D s).1.1]
    have hEc : (v.coarse:ℝ) ≤ Y := by
      apply (norm_le_iff hS hZeroI hE).2
      intro s hs
      have h := hJoint s hs
      have he : 0 ≤ E s := NNReal.coe_nonneg _
      simp only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,
        Real.exp_zero,one_mul,Real.norm_eq_abs]
      change |E s| ≤ Y
      rw [abs_of_nonneg he]
      dsimp only [J] at h
      linarith only [h,abs_nonneg (D s).1.1,abs_nonneg (D s).1.2.2]
    change (auxiliary v:ℝ)≤3*Y
    dsimp only [auxiliary,NNReal.coe_add]
    linarith only [hA,hV,hEc]



end EulerLean.Patch.BootstrapJointUnitMaximum

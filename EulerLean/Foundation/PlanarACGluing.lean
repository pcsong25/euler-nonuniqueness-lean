import EulerLean.Euler.PlanarACIntegralEquation

/-!
# Actual planar absolute continuity across a common endpoint

Primary real AC derivative integrability and FTC give the SAME curve's
primitive on both pieces before absolute continuity is transferred.
Real-coordinate CLMs reconstruct the plane curve. No speed, assigned
jet, differentiability, or integrability certificate is supplied.
The joining time and either piece may be degenerate.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.PlanarACGluing
open Set Filter MeasureTheory
open scoped Topology

private theorem ac_congr {E : Type*} [PseudoMetricSpace E] {f g : ℝ → E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (he : EqOn f g (uIcc a b)) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ,hδ,hbound⟩ := hf ε hε
  refine ⟨δ,hδ,?_⟩
  intro B hB hlen
  convert hbound B hB hlen using 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [he (hB.1 i hi).1,he (hB.1 i hi).2]

/-- Real derivative L1 and genuine FTC prove AC on the union of adjacent pieces. -/
theorem real {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {f : ℝ → ℝ}
    (hLeft : AbsolutelyContinuousOnInterval f a c)
    (hRight : AbsolutelyContinuousOnInterval f c b) :
    AbsolutelyContinuousOnInterval f a b := by
  classical
  have hLI : IntegrableOn (deriv f) (Icc a c) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hac).mp hLeft.intervalIntegrable_deriv
  have hRI : IntegrableOn (deriv f) (Icc c b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcb).mp hRight.intervalIntegrable_deriv
  let q : ℝ → ℝ := (Icc a c).indicator (deriv f)+(Icc c b).indicator (deriv f)
  have hq : Integrable q volume :=
    (hLI.integrable_indicator measurableSet_Icc).add (hRI.integrable_indicator measurableSet_Icc)
  have hLeftInt (t : ℝ) (ht : t ∈ Icc a c) :
      (∫ s in a..t,q s)=f t-f a := by
    have hEq : (∫ s in a..t,q s)=∫ s in a..t,deriv f s := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht.1
      intro s hs
      have hsac : s ∈ Icc a c := ⟨hs.1.le,hs.2.le.trans ht.2⟩
      have hsn : s ∉ Icc c b := fun hn => (hs.2.trans_le ht.2).not_ge hn.1
      simp only [q,Pi.add_apply,indicator_of_mem hsac,indicator_of_notMem hsn,add_zero]
    rw [hEq]
    exact (hLeft.mono (by
      simpa only [uIcc_of_le hac,uIcc_of_le ht.1] using Icc_subset_Icc le_rfl ht.2)).integral_deriv_eq_sub
  have hRightInt (t : ℝ) (ht : t ∈ Icc c b) :
      (∫ s in c..t,q s)=f t-f c := by
    have hEq : (∫ s in c..t,q s)=∫ s in c..t,deriv f s := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht.1
      intro s hs
      have hscb : s ∈ Icc c b := ⟨hs.1.le,hs.2.le.trans ht.2⟩
      have hsn : s ∉ Icc a c := fun hn => hs.1.not_ge hn.2
      simp only [q,Pi.add_apply,indicator_of_notMem hsn,indicator_of_mem hscb,zero_add]
    rw [hEq]
    exact (hRight.mono (by
      simpa only [uIcc_of_le hcb,uIcc_of_le ht.1] using Icc_subset_Icc le_rfl ht.2)).integral_deriv_eq_sub
  have hEq (t : ℝ) (ht : t ∈ Icc a b) : f t=f a+∫ s in a..t,q s := by
    by_cases htc : t ≤ c
    · have hh := hLeftInt t ⟨ht.1,htc⟩
      linarith only [hh]
    · have hFirst := hLeftInt c ⟨hac,le_rfl⟩
      have hSecond := hRightInt t ⟨le_of_not_ge htc,ht.2⟩
      have hAdd := intervalIntegral.integral_add_adjacent_intervals
        (hq.intervalIntegrable : IntervalIntegrable q volume a c)
        (hq.intervalIntegrable : IntervalIntegrable q volume c t)
      linarith only [hFirst,hSecond,hAdd]
  have hConst : AbsolutelyContinuousOnInterval (fun _ : ℝ => f a) a b :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => f a)).contDiffOn.absolutelyContinuousOnInterval
  have hPrim := hConst.add
    (hq.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp))
  apply ac_congr hPrim
  intro t ht
  exact (hEq t (by simpa only [uIcc_of_le (hac.trans hcb)] using ht)).symm

/-- Actual real-coordinate AC, followed by fixed CLMs, gives planar gluing. -/
theorem plane {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {f : ℝ → Plane}
    (hLeft : AbsolutelyContinuousOnInterval f a c)
    (hRight : AbsolutelyContinuousOnInterval f c b) :
    AbsolutelyContinuousOnInterval f a b := by
  have hRe := real hac hcb
    (Flow.absolutelyContinuousOnInterval_continuousLinearMap hLeft Complex.reCLM)
    (Flow.absolutelyContinuousOnInterval_continuousLinearMap hRight Complex.reCLM)
  have hIm := real hac hcb
    (Flow.absolutelyContinuousOnInterval_continuousLinearMap hLeft Complex.imCLM)
    (Flow.absolutelyContinuousOnInterval_continuousLinearMap hRight Complex.imCLM)
  have hReC := Flow.absolutelyContinuousOnInterval_continuousLinearMap hRe Complex.ofRealCLM
  have hImC := (Flow.absolutelyContinuousOnInterval_continuousLinearMap hIm Complex.ofRealCLM).const_smul Complex.I
  have hSame : (fun t => Complex.ofRealCLM ((f t).re)+Complex.I • Complex.ofRealCLM ((f t).im))=f := by
    funext t
    simp only [Complex.ofRealCLM_apply,smul_eq_mul]
    rw [mul_comm]
    exact Complex.re_add_im (f t)
  have hSum := hReC.add hImC
  change AbsolutelyContinuousOnInterval
    (fun t => Complex.ofRealCLM ((f t).re)+Complex.I • Complex.ofRealCLM ((f t).im)) a b at hSum
  rwa [hSame] at hSum

/-- The literal piecewise planar curve is AC when its two actual traces match. -/
theorem piecewise {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {f g : ℝ → Plane}
    (hf : AbsolutelyContinuousOnInterval f a c)
    (hg : AbsolutelyContinuousOnInterval g c b) (hJoin : f c=g c) :
    AbsolutelyContinuousOnInterval (fun t => if t ≤ c then f t else g t) a b := by
  classical
  apply plane hac hcb
  · apply ac_congr hf
    intro t ht
    have ht' : t ≤ c := (show t ∈ Icc a c by simpa only [uIcc_of_le hac] using ht).2
    simp only [if_pos ht']
  · apply ac_congr hg
    intro t ht
    have ht' : c ≤ t := (show t ∈ Icc c b by simpa only [uIcc_of_le hcb] using ht).1
    by_cases htc : t ≤ c
    · have he : t=c := le_antisymm htc ht'
      subst t
      simpa only [if_pos le_rfl] using hJoin.symm
    · simp only [if_neg htc]

end EulerLean.PlanarACGluing

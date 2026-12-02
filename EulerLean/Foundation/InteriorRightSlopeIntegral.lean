import EulerLean.Foundation.ClosedIntervalDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-! The finite graph and centroid maxima in the receiver comparison
have upper right slopes in the interior of the common interval. Closed
continuity suffices to recover the integral estimate at either endpoint. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.InteriorRightSlopeIntegral
open Set Filter MeasureTheory
open scoped Topology

/-- A true vector derivative prices the right slope of its norm,
including at points where the vector itself vanishes. -/
theorem norm_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {s A : ℝ} (hf : HasDerivAt f v s) (hA : ‖v‖ ≤ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, (‖f (s+h)‖-‖f s‖)/h ≤ A+ε := by
  have hg : HasDerivAt (fun h => f (s+h)) v 0 := by
    have hAt : HasDerivAt f v (s+id (0:ℝ)) := by simpa only [id_eq,add_zero] using hf
    simpa only [Function.comp_def,id_eq,add_zero,one_smul] using
      hAt.scomp 0 ((hasDerivAt_id (0:ℝ)).const_add s)
  filter_upwards [hg.hasDerivWithinAt.limsup_slope_norm_le (s:=Ioi (0:ℝ))
    (lt_add_of_pos_right ‖v‖ hε),self_mem_nhdsWithin] with h hh hp
  change 0 < h at hp
  have hdiff : (‖f (s+h)‖-‖f s‖)/h < ‖v‖+ε := by
    simpa only [sub_zero,add_zero,Real.norm_eq_abs,abs_of_pos hp,div_eq_mul_inv,mul_comm] using hh
  exact hdiff.le.trans (add_le_add hA le_rfl)

/-- Integrate an interior upper right-slope estimate against a continuous
rate. The real-valued function can be a finite maximum of norms. -/
theorem bound {a b : ℝ} (hab : a ≤ b) {W F : ℝ → ℝ}
    (hW : ContinuousOn W (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hSlope : ∀ x ∈ Ioo a b, ∀ ε > 0,
      ∀ᶠ h : ℝ in 𝓝[>] 0, (W (x+h)-W x)/h ≤ F x+ε) :
    ∀ v ∈ Icc a b, W v ≤ W a + ∫ u in a..v, F u := by
  let P := fun t => ∫ u in a..t, F u
  have hP₀ : P a=0 := intervalIntegral.integral_same
  have hD := ClosedIntervalDerivative.of_integral_eq (f:=P) hab hF
    (fun t _ => by simp only [P,intervalIntegral.integral_same,zero_add])
  have hP : ContinuousOn P (Icc a b) := fun t ht => (hD t ht).continuousWithinAt
  intro v hv
  rcases hv.1.eq_or_lt with he|hv₀
  · subst v
    simp
  have hInt (c : ℝ) (hc : c ∈ Ioo a v) : W v ≤ W c+P v-P c := by
    have hsub : Icc c v ⊆ Icc a b := Icc_subset_Icc hc.1.le hv.2
    apply image_le_of_liminf_slope_right_le_deriv_boundary
      (B:=fun t => W c+P t-P c) (B':=F) (hW.mono hsub) (by simp)
      (((hP.mono hsub).const_add (W c)).sub (continuousOn_const (c:=P c)))
    · intro x hx
      have hi : x ∈ Ioo a b := ⟨hc.1.trans_le hx.1,hx.2.trans_le hv.2⟩
      exact ((((hD x (Ioo_subset_Icc_self hi)).hasDerivAt
        (Icc_mem_nhds hi.1 hi.2)).const_add (W c)).sub_const (P c)).hasDerivWithinAt
    · intro x hx r hr
      have hi : x ∈ Ioo a b := ⟨hc.1.trans_le hx.1,hx.2.trans_le hv.2⟩
      have hshift : Tendsto (fun z : ℝ => z-x) (𝓝[>] x) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_,?_⟩
        · have hcont : ContinuousAt (fun z : ℝ => z-x) x := continuous_id.continuousAt.sub continuousAt_const
          simpa only [sub_self] using hcont.continuousWithinAt (s:=Ioi x) |>.tendsto
        · filter_upwards [self_mem_nhdsWithin] with z hz
          change 0 < z-x
          exact sub_pos.mpr (show x < z from hz)
      apply Filter.Eventually.frequently
      filter_upwards [hshift.eventually (hSlope x hi ((r-F x)/2) (by linarith))] with z hz
      simp only [add_sub_cancel] at hz
      rw [slope_def_field]
      linarith
    · exact ⟨hc.2.le,le_rfl⟩
  have hsub : Ioo a v ⊆ Icc a b := fun x hx => ⟨hx.1.le,hx.2.le.trans hv.2⟩
  have hcl : a ∈ closure (Ioo a v) := by rw [closure_Ioo hv₀.ne]; exact ⟨le_rfl,hv₀.le⟩
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hEnd := ContinuousWithinAt.closure_le (f:=fun _ => W v) hcl continuousWithinAt_const
    ((((hW a ha).mono hsub).add_const (P v)).sub ((hP a ha).mono hsub)) hInt
  change W v ≤ W a+P v-P a at hEnd
  simpa only [hP₀,sub_zero] using hEnd

end EulerLean.InteriorRightSlopeIntegral

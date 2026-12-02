import EulerLean.Foundation.ContinuousSupportStop
import EulerLean.Euler.FlowSupport

/-!
# A genuine local-speed barrier for an absolutely continuous trajectory

Only the speed INSIDE a fixed closed ball is bounded. Actual AC and
a.e. derivative jets give the stopped displacement estimate. Continuity,
the intermediate value theorem and the compact minimum construct a true
first exit; its displacement contradicts rho+U*T<R. Thus no future
containment, global speed bound, integrability of an assigned velocity,
endpoint derivative or supplied exit time is required. The closed interval
may have length zero. No flow-existence or concentration claim is made.
-/

namespace EulerLean.LocalACTrajectoryBarrier

open Set Filter MeasureTheory
open scoped Topology

theorem bound_of_local_speed {f v : ℝ → ℂ} {T ρ R U : ℝ} {c : ℂ}
    (hT : 0 ≤ T) (hρ : 0 ≤ ρ ∧ ρ < R) (hU : 0 ≤ U)
    (hf : AbsolutelyContinuousOnInterval f 0 T) (hinit : ‖f 0 - c‖ ≤ ρ)
    (hderiv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt f (v t) t)
    (hspeed : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      f t ∈ Metric.closedBall c R → ‖v t‖ ≤ U)
    (hsmall : ρ + U * T < R) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖f t - f 0‖ ≤ U * t ∧ ‖f t - c‖ ≤ ρ + U * t ∧ ρ + U * t < R := by
  have hprefix (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T)
      (hinside : ∀ q ∈ Ioo (0 : ℝ) s, f q ∈ Metric.closedBall c R) :
      ‖f s - f 0‖ ≤ U * s := by
    have hac : AbsolutelyContinuousOnInterval f 0 s := hf.mono (by
      rw [uIcc_of_le hs.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl hs.2)
    have hm : (volume : Measure ℝ).restrict (Ioo 0 s) ≤ volume.restrict (Ioo 0 T) :=
      Measure.restrict_mono (Ioo_subset_Ioo le_rfl hs.2) le_rfl
    have hd : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioo 0 s)),
        HasDerivAt f (v q) q ∧ ‖v q‖ ≤ U := by
      filter_upwards [hderiv.filter_mono (ae_mono hm), hspeed.filter_mono (ae_mono hm),
        ae_restrict_mem measurableSet_Ioo] with q hq hvel hqs
      exact ⟨hq, hvel (hinside q hqs)⟩
    simpa only [sub_zero] using Flow.norm_sub_le_of_ac_ae_hasDerivAt hs.1 hU hac hd
  have hcont : ContinuousOn (fun t => ‖f t - c‖) (Icc (0 : ℝ) T) := by
    have hc : ContinuousOn f (Icc (0 : ℝ) T) := by
      simpa only [uIcc_of_le hT] using hf.continuousOn
    exact (hc.sub continuousOn_const).norm
  have hstay : ∀ t ∈ Icc (0 : ℝ) T, ‖f t - c‖ < R := by
    intro t ht
    by_contra hn
    obtain ⟨s, hs, hcontact, hpast⟩ := ContinuousSupportStop.exists_first_contact
      hT hcont (hinit.trans_lt hρ.2) ⟨t, ht, le_of_not_gt hn⟩
    have hdisp := hprefix s ⟨hs.1.le, hs.2⟩ (by
      intro q hq
      apply Metric.mem_closedBall.mpr
      simpa only [dist_eq_norm] using (hpast q ⟨hq.1.le, hq.2⟩).le)
    have htri := dist_triangle (f s) (f 0) c
    simp only [dist_eq_norm] at htri
    have htime := mul_le_mul_of_nonneg_left hs.2 hU
    linarith only [hcontact, hdisp, htri, hinit, htime, hsmall]
  intro t ht
  have hdisp := hprefix t ht (by
    intro q hq
    apply Metric.mem_closedBall.mpr
    simpa only [dist_eq_norm] using (hstay q ⟨hq.1.le, hq.2.le.trans ht.2⟩).le)
  have htri := dist_triangle (f t) (f 0) c
  simp only [dist_eq_norm] at htri
  refine ⟨hdisp, ?_, ?_⟩
  · linarith only [htri, hdisp, hinit]
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 hU)).trans_lt hsmall

end EulerLean.LocalACTrajectoryBarrier

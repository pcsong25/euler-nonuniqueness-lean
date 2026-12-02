import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Actual L1 convergence controls every prefix integral

Genuine full-interval and section integrability precede the Bochner integral
identities. The norm of each prefix difference is bounded by the ORIGINAL
full-interval L1 error. Its actual convergence proves convergence for every
closed endpoint, including zero, without an assumed primitive limit.
-/

noncomputable section
namespace EulerLean.PrefixIntegralLimit
open Set Filter MeasureTheory
open scoped Topology

theorem integral_tendsto {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T:ℝ} (hT:0≤T) {f:ℕ→ℝ→E} {g:ℝ→E}
    (hf:∀n,Integrable (f n) ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hg:Integrable g ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hL1:Tendsto (fun n↦∫s in Icc 0 T,‖f n s-g s‖) atTop (𝓝 0))
    {t:ℝ} (ht:t∈Icc 0 T) :
    Tendsto (fun n↦∫s in 0..t,f n s) atTop (𝓝 (∫s in 0..t,g s)) := by
  have hfi (n:ℕ):IntervalIntegrable (f n) volume 0 t:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((hf n).mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))
  have hgi:IntervalIntegrable g volume 0 t:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hg.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))
  have hb (n:ℕ):‖(∫s in 0..t,f n s)-(∫s in 0..t,g s)‖≤∫s in Icc 0 T,‖f n s-g s‖:=by
    rw [← intervalIntegral.integral_sub (hfi n) hgi]
    apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    have hi:IntervalIntegrable (fun s↦‖f n s-g s‖) volume 0 T:=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ((hf n).sub hg).norm
    have hm:=intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall (fun s↦norm_nonneg (f n s-g s))) hi
    simpa only [intervalIntegral.integral_of_le hT,integral_Icc_eq_integral_Ioc] using hm
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm] using squeeze_zero (fun _↦norm_nonneg _) hb hL1

end EulerLean.PrefixIntegralLimit

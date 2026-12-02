import EulerLean.Foundation.InteriorRateIntegrability
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Global actual rate L1 from the source sublinear moment estimate

The original moment is required only to be CONTINUOUS on physical
closed time, which follows independently from strong density transport.
Primary real-power continuity and multiplication of an L1 coefficient
by a continuous function on the compact interval give a genuine L1
majorant for a(t)*m(t)^(7/8)+b(t)*m(t). Actual compact-interior rate L1
then supplies measurability before domination yields global rate L1.

No moment derivative, AC, integral equation or global rate integrability
is an incoming premise. The selected-time source inequality and its
coefficient L1 must still be proved by their analytic producers. Source
PDF pp.78--79, the noncircular budget step before endpoint moment FTC.
-/

noncomputable section
namespace EulerLean.Patch.SublinearMomentRateIntegrability
open Set Filter MeasureTheory

theorem integrable_rate {q m a b : ℝ → ℝ} {T : ℝ}
    (hLocal : ∀s∈Ioo (0:ℝ) T,∀t∈Ioo (0:ℝ) T,s<t→
      Integrable q ((volume:Measure ℝ).restrict (Icc s t)))
    (hm : ContinuousOn m (Icc (0:ℝ) T))
    (ha : Integrable a ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hb : Integrable b ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hBound : ∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      |q t|≤a t*(m t)^(7/8:ℝ)+b t*m t) :
    Integrable q ((volume:Measure ℝ).restrict (Icc 0 T)) := by
  have hp : ContinuousOn (fun t=>(m t)^(7/8:ℝ)) (Icc (0:ℝ) T) :=
    (Real.continuous_rpow_const (by norm_num:0≤(7/8:ℝ))).comp_continuousOn hm
  have hF : Integrable (fun t=>a t*(m t)^(7/8:ℝ)+b t*m t)
      ((volume:Measure ℝ).restrict (Icc 0 T)) :=
    (IntegrableOn.mul_continuousOn ha hp isCompact_Icc).add
      (IntegrableOn.mul_continuousOn hb hm isCompact_Icc)
  exact InteriorRateIntegrability.integrable_of_bound hLocal hF
    (by simpa only [Real.norm_eq_abs] using hBound)

end EulerLean.Patch.SublinearMomentRateIntegrability

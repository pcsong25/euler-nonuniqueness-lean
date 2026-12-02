import EulerLean.Foundation.EndpointIntegratedEnergy
import EulerLean.Patch.IntervalScalarTransport

/-!
# Endpoint-safe FTC for a genuinely locally absolutely continuous scalar

The actual local-stream moment may have C1 data only at interior times.
This scalar adapter keeps the missing local-AC fact explicit: the SAME
curve is absolutely continuous on every compact interior interval, has
its genuine prescribed derivative almost everywhere in the open slab,
and is continuous on the closed slab with a genuinely integrable rate.

Primary AC calculus first proves the actual integral equation on compact
interior intervals. The existing endpoint integrated-energy theorem then
extends its two inequalities to both endpoints. The proved closed-time
integral equation supplies absolute continuity by the genuine Bochner
primitive. No endpoint derivative or AC conclusion follows from an AE
jet alone, and no extension of a source field outside physical time is
asserted. Actual transport applications must still derive local AC,
closed moment continuity and rate integrability from their original data.
This is a calculus prerequisite for the source PDF p.78 moment argument,
not a completed transported-moment or manuscript theorem.
-/

noncomputable section
namespace EulerLean.Patch.InteriorScalarTransportFTC
open Set Filter MeasureTheory
open scoped Topology

theorem integral_eq_sub {T : ℝ} (hT : 0 ≤ T) {m g : ℝ → ℝ}
    (hm : ContinuousOn m (Icc 0 T))
    (hlocal : ∀ a ∈ Ioo (0 : ℝ) T, ∀ b ∈ Ioo (0 : ℝ) T, a ≤ b →
      AbsolutelyContinuousOnInterval m a b)
    (hderiv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt m (g t) t)
    (hg : IntervalIntegrable g volume 0 T) :
    ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc a T, ∫ t in a..b, g t = m b - m a := by
  have hInterior (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) T) (b : ℝ)
      (hb : b ∈ Ioo (0 : ℝ) T) (hab : a ≤ b) :
      ∫ t in a..b, g t = m b - m a := by
    have hd : deriv m =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] g := by
      filter_upwards [hderiv.filter_mono (ae_mono (Measure.restrict_mono
        (Ioo_subset_Ioo ha.1.le hb.2.le) le_rfl))] with t ht
      exact ht.deriv
    calc
      _ = ∫ t in Ioo a b, g t := by
        rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      _ = ∫ t in Ioo a b, deriv m t := integral_congr_ae hd.symm
      _ = ∫ t in a..b, deriv m t := by
        rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      _ = _ := (hlocal a ha b hb hab).integral_deriv_eq_sub
  have hzero : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 T := intervalIntegrable_const
  have hupper := EndpointIntegratedEnergy.extend (c := 0) hT hm hzero hg
    (fun a ha b hb hab => by simp only [zero_mul, add_zero]; linarith only [hInterior a ha b hb hab])
  have hlower := EndpointIntegratedEnergy.extend (c := 0) hT hm.neg hzero hg.neg
    (fun a ha b hb hab => by
      simp only [zero_mul, add_zero, Pi.neg_apply, intervalIntegral.integral_neg]
      linarith only [hInterior a ha b hb hab])
  intro a ha b hb
  have hu := hupper a ha b hb
  have hl := hlower a ha b hb
  simp only [zero_mul, add_zero, Pi.neg_apply, intervalIntegral.integral_neg] at hu hl
  linarith only [hu, hl]

theorem closed_regularity {T : ℝ} (hT : 0 ≤ T) {m g : ℝ → ℝ}
    (hm : ContinuousOn m (Icc 0 T))
    (hlocal : ∀ a ∈ Ioo (0 : ℝ) T, ∀ b ∈ Ioo (0 : ℝ) T, a ≤ b →
      AbsolutelyContinuousOnInterval m a b)
    (hderiv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt m (g t) t)
    (hg : Integrable g ((volume : Measure ℝ).restrict (Icc 0 T))) :
    AbsolutelyContinuousOnInterval m 0 T ∧
      ∀ t ∈ Icc (0 : ℝ) T, m t = m 0 + ∫ s in 0..t, g s := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hg
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : m t = m 0 + ∫ s in 0..t, g s := by
    have hh := integral_eq_sub hT hm hlocal hderiv hi 0 ⟨le_rfl, hT⟩ t ht
    linarith only [hh]
  exact ⟨(IntervalScalarTransport.regularity_of_integral_equation hT hg he).1, he⟩

end EulerLean.Patch.InteriorScalarTransportFTC

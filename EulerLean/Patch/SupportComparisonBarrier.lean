import EulerLean.Patch.SupportScale
import EulerLean.Foundation.IntegratedGronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The actual source comparison radius for integrable coefficients

Source: the comparison following (7.9), PDF page 80. This is the literal
polynomial factor times the exponential primitive of k+H. Its absolute
continuity and actual a.e. derivative are derived from real-power and
primitive calculus. Only the coefficient integral, rather than a bound
on the time length or on the pointwise coefficients, controls its size.
The quantitative supersolution inequality is a separate next step.
-/

noncomputable section
namespace EulerLean.Patch.SupportComparisonBarrier

open Set Filter MeasureTheory
open scoped Topology

def radius (Cb D η spre : ℝ) (k H : ℝ → ℝ) (t : ℝ) : ℝ :=
  Cb * SupportScale.polynomialRadius η (spre + t) *
    Real.exp (D * ∫ s in 0..t, k s + H s)

theorem radius_pos {Cb D η spre t : ℝ} {k H : ℝ → ℝ}
    (hCb : 0 < Cb) (hη : 0 < η) (hpre : 0 ≤ spre) (ht : 0 ≤ t) :
    0 < radius Cb D η spre k H t := by
  unfold radius SupportScale.polynomialRadius
  exact mul_pos (mul_pos hCb (mul_pos (Real.rpow_pos_of_pos hη _) (Real.rpow_pos_of_pos (by linarith) _))) (Real.exp_pos _)

theorem absolutelyContinuous_radius {Cb D η spre T : ℝ} {k H : ℝ → ℝ}
    (hT : 0 ≤ T) (hpre : 0 ≤ spre)
    (hi : Integrable (fun t => k t + H t) ((volume : Measure ℝ).restrict (Icc 0 T))) :
    AbsolutelyContinuousOnInterval (radius Cb D η spre k H) 0 T := by
  have hp : ContDiffOn ℝ 1 (fun t : ℝ => (1 + (spre + t)) ^ (2 / 5 : ℝ)) (uIcc 0 T) :=
    (contDiffOn_const.add (contDiffOn_const.add contDiffOn_id)).rpow_const_of_ne (by
      intro t ht
      have ht0 : 0 ≤ t := (show t ∈ Icc (0 : ℝ) T by simpa only [uIcc_of_le hT] using ht).1
      simp only [id_eq]
      linarith)
  have hpoly : AbsolutelyContinuousOnInterval (fun t : ℝ => Cb * (η ^ (2 / 9 : ℝ) * (1 + (spre + t)) ^ (2 / 5 : ℝ))) 0 T :=
    (hp.absolutelyContinuousOnInterval.const_mul _).const_mul _
  have hip : IntervalIntegrable (fun t => k t + H t) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hi
  have hprim := hip.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  exact hpoly.fun_mul (IntegratedGronwall.absolutelyContinuous_exp (hprim.const_mul D))

theorem hasDerivAt_radius {Cb D η spre t : ℝ} {k H : ℝ → ℝ}
    (hpre : 0 ≤ spre) (ht : 0 ≤ t)
    (hi : HasDerivAt (fun x => ∫ s in 0..x, k s + H s) (k t + H t) t) :
    HasDerivAt (radius Cb D η spre k H)
      ((2 / 5 : ℝ) * radius Cb D η spre k H t / (1 + spre + t) +
        D * (k t + H t) * radius Cb D η spre k H t) t := by
  have hb : 0 < 1 + (spre + t) := by linarith
  have hp := (((hasDerivAt_id t).const_add spre).const_add 1).rpow_const
    (p := (2 / 5 : ℝ)) (Or.inl hb.ne')
  have hd := ((hp.const_mul (η ^ (2 / 9 : ℝ))).const_mul Cb).mul ((hi.const_mul D).exp)
  convert! hd using 1
  dsimp only [radius, SupportScale.polynomialRadius, id_eq]
  rw [Real.rpow_sub hb, Real.rpow_one]
  ring

/-- ONE conull time set carries the actual barrier derivative, with no
continuity assumption on k or H. -/
theorem ae_hasDerivAt_radius {Cb D η spre T : ℝ} {k H : ℝ → ℝ}
    (hT : 0 ≤ T) (hpre : 0 ≤ spre)
    (hi : Integrable (fun t => k t + H t) ((volume : Measure ℝ).restrict (Icc 0 T))) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (radius Cb D η spre k H)
        ((2 / 5 : ℝ) * radius Cb D η spre k H t / (1 + spre + t) +
          D * (k t + H t) * radius Cb D η spre k H t) t := by
  have hip : IntervalIntegrable (fun t => k t + H t) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hi
  filter_upwards [IntegratedGronwall.ae_hasDerivAt_primitive hT hip,
    ae_restrict_mem measurableSet_Ioo] with t ht htm
  exact hasDerivAt_radius hpre htm.1.le ht

/-- The actual primitive is nonnegative and bounded by the supplied
source integral budget on every subinterval. -/
theorem primitive_bounds {k H : ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hi : Integrable (fun t => k t + H t) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hnn : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ k t + H t)
    (hbudget : (∫ s in 0..T, k s + H s) ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    0 ≤ (∫ s in 0..t, k s + H s) ∧ (∫ s in 0..t, k s + H s) ≤ M := by
  have hip : IntervalIntegrable (fun t => k t + H t) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hi
  have hnn' : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Icc 0 t)), 0 ≤ k s + H s :=
    hnn.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))
  refine ⟨intervalIntegral.integral_nonneg_of_ae_restrict ht.1 hnn', ?_⟩
  exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (hnn.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))) hip).trans hbudget

/-- Actual coefficient budgets bound the entire exponential uniformly
in physical time. The lower polynomial comparison is also retained. -/
theorem radius_bounds {Cb D η spre T M : ℝ} {k H : ℝ → ℝ}
    (hT : 0 ≤ T) (hCb : 0 ≤ Cb) (hD : 0 ≤ D) (hη : 0 < η) (hpre : 0 ≤ spre)
    (hi : Integrable (fun t => k t + H t) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hnn : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ k t + H t)
    (hbudget : (∫ s in 0..T, k s + H s) ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Cb * SupportScale.polynomialRadius η (spre + t) ≤ radius Cb D η spre k H t ∧
      radius Cb D η spre k H t ≤
        Cb * SupportScale.polynomialRadius η (spre + t) * Real.exp (D * M) := by
  have hp := primitive_bounds hT hi hnn hbudget ht
  have hpoly : 0 ≤ Cb * SupportScale.polynomialRadius η (spre + t) := by
    unfold SupportScale.polynomialRadius
    exact mul_nonneg hCb (mul_nonneg (Real.rpow_nonneg hη.le _) (Real.rpow_nonneg (by linarith [ht.1]) _))
  constructor
  · exact (le_mul_of_one_le_right hpoly (Real.one_le_exp_iff.mpr (mul_nonneg hD hp.1)))
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp.2 hD)) hpoly

/-- ONE core threshold precedes all intervals, elapsed times and actual
integrable coefficient functions having the fixed budget M. -/
theorem exists_threshold {Cb D M stop : ℝ} (hCb : 0 ≤ Cb) (hD : 0 ≤ D) (hstop : 0 < stop) :
    ∃ η₀ > 0, η₀ < 1 ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ T spre : ℝ, 0 ≤ T → 0 ≤ spre → spre + T ≤ η ^ (-1 / 2 : ℝ) →
        ∀ k H : ℝ → ℝ,
        Integrable (fun t => k t + H t) ((volume : Measure ℝ).restrict (Icc 0 T)) →
        (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ k t + H t) →
        (∫ s in 0..T, k s + H s) ≤ M →
        ∀ t ∈ Icc (0 : ℝ) T, radius Cb D η spre k H t < stop := by
  obtain ⟨η₀, hη₀, hη01, hsmall⟩ := SupportScale.exists_threshold
    (mul_nonneg hCb (Real.exp_nonneg (D * M))) hstop
  refine ⟨η₀, hη₀, hη01, ?_⟩
  intro η hη hηη T spre hT hpre htime k H hi hnn hbudget t ht
  have hr := (radius_bounds hT hCb hD hη hpre hi hnn hbudget ht).2
  exact hr.trans_lt (by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      hsmall η hη hηη (spre + t) (by linarith [ht.1]) (by linarith [ht.2]))

theorem radius_initial (Cb D η spre : ℝ) (k H : ℝ → ℝ) :
    radius Cb D η spre k H 0 = Cb * SupportScale.polynomialRadius η spre := by
  simp only [radius, add_zero, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one]

/-- The polynomial contact scale is at least the core size. Combined
with rho's proved upper comparability, a suitable Cb makes every positive
barrier contact a genuine off-center kernel point with norm at least eta. -/
theorem core_le_polynomialRadius {η elapsed : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (he : 0 ≤ elapsed) :
    η ≤ SupportScale.polynomialRadius η elapsed := by
  have heta : η ≤ η ^ (2 / 9 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hη hη1 (by norm_num : (2 / 9 : ℝ) ≤ 1)
  exact heta.trans (le_mul_of_one_le_right (Real.rpow_nonneg hη.le _)
    (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ 1 + elapsed) (by norm_num : (0 : ℝ) ≤ 2 / 5)))

end EulerLean.Patch.SupportComparisonBarrier

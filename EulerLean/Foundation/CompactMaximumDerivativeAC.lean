import EulerLean.Foundation.CompactMaximumAC
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Genuine compact-maximum AC from a common integrable derivative bound

Source: the compact transported-support argument, PDF page 80. Each
actual label path is AC, and ONE conull time set bounds the derivatives
for ALL labels by one integrable function. Genuine per-label FTC gives
uniform increments controlled by its actual primitive; compact maximum
AC follows from the preceding primary epsilon-delta proof. Physical
characteristics and adapted tests must still discharge these inputs.
-/

noncomputable section
namespace EulerLean.CompactMaximumDerivativeAC

open Set Filter MeasureTheory CompactMaximumAC

theorem uniform_increment_bound {E : Type*} {F : ℝ → E → ℝ} {K : Set E} {T : ℝ}
    (hT : 0 ≤ T) (hF : ∀ x ∈ K, AbsolutelyContinuousOnInterval (fun t => F t x) 0 T)
    {g : ℝ → ℝ} (hg : Integrable g ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      ∀ x ∈ K, |deriv (fun s => F s x) t| ≤ g t) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ K,
      |F s x - F t x| ≤ |(∫ v in 0..s, g v) - ∫ v in 0..t, g v| := by
  have hgi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hg
  have hD' : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      ∀ x ∈ K, |deriv (fun s => F s x) t| ≤ g t := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hD
  have hord (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T)
      (hst : s ≤ t) (x : E) (hx : x ∈ K) :
      |F t x - F s x| ≤ |(∫ v in 0..t, g v) - ∫ v in 0..s, g v| := by
    have hsu : s ∈ uIcc (0 : ℝ) T := by simpa only [uIcc_of_le hT] using hs
    have htu : t ∈ uIcc (0 : ℝ) T := by simpa only [uIcc_of_le hT] using ht
    have hsub := uIcc_subset_uIcc hsu htu
    have hac := (hF x hx).mono hsub
    have hgb := hgi.mono_set hsub
    have hb : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Icc s t)),
        |deriv (fun w => F w x) v| ≤ g v :=
      (hD'.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc hs.1 ht.2) le_rfl))).mono
        (fun _ hv => hv x hx)
    calc
      _ = |∫ v in s..t, deriv (fun w => F w x) v| := by rw [hac.integral_deriv_eq_sub]
      _ ≤ ∫ v in s..t, |deriv (fun w => F w x) v| := intervalIntegral.abs_integral_le_integral_abs hst
      _ ≤ ∫ v in s..t, g v :=
        intervalIntegral.integral_mono_ae_restrict hst hac.intervalIntegrable_deriv.abs hgb hb
      _ = (∫ v in 0..t, g v) - ∫ v in 0..s, g v :=
        (intervalIntegral.integral_interval_sub_left (hgi.mono_set (uIcc_subset_uIcc_left htu))
          (hgi.mono_set (uIcc_subset_uIcc_left hsu))).symm
      _ ≤ _ := le_abs_self _
  intro s hs t ht x hx
  rcases le_total s t with hst | hts
  · simpa only [abs_sub_comm] using hord s hs t ht hst x hx
  · exact hord t ht s hs hts x hx

/-- The maximum's AC is proved from actual label AC and one common
integrable derivative bound, with no differentiation of a chosen maximizer. -/
theorem absolutelyContinuous_maximum {E : Type*} [TopologicalSpace E]
    {F : ℝ → E → ℝ} {K : Set E} {T : ℝ} (hT : 0 ≤ T)
    (hK : IsCompact K) (hne : K.Nonempty)
    (hcont : ∀ t ∈ Icc (0 : ℝ) T, ContinuousOn (F t) K)
    (hF : ∀ x ∈ K, AbsolutelyContinuousOnInterval (fun t => F t x) 0 T)
    {g : ℝ → ℝ} (hg : Integrable g ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      ∀ x ∈ K, |deriv (fun s => F s x) t| ≤ g t) :
    AbsolutelyContinuousOnInterval (maximum F K) 0 T := by
  have hgi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hg
  apply CompactMaximumAC.absolutelyContinuous_maximum (G := fun t => ∫ v in 0..t, g v) hK hne
    (fun t ht => hcont t (by simpa only [uIcc_of_le hT] using ht))
    (hgi.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  intro s hs t ht x hx
  exact uniform_increment_bound hT hF hg hD s (by simpa only [uIcc_of_le hT] using hs)
    t (by simpa only [uIcc_of_le hT] using ht) x hx

end EulerLean.CompactMaximumDerivativeAC

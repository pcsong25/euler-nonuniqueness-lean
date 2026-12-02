import EulerLean.Patch.CompactLabelScalarMaximum
import EulerLean.Patch.PositiveAdaptedMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Positive-root calculus for genuine compact scalar maxima

The smooth adapted even power may vanish at labels at the center. Its
ACTUAL compact maximum, however, is positive once the positive physical
moment is bounded above by that maximum. Continuity on the compact time
interval then gives one positive lower bound; true C1 root calculus on
that positive interval proves radius-maximum AC. No scalar regularity at
the center or quantitative eta-dependent lower bound is asserted.
-/

noncomputable section
namespace EulerLean.Patch.PositiveScalarMaximum

open Set Filter MeasureTheory
open scoped Topology

theorem exists_pos_lower_bound {M : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hM : AbsolutelyContinuousOnInterval M 0 T)
    (hpos : ∀ t ∈ Icc (0 : ℝ) T, 0 < M t) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) T, δ ≤ M t := by
  exact isCompact_Icc.exists_forall_le'
    (by simpa only [uIcc_of_le hT] using hM.continuousOn) hpos

/-- The positive lower bound is DERIVED from genuine compact-time
continuity. The actual real power is Lipschitz on its resulting range. -/
theorem absolutelyContinuous_rpow_of_pos {M : ℝ → ℝ} {T p : ℝ} (hT : 0 ≤ T)
    (hM : AbsolutelyContinuousOnInterval M 0 T)
    (hpos : ∀ t ∈ Icc (0 : ℝ) T, 0 < M t) :
    AbsolutelyContinuousOnInterval (fun t => M t ^ p) 0 T := by
  obtain ⟨δ, hδ, hLower⟩ := exists_pos_lower_bound hT hM hpos
  obtain ⟨B, hUpper⟩ := isCompact_uIcc.exists_bound_of_continuousOn hM.continuousOn
  have hroot : ContDiffOn ℝ 1 (fun x : ℝ => x ^ p) (Icc δ B) :=
    contDiffOn_id.rpow_const_of_ne (fun x hx => (hδ.trans_le hx.1).ne')
  obtain ⟨L, hLip⟩ := hroot.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  apply RadialMomentRate.ac_comp_lipschitzOn hM hLip
  intro t ht
  exact ⟨hLower t (by simpa only [uIcc_of_le hT] using ht),
    (le_abs_self (M t)).trans (by simpa only [Real.norm_eq_abs] using hUpper t ht)⟩

/-- Actual compact attainment and monotonicity prove equality of the
maximum power and the power of the actual maximum. Zero labels are allowed. -/
theorem maximum_pow {A : Type*} [TopologicalSpace A] {f : ℝ → A → ℝ} {K : Set A}
    (hK : IsCompact K) (hne : K.Nonempty) {t : ℝ} (hf : ContinuousOn (f t) K)
    (hnonneg : ∀ x ∈ K, 0 ≤ f t x) (n : ℕ) :
    CompactMaximumAC.maximum (fun s x => f s x ^ n) K t = (CompactMaximumAC.maximum f K t) ^ n := by
  obtain ⟨x, hx, hmax⟩ := CompactMaximumAC.maximum_attained hK hne hf
  obtain ⟨y, hy, hpmax⟩ := CompactMaximumAC.maximum_attained (F := fun s x => f s x ^ n) hK hne (hf.pow n)
  apply le_antisymm
  · rw [← hpmax]
    exact pow_le_pow_left₀ (hnonneg y hy) (CompactMaximumAC.le_maximum hK hf hy) n
  · rw [← hmax]
    exact CompactMaximumAC.le_maximum (F := fun s x => f s x ^ n) hK (hf.pow n) hx

theorem maximum_eq_root_maximum_pow {A : Type*} [TopologicalSpace A]
    {f : ℝ → A → ℝ} {K : Set A} (hK : IsCompact K) (hne : K.Nonempty) {t : ℝ}
    (hf : ContinuousOn (f t) K) (hnonneg : ∀ x ∈ K, 0 ≤ f t x) {n : ℕ} (hn : 0 < n) :
    CompactMaximumAC.maximum f K t =
      (CompactMaximumAC.maximum (fun s x => f s x ^ n) K t) ^ (1 / (n : ℝ)) := by
  rw [maximum_pow hK hne hf hnonneg n]
  obtain ⟨x, hx, hmax⟩ := CompactMaximumAC.maximum_attained hK hne hf
  have hmax0 : 0 ≤ CompactMaximumAC.maximum f K t := by rw [← hmax]; exact hnonneg x hx
  simpa only [one_div] using (Real.pow_rpow_inv_natCast hmax0 hn.ne').symm

/-- Smooth-power maximum AC and its genuine strict positivity imply
radius-maximum AC. Positivity of each individual label is NOT required. -/
theorem absolutelyContinuous_maximum_of_positive_power {A : Type*} [TopologicalSpace A]
    {f : ℝ → A → ℝ} {K : Set A} {T : ℝ} (hT : 0 ≤ T) (hK : IsCompact K) (hne : K.Nonempty)
    (hf : ∀ t ∈ Icc (0 : ℝ) T, ContinuousOn (f t) K)
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ K, 0 ≤ f t x) {n : ℕ} (hn : 0 < n)
    (hAC : AbsolutelyContinuousOnInterval (CompactMaximumAC.maximum (fun s x => f s x ^ n) K) 0 T)
    (hpos : ∀ t ∈ Icc (0 : ℝ) T, 0 < CompactMaximumAC.maximum (fun s x => f s x ^ n) K t) :
    AbsolutelyContinuousOnInterval (CompactMaximumAC.maximum f K) 0 T := by
  have hroot := absolutelyContinuous_rpow_of_pos (p := 1 / (n : ℝ)) hT hAC hpos
  rw [absolutelyContinuousOnInterval_iff] at hroot ⊢
  intro ε hε
  obtain ⟨δ, hδ, hcontrol⟩ := hroot ε hε
  refine ⟨δ, hδ, ?_⟩
  intro intervals hinter hlen
  have heq (j : ℕ) (hj : j ∈ Finset.range intervals.1) :
      dist (CompactMaximumAC.maximum f K (intervals.2 j).1) (CompactMaximumAC.maximum f K (intervals.2 j).2) =
        dist ((CompactMaximumAC.maximum (fun s x => f s x ^ n) K (intervals.2 j).1) ^ (1 / (n : ℝ)))
          ((CompactMaximumAC.maximum (fun s x => f s x ^ n) K (intervals.2 j).2) ^ (1 / (n : ℝ))) := by
    have h1 : (intervals.2 j).1 ∈ Icc (0 : ℝ) T := by simpa only [uIcc_of_le hT] using (hinter.1 j hj).1
    have h2 : (intervals.2 j).2 ∈ Icc (0 : ℝ) T := by simpa only [uIcc_of_le hT] using (hinter.1 j hj).2
    rw [maximum_eq_root_maximum_pow hK hne (hf _ h1) (hnonneg _ h1) hn,
      maximum_eq_root_maximum_pow hK hne (hf _ h2) (hnonneg _ h2) hn]
  simpa only [Finset.sum_congr rfl heq] using hcontrol intervals hinter hlen

/-- Genuine local continuity on the compact label set suffices for
weighted integrability, even if the scalar is arbitrary elsewhere.
Actual unit mass then bounds its weighted mean by its attained maximum. -/
theorem integral_le_maximum {F : ℝ → Plane → ℝ} {K : Set Plane}
    (hK : IsCompact K) {t : ℝ} (hF : ContinuousOn (F t) K)
    {μ : Plane → ℝ} (h1 : MemLp μ 1 volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (hmass : (∫ x : Plane, μ x) = 1)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ K → μ x = 0) :
    Integrable (fun x : Plane => μ x * F t x) volume ∧
      (∫ x : Plane, μ x * F t x) ≤ CompactMaximumAC.maximum F K t := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF
  let C := max 0 B
  have hInd : AEStronglyMeasurable (K.indicator (F t)) volume :=
    (aestronglyMeasurable_indicator_iff hK.measurableSet).mpr
      (hF.aestronglyMeasurable hK.measurableSet)
  have hIndBound (x : Plane) : ‖K.indicator (F t) x‖ ≤ C := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact (hB x hx).trans (le_max_right _ _)
    · rw [indicator_of_notMem hx, norm_zero]
      exact le_max_left _ _
  have hiInd : Integrable (fun x : Plane => μ x * K.indicator (F t) x) volume := by
    apply ((memLp_one_iff_integrable.mp h1).norm.const_mul C).mono' (h1.aestronglyMeasurable.mul hInd)
    filter_upwards [] with x
    change ‖μ x * K.indicator (F t) x‖ ≤ C * ‖μ x‖
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hIndBound x) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hi : Integrable (fun x : Plane => μ x * F t x) volume := hiInd.congr (by
    filter_upwards [hs] with x hx
    by_cases hxin : x ∈ K
    · rw [indicator_of_mem hxin]
    · rw [hx hxin, zero_mul, zero_mul])
  refine ⟨hi, ?_⟩
  have hle := integral_mono_ae hi ((memLp_one_iff_integrable.mp h1).mul_const (CompactMaximumAC.maximum F K t)) (by
    filter_upwards [hpos, hs] with x hpx hsx
    by_cases hx : x ∈ K
    · exact mul_le_mul_of_nonneg_left (CompactMaximumAC.le_maximum hK hF hx) hpx
    · rw [hsx hx, zero_mul, zero_mul])
  simpa only [integral_mul_const, hmass, one_mul] using hle

end EulerLean.Patch.PositiveScalarMaximum

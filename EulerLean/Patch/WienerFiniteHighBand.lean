/-
Actual symmetric finite high-band projection for source PDF86 Galerkin work.
The band is2<=|m|<=N; existing genuine finite coordinate projections prove
its finite-dimensional range. Every truncated weighted series is genuinely
summable before embedding. The projection has norm<=1 and gains one order
with bound(N+1) on the SAME physical coefficients; reflection is preserved.
No Galerkin trajectory, centroid equation or contour evolution is assumed.
-/
import EulerLean.Patch.WienerRadiusCompact
import EulerLean.Patch.WienerReality

noncomputable section
namespace EulerLean.Patch.WienerFiniteHighBand
open Set WeightedWienerSpace WienerProjections FourierAnalyticTail WienerRadiusCompact CircularMultiplier
local notation "E" => Space ℤ

def band (N : ℕ) : Finset ℤ := (frequencySet N).filter (fun m => 2≤|(m:ℝ)|)

theorem mem_band_iff (N : ℕ) (m : ℤ) : m∈band N ↔ 2≤|(m:ℝ)| ∧ |(m:ℝ)|≤N := by
  constructor
  · intro hm
    have hh := Finset.mem_filter.mp hm
    exact ⟨hh.2,abs_le_of_mem_frequencySet hh.1⟩
  · intro hm
    apply Finset.mem_filter.mpr
    refine ⟨?_,hm.1⟩
    by_contra hn
    exact not_lt_of_ge hm.2 (abs_lt_of_not_mem_frequencySet hn)

theorem mem_band_neg (N : ℕ) (m : ℤ) : -m∈band N ↔ m∈band N := by
  rw [mem_band_iff,mem_band_iff]
  simp only [Int.cast_neg,abs_neg]

def projection (N : ℕ) : E →L[ℂ] E := finiteProjection (band N)

theorem projection_apply (N : ℕ) (g : E) : projection N g=mask (band N:Set ℤ) g := by
  rw [projection,finiteProjection_eq_mask,operator_apply]

theorem norm_projection_le (N : ℕ) (g : E) : ‖projection N g‖≤‖g‖ := by
  rw [projection_apply]
  exact norm_mask_le _ _

theorem projection_idempotent (N : ℕ) (g : E) : projection N (projection N g)=projection N g := by
  rw [projection_apply,projection_apply,mask_idempotent]

theorem projection_low (N : ℕ) (g : E) : low (projection N g)=0 := by
  rw [projection_apply]
  change mask lowSet (mask (band N:Set ℤ) g)=0
  rw [mask_inter]
  have he : lowSet∩(band N:Set ℤ)=∅ := by
    ext m
    constructor
    · intro hm
      have hb := (mem_band_iff N m).mp hm.2
      exact ((mem_high_iff m).mpr hb.1) hm.1
    · intro hm
      exact False.elim hm
  rw [he,mask_empty]


theorem finiteDimensional_range (N : ℕ) : FiniteDimensional ℂ (projection N).toLinearMap.range :=
  finiteDimensional_range_finiteProjection (band N)

def truncate (N : ℕ) (F : ℤ → ℂ) : ℤ → ℂ := (band N:Set ℤ).indicator F

theorem coefficients_projection (ρ : ℝ) (k N : ℕ) (g : E) :
    coefficients (weight ρ k) (projection N g)=truncate N (coefficients (weight ρ k) g) := by
  rw [projection_apply,coefficients_mask]
  rfl

theorem truncate_sub (N : ℕ) (F G : ℤ → ℂ) : truncate N (F-G)=truncate N F-truncate N G := by
  funext m
  by_cases hm : m∈band N <;> simp [truncate,hm]

theorem truncate_idempotent (N : ℕ) (F : ℤ → ℂ) : truncate N (truncate N F)=truncate N F := by
  funext m
  by_cases hm : m∈band N <;> simp [truncate,hm]

theorem truncate_summable (ρ : ℝ) (k N : ℕ) (F : ℤ → ℂ) :
    Summable (fun m => weight ρ k m*‖truncate N F m‖) := by
  have hz : ∀ m∉band N, weight ρ k m*‖truncate N F m‖=0 := by
    intro m hm
    simp [truncate,hm]
  exact summable_of_ne_finset_zero hz

theorem truncate_weighted (ρ : ℝ) (k N : ℕ) {F : ℤ → ℂ}
    (hF : Summable (fun m => weight ρ k m*‖F m‖)) :
    wienerNorm ρ k (truncate N F)≤wienerNorm ρ k F := by
  apply Summable.tsum_le_tsum _ (truncate_summable ρ k N F) hF
  intro m
  exact mul_le_mul_of_nonneg_left (norm_indicator_le_norm_self F m) (weight_pos ρ k m).le

theorem projection_gain (ρ : ℝ) (N : ℕ) (g : E) :
    Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) (projection N g) m‖) ∧
      wienerNorm ρ 2 (coefficients (weight ρ 1) (projection N g))≤(N+1:ℝ)*‖g‖ := by
  have he := coefficients_projection ρ 1 N g
  have h2 := truncate_summable ρ 2 N (coefficients (weight ρ 1) g)
  rw [← he] at h2
  have h1 := summable_coefficients (weight_pos ρ 1) (projection N g)
  have hp (m : ℤ) : weight ρ 2 m*‖coefficients (weight ρ 1) (projection N g) m‖≤
      (N+1:ℝ)*(weight ρ 1 m*‖coefficients (weight ρ 1) (projection N g) m‖) := by
    by_cases hm : m∈band N
    · have ha := ((mem_band_iff N m).mp hm).2
      have hw : weight ρ 2 m≤(N+1:ℝ)*weight ρ 1 m := by
        have hh := mul_le_mul_of_nonneg_right (by linarith only [ha] : 1+|(m:ℝ)|≤(N+1:ℝ)) (weight_pos ρ 1 m).le
        simpa only [weight,pow_two,pow_one,mul_assoc] using hh
      exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans_eq (by ring)
    · have hz : coefficients (weight ρ 1) (projection N g) m=0 := by rw [he]; simp [truncate,hm]
      simp only [hz,norm_zero,mul_zero,le_refl]
  have hb := Summable.tsum_le_tsum hp h2 (h1.mul_left (N+1:ℝ))
  rw [h1.tsum_mul_left,← norm_eq_weighted_sum (weight_pos ρ 1) (projection N g)] at hb
  exact ⟨h2,hb.trans (mul_le_mul_of_nonneg_left (norm_projection_le N g) (by positivity))⟩

theorem projection_reflection (N : ℕ) (g : E) :
    WienerReality.reality (projection N g)=projection N (WienerReality.reality g) := by
  rw [projection_apply,projection_apply,WienerReality.mask_reflection]
  congr 1
  ext m
  exact mem_band_neg N m

theorem truncate_reality (N : ℕ) {F : ℤ → ℂ} (hr : ∀ m, F (-m)=star (F m)) (m : ℤ) :
    truncate N F (-m)=star (truncate N F m) := by
  by_cases hm : m∈band N
  · have hnm := (mem_band_neg N m).mpr hm
    simp only [truncate,indicator_of_mem hm,indicator_of_mem hnm,hr]
  · have hnm : -m∉band N := fun h => hm ((mem_band_neg N m).mp h)
    simp only [truncate,indicator_of_notMem hm,indicator_of_notMem hnm,star_zero]

end EulerLean.Patch.WienerFiniteHighBand

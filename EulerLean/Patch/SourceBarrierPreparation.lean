import EulerLean.Patch.SupportComparisonBarrier

/-!
# Explicit source barrier and clip preparation

Source: the comparison following (7.9), PDF page 80. One explicit Cbar
dominates the core-contact and initial-radius constants. The literal
barrier's proved primitive/budget bounds then give the contact threshold,
one positive clip and the raw-radius conversion. Coefficient integrability,
nonnegativity and the integral budget are explicit data. Supersolution
and actual support comparison are separate steps.
-/

noncomputable section
namespace EulerLean.Patch.SourceBarrierPreparation

open Set Filter MeasureTheory
open scoped Topology

def coefficient (Cinit : ℝ) : ℝ := 1 + Real.exp 1 * (Cinit + 1)

theorem coefficient_bounds {Cinit : ℝ} (hCinit : 0 ≤ Cinit) :
    1 ≤ coefficient Cinit ∧ Real.exp 1 ≤ coefficient Cinit ∧
      Real.exp 1 * Cinit ≤ coefficient Cinit := by
  have he := Real.exp_pos (1 : ℝ)
  have hp := mul_nonneg he.le hCinit
  dsimp only [coefficient]
  constructor
  · nlinarith only [he, hp]
  constructor <;> nlinarith only [he, hp]

theorem clip_bounds {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    0 < η / 2 ∧ η / 2 ≤ 1 := ⟨half_pos hη, by linarith⟩

/-- Every contact is a genuine eta-sized kernel point after the proved
rho comparison. The same budget bounds the whole exponential and gives
the raw-radius upper coefficient, uniformly before every physical time. -/
theorem barrier_bounds {Cinit D η spre T M : ℝ} {k H : ℝ → ℝ}
    (hCinit : 0 ≤ Cinit) (hD : 0 ≤ D) (hη : 0 < η) (hη1 : η ≤ 1)
    (hpre : 0 ≤ spre) (hT : 0 ≤ T)
    (hi : Integrable (fun t => k t + H t) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hnn : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ k t + H t)
    (hbudget : (∫ s in 0..T, k s + H s) ≤ M) :
    ∀ t ∈ Icc (0 : ℝ) T,
      Real.exp 1 * η ≤ SupportComparisonBarrier.radius (coefficient Cinit) D η spre k H t ∧
      η / 2 ≤ SupportComparisonBarrier.radius (coefficient Cinit) D η spre k H t ∧
      Real.exp 1 * SupportComparisonBarrier.radius (coefficient Cinit) D η spre k H t ≤
        (Real.exp 1 * coefficient Cinit * Real.exp (D * M)) * SupportScale.polynomialRadius η (spre + t) := by
  have hCb := coefficient_bounds hCinit
  intro t ht
  have hcore := SupportComparisonBarrier.core_le_polynomialRadius hη hη1 (add_nonneg hpre ht.1)
  have hpoly0 : 0 ≤ SupportScale.polynomialRadius η (spre + t) := hη.le.trans hcore
  have hb := SupportComparisonBarrier.radius_bounds hT (zero_le_one.trans hCb.1) hD hη hpre hi hnn hbudget ht
  have hcontact : Real.exp 1 * η ≤ SupportComparisonBarrier.radius (coefficient Cinit) D η spre k H t :=
    (mul_le_mul_of_nonneg_left hcore (Real.exp_nonneg 1)).trans
      ((mul_le_mul_of_nonneg_right hCb.2.1 hpoly0).trans hb.1)
  have hclip : η / 2 ≤ SupportComparisonBarrier.radius (coefficient Cinit) D η spre k H t := by
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
    exact (show η / 2 ≤ η by linarith).trans ((le_mul_of_one_le_left hη.le he).trans hcontact)
  exact ⟨hcontact, hclip,
    (mul_le_mul_of_nonneg_left hb.2 (Real.exp_nonneg 1)).trans_eq (by ring)⟩

theorem strict_raw_bound {Rbar Rstop : ℝ} (hbar : Rbar < Rstop / (2 * Real.exp 1)) :
    Real.exp 1 * Rbar < Rstop / 2 := by
  calc
    _ < Real.exp 1 * (Rstop / (2 * Real.exp 1)) := mul_lt_mul_of_pos_left hbar (Real.exp_pos 1)
    _ = _ := by field_simp

end EulerLean.Patch.SourceBarrierPreparation

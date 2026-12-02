import EulerLean.Euler.BoundedEulerTimeAverages

/-!
# Genuine planar momentum-stress rows

The rows are the actual quadratic velocity rows plus the pressure in the
orthonormal directions 1,i. Hölder and the genuine pressure L2 class prove
their L2 membership and finite norms. Joint measurability is derived from
the actual fields. No stress regularity, integrability or PDE identity is
supplied as a replacement for the pressure equation.
-/

noncomputable section

namespace EulerLean.Euler.MomentumStress

open Set Filter MeasureTheory BoundedEulerTimeAverages
open scoped ENNReal

def row (l : Plane →L[ℝ] ℝ) (e : Plane) (u : Plane → Plane) (P : Plane → ℝ)
    (x : Plane) : Plane := l (u x) • u x + P x • e

theorem pressure_vector_memLp_and_bound {P : Plane → ℝ} (hP : MemLp P 2 volume)
    (e : Plane) (he : ‖e‖ ≤ 1) :
    MemLp (fun x => P x • e) 2 volume ∧
      (eLpNorm (fun x => P x • e) 2 volume).toReal ≤ (eLpNorm P 2 volume).toReal := by
  have hm := hP.continuousLinearMap_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight e)
  have hb : eLpNorm (fun x => P x • e) 2 volume ≤ eLpNorm P 2 volume :=
    eLpNorm_mono fun x => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq (mul_one _)
  exact ⟨hm, ENNReal.toReal_mono hP.eLpNorm_ne_top hb⟩

theorem row_memLp_and_bound {u : Plane → Plane} {P : Plane → ℝ}
    (hu : MemLp u 4 volume) (hP : MemLp P 2 volume)
    (l : Plane →L[ℝ] ℝ) (hl : ∀ z, ‖l z‖ ≤ ‖z‖) (e : Plane) (he : ‖e‖ ≤ 1) :
    MemLp (row l e u P) 2 volume ∧
      (eLpNorm (row l e u P) 2 volume).toReal ≤
        (eLpNorm u 4 volume).toReal ^ 2 + (eLpNorm P 2 volume).toReal := by
  obtain ⟨hrow, hbrow⟩ := BoundedEulerTimeAverages.row_memLp_and_bound hu l hl
  obtain ⟨hpv, hbpv⟩ := pressure_vector_memLp_and_bound hP e he
  have hb : eLpNorm (row l e u P) 2 volume ≤
      eLpNorm (fun x => l (u x) • u x) 2 volume + eLpNorm (fun x => P x • e) 2 volume := by
    exact eLpNorm_add_le hrow.aestronglyMeasurable hpv.aestronglyMeasurable (by norm_num)
  refine ⟨hrow.add hpv, ?_⟩
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hrow.eLpNorm_ne_top, hpv.eLpNorm_ne_top⟩) hb
  rw [ENNReal.toReal_add hrow.eLpNorm_ne_top hpv.eLpNorm_ne_top] at h
  exact h.trans (add_le_add hbrow hbpv)

theorem aestronglyMeasurable_row {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {u : T → Plane → Plane} {P : T → Plane → ℝ}
    (hu : AEStronglyMeasurable (Function.uncurry u) (μ.prod volume))
    (hP : AEStronglyMeasurable (Function.uncurry P) (μ.prod volume))
    (l : Plane →L[ℝ] ℝ) (e : Plane) :
    AEStronglyMeasurable (fun z : T × Plane => row l e (u z.1) (P z.1) z.2) (μ.prod volume) :=
  ((l.continuous.comp_aestronglyMeasurable hu).smul hu).add (hP.smul_const e)

/-- The real orthonormal coordinate row bounds are derived from actual
L4 velocity and the actual L2 pressure bound, with the common coefficient 5. -/
theorem coordinate_rows_memLp_and_bound {u : Plane → Plane} {P : Plane → ℝ}
    (hu : MemLp u 4 volume) (hP : MemLp P 2 volume) {C : ℝ}
    (huC : (eLpNorm u 4 volume).toReal ≤ C)
    (hPC : (eLpNorm P 2 volume).toReal ≤ 4 * C ^ 2) :
    (MemLp (row Complex.reCLM 1 u P) 2 volume ∧
      (eLpNorm (row Complex.reCLM 1 u P) 2 volume).toReal ≤ 5 * C ^ 2) ∧
    (MemLp (row Complex.imCLM Complex.I u P) 2 volume ∧
      (eLpNorm (row Complex.imCLM Complex.I u P) 2 volume).toReal ≤ 5 * C ^ 2) := by
  have hb := pow_le_pow_left₀ ENNReal.toReal_nonneg huC 2
  have hbre := row_memLp_and_bound hu hP Complex.reCLM (fun z => by
    change |z.re| ≤ ‖z‖; exact Complex.abs_re_le_norm z) 1 (by simp)
  have hbim := row_memLp_and_bound hu hP Complex.imCLM (fun z => by
    change |z.im| ≤ ‖z‖; exact Complex.abs_im_le_norm z) Complex.I (by simp)
  exact ⟨⟨hbre.1, hbre.2.trans (by linarith)⟩, ⟨hbim.1, hbim.2.trans (by linarith)⟩⟩

end EulerLean.Euler.MomentumStress

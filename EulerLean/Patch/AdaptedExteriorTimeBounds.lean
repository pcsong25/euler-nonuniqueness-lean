import EulerLean.Patch.CenteredStreamBounds
import EulerLean.Patch.MaterialStreamHessian

/-!
# Actual quadratic temporal bounds for the exterior stream correction

Source: the exterior part of the temporal estimate after (7.6), page 78.
The general calculus estimate uses actual Hessians and true derivatives.
The velocity application derives these Hessians from the constructed radial
stream and the actual frozen material derivative of its spatial Jacobian.
The global smooth-field application is a helper: localization to the source's
moving tubes, the actual centroid error bound and the full K0 estimate are
separate obligations, and no concentration or moment inequality is asserted.
-/

noncomputable section

namespace EulerLean.Patch.AdaptedExteriorTimeBounds

open Set Filter AdaptedRadius AdaptedTimeDerivative AdaptedDerivativeBounds
open CenteredStreamBounds MaterialStreamHessian
open scoped Topology

/-- The true centered material remainder and angular derivative are
quadratic on the same provided ball. The source signs are retained. -/
theorem correctionRate_bound {P : SpaceTime → ℝ} {b b' : Plane}
    {θ ε Ω' θ' t r A B : ℝ} (hr : 0 < r) (hε : |ε| = 1)
    (hP : ∀ x : Plane, ‖x - b‖ < 2 * r → ContDiffAt ℝ 2 (fun z => P (t, z)) x)
    (hPH : ∀ x : Plane, ‖x - b‖ < 2 * r → ‖secondDerivative (fun z => P (t, z)) x‖ ≤ A)
    (hM : ∀ x : Plane, ‖x - b‖ < 2 * r → ContDiffAt ℝ 2 (materialScalar P t b') x)
    (hMH : ∀ x : Plane, ‖x - b‖ < 2 * r → ‖secondDerivative (materialScalar P t b') x‖ ≤ B)
    {y : Plane} (hy : ‖y‖ < r) :
    |correctionRate P b θ ε Ω' θ' t b' y| ≤
      (B + |θ'| * A + |Ω'| / 2) * ‖y‖ ^ 2 := by
  let z := rotation (Circle.exp θ) y
  have hz : ‖z‖ = ‖y‖ := LinearIsometryEquiv.norm_map _ _
  have hzr : ‖z‖ < r := hz ▸ hy
  have hm := (centeredStream_bounds hr hM hMH z hzr).1
  have ha := angular_pairing_bound hr hP hPH hzr
  rw [hz] at hm ha
  unfold correctionRate
  rw [abs_div, hε, div_one]
  calc
    _ ≤ |centeredStream (materialScalar P t b') b z +
          θ' * fderiv ℝ (centeredStream (fun x => P (t, x)) b) z (perp z)| +
        |Ω' / 2 * ‖y‖ ^ 2| := abs_sub _ _
    _ ≤ |centeredStream (materialScalar P t b') b z| +
          |θ' * fderiv ℝ (centeredStream (fun x => P (t, x)) b) z (perp z)| +
        |Ω' / 2 * ‖y‖ ^ 2| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ B * ‖y‖ ^ 2 + |θ'| * (A * ‖y‖ ^ 2) + (|Ω'| / 2) * ‖y‖ ^ 2 := by
      simp only [abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num,
        abs_of_nonneg (sq_nonneg ‖y‖)]
      exact add_le_add (add_le_add hm (mul_le_mul_of_nonneg_left ha (abs_nonneg _))) le_rfl
    _ = _ := by ring

theorem contDiff_materialScalar {P : SpaceTime → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (t : ℝ) (v : Plane) : ContDiff ℝ (⊤ : ℕ∞) (materialScalar P t v) :=
  ((contDiff_infty_iff_fderiv.mp hP).2.clm_apply contDiff_const).comp
    (contDiff_const.prodMk contDiff_id)

/-- Genuine source A,B,H bounds on derivatives of V imply the exterior
quadratic rate bound, including the actual centroid-velocity replacement.
The transporting vector v is frozen in space exactly as in the source. -/
theorem stream_correctionRate_bound {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (base : Plane)
    (hdiv : ∀ t x, LinearMap.trace ℝ Plane (spatialJacobian V (t, x)).toLinearMap = 0)
    {b b' v : Plane} {θ ε Ω' θ' t r A B H E : ℝ}
    (hr : 0 < r) (hε : |ε| = 1) (hH0 : 0 ≤ H) (hE : ‖b' - v‖ ≤ E)
    (hA : ∀ x : Plane, ‖x - b‖ < 2 * r → ‖spatialJacobian V (t, x)‖ ≤ A)
    (hB : ∀ x : Plane, ‖x - b‖ < 2 * r → ‖materialJacobian V v (t, x)‖ ≤ B)
    (hH : ∀ x : Plane, ‖x - b‖ < 2 * r → ‖spatialHessian V (t, x)‖ ≤ H)
    {y : Plane} (hy : ‖y‖ < r) :
    |correctionRate (Euler.ParametricStreamFunction.stream V base) b θ ε Ω' θ' t b' y| ≤
      (B + E * H + |θ'| * A + |Ω'| / 2) * ‖y‖ ^ 2 := by
  let Ψ := Euler.ParametricStreamFunction.stream V base
  have hΨ := Euler.ParametricStreamFunction.contDiff_stream hV base
  have hΨx : ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane => Ψ (t, x)) :=
    hΨ.comp (contDiff_const.prodMk contDiff_id)
  have hM := contDiff_materialScalar hΨ t b'
  apply correctionRate_bound hr hε
    (fun x _ => hΨx.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (fun x hx => ?_)
    (fun x _ => hM.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (fun x hx => ?_) hy
  · exact (Euler.ParametricStreamFunction.norm_spatial_hessian_stream hV base hdiv t x).le.trans (hA x hx)
  · exact (norm_hessian_material_stream_le_change_velocity hV base hdiv t v b' x (hB x hx) (hH x hx)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hE hH0))

/-- The actual source angle equation and actual centroid/rotation jets
give the genuine time derivative, together with the quantitative bound.
The entire rotating stream remains divided by the fixed circulation. -/
theorem actual_stream_time_bound {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (base : Plane)
    (hdiv : ∀ t x, LinearMap.trace ℝ Plane (spatialJacobian V (t, x)).toLinearMap = 0)
    {b : ℝ → Plane} {θ Ω : ℝ → ℝ} {b' v : Plane} {t Ω' ε r A B H E : ℝ}
    (hb : HasDerivAt b b' t) (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω Ω' t)
    (hr : 0 < r) (hε : |ε| = 1) (hH0 : 0 ≤ H) (hE : ‖b' - v‖ ≤ E)
    (hA : ∀ x : Plane, ‖x - b t‖ < 2 * r → ‖spatialJacobian V (t, x)‖ ≤ A)
    (hB : ∀ x : Plane, ‖x - b t‖ < 2 * r → ‖materialJacobian V v (t, x)‖ ≤ B)
    (hH : ∀ x : Plane, ‖x - b t‖ < 2 * r → ‖spatialHessian V (t, x)‖ ≤ H)
    {y : Plane} (hy : ‖y‖ < r) :
    HasDerivAt (fun s => timeCorrection (Euler.ParametricStreamFunction.stream V base) b θ Ω ε s y)
      (correctionRate (Euler.ParametricStreamFunction.stream V base) (b t) (θ t) ε Ω' (Ω t) t b' y) t ∧
      |correctionRate (Euler.ParametricStreamFunction.stream V base) (b t) (θ t) ε Ω' (Ω t) t b' y| ≤
        (B + E * H + |Ω t| * A + |Ω'| / 2) * ‖y‖ ^ 2 := by
  have hΨ := Euler.ParametricStreamFunction.contDiff_stream hV base
  exact ⟨hasDerivAt_timeCorrection_source_angle hb hθ hΩ
    (hΨ.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (hΨ.differentiable (by simp) _),
    stream_correctionRate_bound hV base hdiv hr hε hH0 hE hA hB hH hy⟩

end EulerLean.Patch.AdaptedExteriorTimeBounds

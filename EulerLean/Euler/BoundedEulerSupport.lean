import EulerLean.Euler.BoundedEulerTransport
import EulerLean.Euler.CanonicalGlobalLp

/-!
# Actual support and global L6 bounds of the constructed canonical transport

Source: the speed, support, and global velocity L6 components of (6.3),
Lemma6.2, PDFpp63–64. The initial real bounded compact datum constructs the
regularized family and its canonical transported limit in the imported files.
Here its literal inverse-composition representative has an actual common
essential support ball. The canonical identity and genuine conserved L1/Lq
norms sharpen the displacement and support constants to depend only on the
real exponent q>2, a common L1+Lq bound M, and the initial support radius R.
The genuine global L6 theorem then applies to the actual constructed field.

The L-infinity hypothesis is used for the existing bounded-data construction,
but its norm does not enter the sharpened constants. Momentum, general-q
Sobolev estimates, pressure, and the full source Lemma6.2 remain separate.
-/

noncomputable section

namespace EulerLean.Euler.BoundedEulerSupport

open Set Filter MeasureTheory CompactLabelTransport BoundedEulerTransport
open scoped ENNReal Topology

/-- Literal inverse composition transports a pointwise closed support ball
to a common essential closed ball under a genuine a.e. displacement bound. -/
theorem ae_zero_outside_inverse_composition {w₀ : Plane → ℝ} {G : Plane → Plane}
    {R U : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall 0 R → w₀ a = 0)
    (hdisplacement : ∀ᵐ x ∂(volume : Measure Plane), ‖G x - x‖ ≤ U) :
    ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall 0 (max R 0 + U) → w₀ (G x) = 0 := by
  filter_upwards [hdisplacement] with x hx
  intro hout
  apply hsupport
  intro hin
  have hlabel : ‖G x‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hin
  have hmove : ‖x - G x‖ ≤ U := by simpa only [norm_sub_rev] using hx
  have htriangle : ‖x‖ ≤ ‖x - G x‖ + ‖G x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - G x) (G x)
  apply hout
  simp only [Metric.mem_closedBall, dist_zero_right]
  linarith [le_max_left R 0]

/-- The source speed depends only on q and the genuine common L1+Lq bound. -/
def lqSpeed (q M : ℝ) : ℝ := canonicalVelocityBoundConstant q * M

def supportRadius (q M R : ℝ) : ℝ := max R 0 + lqSpeed q M

theorem lqSpeed_nonneg (q : ℝ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ lqSpeed q M :=
  mul_nonneg (canonicalVelocityBoundConstant_pos q).le hM

section Construction

variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
  {X : ℕ → ℝ → C(Labels R, Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))

include h1 hTop hsupport hX

/-- The originally constructed inverse already gives the exact common closed
support ball with U=(2π+1)(||w0||1+||w0||infinity). The sharper source constants
below remove this infinity-norm dependence. -/
theorem support_of_constructed_inverse :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall 0 (max R 0 +
        (2 * Real.pi + 1) * RegularizedEuler.initialNorm w₀) → vorticity w₀ R X t x = 0 := by
  intro t ht
  exact ae_zero_outside_inverse_composition (w₀ := w₀) (G := BoundedEulerFlow.inverse w₀ R X t)
    hsupport (Eventually.of_forall
    ((BoundedEulerFlow.flow_properties h1 hTop hsupport hX).inverse_displacement t ht))

/-- The true norm invariances supply the same initial norm bound on every
slice; all slice norms are genuine finite norms from the bounded construction. -/
theorem norm_sum_vorticity_le {q M : ℝ}
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (eLpNorm (vorticity w₀ R X t) 1 volume).toReal +
      (eLpNorm (vorticity w₀ R X t) (ENNReal.ofReal q) volume).toReal ≤ M := by
  rw [norms h1 hTop hsupport hX 1 t ht, norms h1 hTop hsupport hX (ENNReal.ofReal q) t ht]
  exact hM

/-- The actual constructed field has a speed depending on L1/Lq only. -/
theorem field_speed_of_initial_lq_bound {q : ℝ} (hq : 2 < q) {M : ℝ}
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖BoundedEulerFlow.field w₀ R X t x‖ ≤ lqSpeed q M := by
  intro t ht x
  rw [field_eq_canonicalVelocity h1 hTop hsupport hX t ht x]
  exact norm_canonicalVelocity_le_of_norms_le hq
    (memLp_vorticity h1 hTop hsupport hX 1 t ht)
    (memLp_vorticity h1 hTop hsupport hX (ENNReal.ofReal q) t ht)
    (norm_sum_vorticity_le h1 hTop hsupport hX hM t ht) x

/-- Actual AC/ODE trajectories and the proved speed give common-conull
forward displacement. Measure preservation and the actual right inverse
transfer it to the literal inverse at each physical time. -/
theorem inverse_displacement_of_initial_lq_bound {q : ℝ} (hq : 2 < q) {M : ℝ}
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      ‖BoundedEulerFlow.inverse w₀ R X t x - x‖ ≤ lqSpeed q M := by
  have hM0 : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans hM
  have hU := lqSpeed_nonneg q hM0
  have hf := (BoundedEulerFlow.flow_properties h1 hTop hsupport hX).regularFlow
  have hforward := hf.displacement_of_pointwise_bound hU
    (field_speed_of_initial_lq_bound h1 hTop hsupport hX hq hM)
  intro t ht
  have hinv := hf.inverse_at t ht
  filter_upwards [hinv.inverse_measurePreserving.quasiMeasurePreserving.ae hforward,
    hinv.right_inverse_ae] with x hx hright
  have hmove : ‖x - BoundedEulerFlow.inverse w₀ R X t x‖ ≤ lqSpeed q M * t := by
    simpa only [hright] using hx t ht
  rw [norm_sub_rev]
  exact hmove.trans (mul_le_of_le_one_right hU ht.2)

/-- One actual essential support ball for every physical time, with radius
depending only on q, M and the given initial support radius. -/
theorem support_of_initial_lq_bound {q : ℝ} (hq : 2 < q) {M : ℝ}
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall 0 (supportRadius q M R) → vorticity w₀ R X t x = 0 := by
  intro t ht
  exact ae_zero_outside_inverse_composition (w₀ := w₀) (G := BoundedEulerFlow.inverse w₀ R X t) hsupport
    (inverse_displacement_of_initial_lq_bound h1 hTop hsupport hX hq hM t ht)

/-- The genuine global L6 theorem applies to the actual constructed field,
with the same source parameters and no infinity-norm contribution to the bound. -/
theorem memLp_six_field_and_bound {q : ℝ} (hq : 2 < q) {M : ℝ}
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    MemLp (BoundedEulerFlow.field w₀ R X t) 6 volume ∧
      (eLpNorm (BoundedEulerFlow.field w₀ R X t) 6 volume).toReal ≤
        CanonicalGlobalLp.l6Bound q M (supportRadius q M R) := by
  have heq : BoundedEulerFlow.field w₀ R X t = canonicalVelocity (vorticity w₀ R X t) :=
    funext (field_eq_canonicalVelocity h1 hTop hsupport hX t ht)
  rw [heq]
  have hs := support_of_initial_lq_bound h1 hTop hsupport hX hq hM t ht
  have hm1 := memLp_vorticity h1 hTop hsupport hX 1 t ht
  have hmq := memLp_vorticity h1 hTop hsupport hX (ENNReal.ofReal q) t ht
  exact ⟨CanonicalGlobalLp.memLp_six_canonicalVelocity hq hm1 hmq hs,
    CanonicalGlobalLp.eLpNorm_six_canonicalVelocity_toReal_le hq hm1 hmq
      (norm_sum_vorticity_le h1 hTop hsupport hX hM t ht) hs⟩

/-- A positive constant is fixed before every physical time, and its
displayed value depends only on q, M and the initial support radius. -/
theorem uniform_l6_field {q : ℝ} (hq : 2 < q) {M : ℝ}
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M) :
    ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      MemLp (BoundedEulerFlow.field w₀ R X t) 6 volume ∧
        (eLpNorm (BoundedEulerFlow.field w₀ R X t) 6 volume).toReal ≤ C := by
  exact ⟨CanonicalGlobalLp.l6Bound q M (supportRadius q M R), CanonicalGlobalLp.l6Bound_pos _ _ _,
    memLp_six_field_and_bound h1 hTop hsupport hX hq hM⟩

end Construction

/-- The family and its canonical transported limit are actually constructed
on the prescribed label ball before the time quantifiers. No family, inverse,
support-growth, or L6 assumption is supplied to this existence statement. -/
theorem exists_supported_l6_transport {q : ℝ} (hq : 2 < q)
    {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R M : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall 0 R → w₀ a = 0)
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M) :
    ∃ X : ℕ → ℝ → C(Labels R, Plane),
      (∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) ∧
      BoundedEulerFlow.Conclusion w₀ R X ∧
      Flow.ExactTransport (vorticity w₀ R X) w₀ (BoundedEulerFlow.forward w₀ R X) ∧
      IsCanonicalVelocity (vorticity w₀ R X) (BoundedEulerFlow.field w₀ R X) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖BoundedEulerFlow.field w₀ R X t x‖ ≤ lqSpeed q M) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall 0 (supportRadius q M R) → vorticity w₀ R X t x = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, MemLp (BoundedEulerFlow.field w₀ R X t) 6 volume ∧
        (eLpNorm (BoundedEulerFlow.field w₀ R X t) 6 volume).toReal ≤
          CanonicalGlobalLp.l6Bound q M (supportRadius q M R) := by
  choose X hX using fun n : ℕ ↦ RegularizedEuler.exists_on_label_ball h1 hTop hsupport n
  exact ⟨X, hX, BoundedEulerFlow.flow_properties h1 hTop hsupport hX,
    exactTransport h1 hTop hsupport hX, BoundedEulerTransport.isCanonicalVelocity h1 hTop hsupport hX,
    field_speed_of_initial_lq_bound h1 hTop hsupport hX hq hM,
    support_of_initial_lq_bound h1 hTop hsupport hX hq hM,
    memLp_six_field_and_bound h1 hTop hsupport hX hq hM⟩

end EulerLean.Euler.BoundedEulerSupport

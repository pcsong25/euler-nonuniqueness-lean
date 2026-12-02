import EulerLean.Euler.SpacetimeVorticityL2
import EulerLean.Euler.BoundedEulerPressureBounds

/-!
# One actual joint pressure with a common spacetime-L2 bound

Source PDF64--65, pressure extraction in Lemma6.3. The actual global L4
velocity bound and the genuine physical Riesz-L2 pressure estimate give
one common L2 section bound. RAW nonnegative Tonelli, proved in the
imported product lemma, bounds the actual spacetime seminorm before any
real norm is taken. No global velocity L2 hypothesis is used.

The existence theorem chooses the ALREADY constructed joint pressure once,
preserves all its every-time tested Poisson assertions, and also retains
the genuine uniform L3 bounds for that SAME pressure. No pressure class,
pressure norm or weak-Poisson premise is an existence input. The constants
depend only on q>2, the initial L1/Lq bound and common initial support radius,
with no individual vorticity infinity norm. Weak extraction and passage
to a pressure in the limiting Euler equation remain separate.
-/

noncomputable section
namespace EulerLean.Euler.SpacetimePressureL2

open Set Filter MeasureTheory CompactLabelTransport BoundedEulerTimeAverages
open scoped ENNReal Topology

def bound (q M R : ℝ) : ℝ :=
  4 * CanonicalFarIntegrability.l4Bound q M (BoundedEulerSupport.supportRadius q M R) ^ 2

theorem bound_pos (q M R : ℝ) : 0 < bound q M R :=
  mul_pos (by norm_num) (sq_pos_of_pos (CanonicalFarIntegrability.l4Bound_pos _ _ _))

/-- The actual SAME pressure, not a newly selected representative. -/
def pressureClass {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (hP : JointPoissonPressure u P) : Lp ℝ 2 WeakEquation.spacetimeVolume :=
  hP.2.1.toLp (Function.uncurry P)

theorem coeFn_pressureClass {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (hP : JointPoissonPressure u P) :
    pressureClass hP =ᵐ[WeakEquation.spacetimeVolume] Function.uncurry P := hP.2.1.coeFn_toLp

section Construction
variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hsupport : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) R → w₀ x = 0)
  {X : ℕ → ℝ → C(Labels R, Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
include h1 hTop hsupport hX

theorem section_bound {q M : ℝ} (hq : 2 < q)
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    {P : ℝ → Plane → ℝ} (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    MemLp (P t) 2 volume ∧ (eLpNorm (P t) 2 volume).toReal ≤ bound q M R := by
  have hu4 := memLp_four_field_and_bound h1 hTop hsupport hX hq hM t ht
  have hp := hP.2.2.2 t ht
  exact ⟨hp.1, hp.2.1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hu4.2 2) (by norm_num : (0 : ℝ) ≤ 4))⟩

/-- The common pressure bound is proved by actual joint measurability,
genuine section membership and RAW Tonelli before real-norm conversion. -/
theorem memLp_and_norm_bound {q M : ℝ} (hq : 2 < q)
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    {P : ℝ → Plane → ℝ} (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P) :
    MemLp (Function.uncurry P) 2 WeakEquation.spacetimeVolume ∧
      (eLpNorm (Function.uncurry P) 2 WeakEquation.spacetimeVolume).toReal ≤ bound q M R := by
  have hm := hP.1.aestronglyMeasurable (μ := WeakEquation.spacetimeVolume)
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at hm ⊢
  apply SpacetimeVorticityL2.memLp_prod_two_and_norm_le hm
    (by norm_num [Measure.restrict_apply_univ]) (bound_pos q M R).le
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact section_bound h1 hTop hsupport hX hq hM hP t (Ioo_subset_Icc_self ht)

theorem norm_pressureClass_le {q M : ℝ} (hq : 2 < q)
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    {P : ℝ → Plane → ℝ} (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P) :
    ‖pressureClass hP‖ ≤ bound q M R := by
  rw [pressureClass, Lp.norm_toLp]
  exact (memLp_and_norm_bound h1 hTop hsupport hX hq hM hP).2

/-- ONE actual joint pressure is chosen before every time/test; all original
assertions and the uniform L3 estimate are retained for the SAME P. -/
theorem exists_pressure_with_bounds {q M : ℝ} (hq : 2 < q)
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M) :
    ∃ P : ℝ → Plane → ℝ, ∃ hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P,
      ‖pressureClass hP‖ ≤ bound q M R ∧
      ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → MemLp (P t) 3 volume ∧
        (eLpNorm (P t) 3 volume).toReal ≤ BoundedEulerPressureBounds.uniformBound q M R := by
  obtain ⟨P, hP, hthree⟩ := BoundedEulerPressureBounds.exists_pressure_with_uniform_bound
    h1 hTop hsupport hX hq hM
  exact ⟨P, hP, norm_pressureClass_le h1 hTop hsupport hX hq hM hP, hthree⟩

end Construction
end EulerLean.Euler.SpacetimePressureL2

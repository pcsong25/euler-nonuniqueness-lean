import EulerLean.Euler.CanonicalL3Pressure
import EulerLean.Euler.BoundedEulerTimeAverages

/-!
# Uniform L3 bounds for the SAME constructed joint pressure

Source Lemma6.2 and the pressure compactness prerequisite in Section6.1.
The actual L4/L6 velocity estimates are derived from the initial L1/Lq
norm bound and initial support radius. The existing joint L2 pressure's
every-time weak Poisson identity identifies its sections with the physical
pressure; genuine L3 membership and the bound follow for that SAME P.

The displayed positive constant is fixed before the datum, regularized
family, pressure and time. It has no vorticity infinity-norm dependence.
The existence wrapper chooses the already proved joint pressure once,
preserving all its original joint-measurability, L2 and tested identities.
No pressure construction, momentum law or inverse-flow compactness is
assumed or newly asserted here.
-/

noncomputable section
namespace EulerLean.Euler.BoundedEulerPressureBounds
open Set Filter MeasureTheory CompactLabelTransport BoundedEulerTimeAverages
open scoped ENNReal Topology

def uniformBound (q M R : ℝ) : ℝ :=
  CanonicalL3Pressure.canonicalBound q M (BoundedEulerSupport.supportRadius q M R)

theorem uniformBound_pos (q M R : ℝ) : 0 < uniformBound q M R :=
  CanonicalL3Pressure.canonicalBound_pos _ _ _

section Construction
variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
  {X : ℕ → ℝ → C(Labels R, Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
include h1 hTop hsupport hX

theorem pressure_bound_at {q : ℝ} (hq : 2 < q) {M : ℝ}
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    {P : ℝ → Plane → ℝ} (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    MemLp (P t) 3 volume ∧ (eLpNorm (P t) 3 volume).toReal ≤ uniformBound q M R := by
  have h4 := memLp_four_field_and_bound h1 hTop hsupport hX hq hM t ht
  have h6 := BoundedEulerSupport.memLp_six_field_and_bound h1 hTop hsupport hX hq hM t ht
  have hPt := hP.2.2.2 t ht
  have h3 := CanonicalL3Pressure.memLp_and_norm_three_of_weak_poisson h4.1 h6.1 hPt.1
    (fun ψ hψ hc => (hPt.2.2 ψ hψ hc).2.2)
  refine ⟨h3.1, h3.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg h6.2 2)
    CanonicalL3Pressure.pressureConstant_pos.le

theorem exists_pressure_with_uniform_bound {q : ℝ} (hq : 2 < q) {M : ℝ}
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M) :
    ∃ P : ℝ → Plane → ℝ, JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P ∧
      ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
        MemLp (P t) 3 volume ∧ (eLpNorm (P t) 3 volume).toReal ≤ uniformBound q M R := by
  obtain ⟨P, hP, hP2, hPlocal, hPt⟩ := JointPressure.exists_joint_pressure_constructed h1 hTop hsupport hX
  have hJoint : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P := ⟨hP, hP2, hPlocal, hPt⟩
  exact ⟨P, hJoint, pressure_bound_at h1 hTop hsupport hX hq hM hJoint⟩
end Construction

theorem exists_uniform_bound (q M R : ℝ) (hq : 2 < q) :
    ∃ C > 0, ∀ (w₀ : Plane → ℝ) (h1 : MemLp w₀ 1 volume) (_hTop : MemLp w₀ ⊤ volume)
      (X : ℕ → ℝ → C(Labels R, Plane)),
      (∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0) →
      (∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) →
      (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M →
      ∀ P : ℝ → Plane → ℝ, JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P →
        ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → MemLp (P t) 3 volume ∧ (eLpNorm (P t) 3 volume).toReal ≤ C := by
  exact ⟨uniformBound q M R, uniformBound_pos q M R,
    fun _ h1 hTop _ hs hX hM _ hP => pressure_bound_at h1 hTop hs hX hq hM hP⟩

end EulerLean.Euler.BoundedEulerPressureBounds

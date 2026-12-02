import EulerLean.Euler.JointPressure
import EulerLean.Euler.TimeAveragedLp

/-!
# Actual time averages of the constructed velocity, tensor rows, and pressure

One actual joint pressure is selected before every integrable time weight.
Its genuine spacetime L2 class and every-time tested Poisson identities are
retained. Actual global L6 velocity and L4 velocity bounds follow from the
canonical field and its common essential support ball. Genuine 4/4/2 Hölder
gives the vector tensor rows in L2. The audited integral Minkowski theorem
then proves integrability of almost every time section and finite spatial
norms of the actual Bochner averages. No averaging or PDE identity is an
input, and no momentum or source L3-pressure conclusion is asserted here.
-/

noncomputable section

namespace EulerLean.Euler.BoundedEulerTimeAverages

open Set Filter MeasureTheory CompactLabelTransport BoundedEulerTransport
open scoped ENNReal Topology

abbrev timeMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

/-- This describes the actual integral, including genuine time-section
integrability, rather than a chosen representative of an averaged class. -/
def AverageBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p C : ℝ) (F : ℝ → Plane → E) (h : ℝ → ℝ) : Prop :=
  (∀ᵐ x ∂(volume : Measure Plane), Integrable (fun t => h t • F t x) timeMeasure) ∧
    MemLp (fun x => ∫ t, h t • F t x ∂timeMeasure) (ENNReal.ofReal p) volume ∧
    (eLpNorm (fun x => ∫ t, h t • F t x ∂timeMeasure) (ENNReal.ofReal p) volume).toReal ≤
      (∫ t, ‖h t‖ ∂timeMeasure) * C

/-- The preserved pressure assertions contain actual tested integrability
and all-time Poisson identities for this same jointly measurable function. -/
def JointPoissonPressure (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ) : Prop :=
  StronglyMeasurable (Function.uncurry P) ∧
    MemLp (Function.uncurry P) 2 WeakEquation.spacetimeVolume ∧
    LocallyIntegrableOn (Function.uncurry P) WeakEquation.spacetimeSlab ∧
    ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      MemLp (P t) 2 volume ∧
      (eLpNorm (P t) 2 volume).toReal ≤ 4 * (eLpNorm (u t) 4 volume).toReal ^ 2 ∧
      ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        Integrable (fun x => P t x * Laplacian.laplacian ψ x) volume ∧
        Integrable (fun x => fderiv ℝ (fderiv ℝ ψ) x (u t x) (u t x)) volume ∧
        (∫ x : Plane, P t x * Laplacian.laplacian ψ x) =
          -(∫ x : Plane, fderiv ℝ (fderiv ℝ ψ) x (u t x) (u t x))

/-- Actual Hölder, with no tensor-row membership supplied as a hypothesis. -/
theorem row_memLp_and_bound {u : Plane → Plane} (hu : MemLp u 4 volume)
    (l : Plane →L[ℝ] ℝ) (hl : ∀ z, ‖l z‖ ≤ ‖z‖) :
    MemLp (fun x => l (u x) • u x) 2 volume ∧
      (eLpNorm (fun x => l (u x) • u x) 2 volume).toReal ≤
        (eLpNorm u 4 volume).toReal ^ 2 := by
  have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  have hm := hu.continuousLinearMap_comp l
  have hb : eLpNorm (fun x => l (u x)) 4 volume ≤ eLpNorm u 4 volume :=
    eLpNorm_mono fun x => hl (u x)
  have hh : eLpNorm (fun x => l (u x) • u x) 2 volume ≤ eLpNorm u 4 volume ^ 2 := by
    simpa only [pow_two, Pi.smul_def'] using
      (eLpNorm_smul_le_mul_eLpNorm hu.aestronglyMeasurable hm.aestronglyMeasurable).trans
        (mul_le_mul hb le_rfl bot_le bot_le)
  refine ⟨hu.smul hm, ?_⟩
  simpa only [ENNReal.toReal_pow] using
    ENNReal.toReal_mono (ENNReal.pow_ne_top hu.eLpNorm_ne_top) hh

section Construction

variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
  {X : ℕ → ℝ → C(Labels R, Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))

include h1 hTop hsupport hX

theorem memLp_four_field_and_bound {q : ℝ} (hq : 2 < q) {M : ℝ}
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    MemLp (BoundedEulerFlow.field w₀ R X t) 4 volume ∧
      (eLpNorm (BoundedEulerFlow.field w₀ R X t) 4 volume).toReal ≤
        CanonicalFarIntegrability.l4Bound q M (BoundedEulerSupport.supportRadius q M R) := by
  have heq : BoundedEulerFlow.field w₀ R X t = canonicalVelocity (vorticity w₀ R X t) :=
    funext (field_eq_canonicalVelocity h1 hTop hsupport hX t ht)
  rw [heq]
  have hs := BoundedEulerSupport.support_of_initial_lq_bound h1 hTop hsupport hX hq hM t ht
  have hm1 := memLp_vorticity h1 hTop hsupport hX 1 t ht
  have hmq := memLp_vorticity h1 hTop hsupport hX (ENNReal.ofReal q) t ht
  exact ⟨CanonicalFarIntegrability.memLp_four_canonicalVelocity hq hm1 hmq hs,
    CanonicalFarIntegrability.eLpNorm_four_canonicalVelocity_toReal_le hq hm1 hmq
      (BoundedEulerSupport.norm_sum_vorticity_le h1 hTop hsupport hX hM t ht) hs⟩

/-- The constants and the one pressure are fixed before every time weight;
their bounds depend only on q, the initial L1+Lq bound and support radius. -/
theorem exists_pressure_and_averages_of_initial_lq_bound {q : ℝ} (hq : 2 < q) {M : ℝ}
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M) :
    ∃ P : ℝ → Plane → ℝ,
      JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P ∧
      ∀ h : ℝ → ℝ, Integrable h timeMeasure →
        AverageBound 6 (CanonicalGlobalLp.l6Bound q M (BoundedEulerSupport.supportRadius q M R))
          (BoundedEulerFlow.field w₀ R X) h ∧
        AverageBound 2 (CanonicalFarIntegrability.l4Bound q M
          (BoundedEulerSupport.supportRadius q M R) ^ 2)
          (fun t x => (BoundedEulerFlow.field w₀ R X t x).re • BoundedEulerFlow.field w₀ R X t x) h ∧
        AverageBound 2 (CanonicalFarIntegrability.l4Bound q M
          (BoundedEulerSupport.supportRadius q M R) ^ 2)
          (fun t x => (BoundedEulerFlow.field w₀ R X t x).im • BoundedEulerFlow.field w₀ R X t x) h ∧
        AverageBound 2 (4 * CanonicalFarIntegrability.l4Bound q M
          (BoundedEulerSupport.supportRadius q M R) ^ 2) P h := by
  let u := BoundedEulerFlow.field w₀ R X
  let C4 := CanonicalFarIntegrability.l4Bound q M (BoundedEulerSupport.supportRadius q M R)
  let C6 := CanonicalGlobalLp.l6Bound q M (BoundedEulerSupport.supportRadius q M R)
  have hC4 : 0 < C4 := CanonicalFarIntegrability.l4Bound_pos _ _ _
  have hC6 : 0 < C6 := CanonicalGlobalLp.l6Bound_pos _ _ _
  obtain ⟨P, hP, hP2, hPlocal, hPt⟩ :=
    JointPressure.exists_joint_pressure_constructed h1 hTop hsupport hX
  have hU : AEStronglyMeasurable (Function.uncurry u) (timeMeasure.prod volume) := by
    rw [← Flow.spacetimeVolume_eq_restrictedTime_prod]
    exact velocity_measurable h1 hTop hsupport hX
  have h4 := memLp_four_field_and_bound h1 hTop hsupport hX hq hM
  have hs6 : ∀ᵐ t ∂timeMeasure, MemLp (u t) (ENNReal.ofReal 6) volume ∧
      (eLpNorm (u t) (ENNReal.ofReal 6) volume).toReal ≤ C6 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [ENNReal.ofReal_ofNat] using
      BoundedEulerSupport.memLp_six_field_and_bound h1 hTop hsupport hX hq hM t (Ioo_subset_Icc_self ht)
  have hsrow (l : Plane →L[ℝ] ℝ) (hl : ∀ z, ‖l z‖ ≤ ‖z‖) :
      ∀ᵐ t ∂timeMeasure, MemLp (fun x => l (u t x) • u t x) (ENNReal.ofReal 2) volume ∧
        (eLpNorm (fun x => l (u t x) • u t x) (ENNReal.ofReal 2) volume).toReal ≤ C4 ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hu := h4 t (Ioo_subset_Icc_self ht)
    have hb := row_memLp_and_bound hu.1 l hl
    exact ⟨by simpa only [ENNReal.ofReal_ofNat] using hb.1, by
      simpa only [ENNReal.ofReal_ofNat] using hb.2.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg hu.2 2)⟩
  have hsP : ∀ᵐ t ∂timeMeasure, MemLp (P t) (ENNReal.ofReal 2) volume ∧
      (eLpNorm (P t) (ENNReal.ofReal 2) volume).toReal ≤ 4 * C4 ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h := hPt t (Ioo_subset_Icc_self ht)
    exact ⟨by simpa only [ENNReal.ofReal_ofNat] using h.1, by
      simpa only [ENNReal.ofReal_ofNat] using h.2.1.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg
          (h4 t (Ioo_subset_Icc_self ht)).2 2) (by norm_num))⟩
  refine ⟨P, ⟨hP, hP2, hPlocal, hPt⟩, ?_⟩
  intro h hh
  refine ⟨TimeAveragedLp.weighted_average_memLp (by norm_num) hU hh hC6.le hs6, ?_, ?_,
    TimeAveragedLp.weighted_average_memLp (by norm_num) hP.aestronglyMeasurable hh (by positivity) hsP⟩
  · exact TimeAveragedLp.weighted_average_memLp (by norm_num) (hU.re.smul hU) hh (sq_nonneg C4)
      (hsrow Complex.reCLM (fun z => by
        change |z.re| ≤ ‖z‖
        exact Complex.abs_re_le_norm z))
  · exact TimeAveragedLp.weighted_average_memLp (by norm_num) (hU.im.smul hU) hh (sq_nonneg C4)
      (hsrow Complex.imCLM (fun z => by
        change |z.im| ≤ ‖z‖
        exact Complex.abs_im_le_norm z))

/-- No extra norm-bound or averaging hypothesis is needed: q=3 and its
actual finite initial norms fix all constants before the time weights. -/
theorem exists_pressure_and_averages :
    ∃ (P : ℝ → Plane → ℝ) (C4 C6 : ℝ), 0 < C4 ∧ 0 < C6 ∧
      JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P ∧
      ∀ h : ℝ → ℝ, Integrable h timeMeasure →
        AverageBound 6 C6 (BoundedEulerFlow.field w₀ R X) h ∧
        AverageBound 2 (C4 ^ 2)
          (fun t x => (BoundedEulerFlow.field w₀ R X t x).re • BoundedEulerFlow.field w₀ R X t x) h ∧
        AverageBound 2 (C4 ^ 2)
          (fun t x => (BoundedEulerFlow.field w₀ R X t x).im • BoundedEulerFlow.field w₀ R X t x) h ∧
        AverageBound 2 (4 * C4 ^ 2) P h := by
  let M := (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal 3) volume).toReal
  obtain ⟨P, hP, havg⟩ := exists_pressure_and_averages_of_initial_lq_bound h1 hTop hsupport hX
    (by norm_num : (2 : ℝ) < 3) (le_refl M)
  exact ⟨P, _, _, CanonicalFarIntegrability.l4Bound_pos _ _ _, CanonicalGlobalLp.l6Bound_pos _ _ _, hP, havg⟩

end Construction

end EulerLean.Euler.BoundedEulerTimeAverages

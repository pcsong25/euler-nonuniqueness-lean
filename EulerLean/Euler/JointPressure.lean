import EulerLean.Euler.PressureClassContinuity
import EulerLean.Imported.LeanPDE.JointRepresentative
import EulerLean.Imported.LeanPDE.JointRepresentativeFubini

/-!
# An actual jointly measurable pressure representative

The proved continuous physical L2 pressure-class path supplies a strongly
measurable class map. The audited summable-simple-approximation construction
gives an actual joint representative with every-time a.e. section agreement.
A genuine measurable embedding extends it by zero outside the closed
physical interval. Fubini proves actual spacetime L2 membership and hence
local integrability; each slice's finite norm and weak-Poisson identity are
transferred through the proved section equality.

The final constructed-field wrapper needs only the bounded compact datum
and its already constructed regularized family. No pressure representative,
joint measurability, pressure-class continuity or weak-Poisson identity is
an existence hypothesis. This does not assert momentum or source L3 pressure.
-/

noncomputable section

namespace EulerLean.Euler.JointPressure

open Set Filter MeasureTheory PressureClassContinuity
open scoped ENNReal Topology

/-- Inclusion of the actual compact time domain into physical spacetime. -/
def timeEmbedding (p : Time × Plane) : ℝ × Plane := ((p.1 : ℝ), p.2)

theorem measurableEmbedding_timeEmbedding : MeasurableEmbedding timeEmbedding :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id

/-- The real joint representative is extended by literal zero outside Icc. -/
def extend (U : Time × Plane → ℝ) : ℝ × Plane → ℝ :=
  Function.extend timeEmbedding U (fun _ => 0)

theorem stronglyMeasurable_extend {U : Time × Plane → ℝ} (hU : StronglyMeasurable U) :
    StronglyMeasurable (extend U) :=
  measurableEmbedding_timeEmbedding.stronglyMeasurable_extend hU stronglyMeasurable_const

theorem extend_apply (U : Time × Plane → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    extend U (t, x) = U (⟨t, ht⟩, x) :=
  measurableEmbedding_timeEmbedding.injective.extend_apply U (fun _ => 0) (⟨t, ht⟩, x)

theorem extend_eq_zero (U : Time × Plane → ℝ) {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) (x : Plane) :
    extend U (t, x) = 0 := by
  apply Function.extend_apply'
  rintro ⟨⟨s, y⟩, hs⟩
  have heq : (s : ℝ) = t := congrArg Prod.fst hs
  exact ht (heq ▸ s.2)

theorem finite_timeMeasure : IsFiniteMeasure (volume.comap (Subtype.val : Time → ℝ)) := by
  have := IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ)
    (continuous_subtype_val : Continuous (Subtype.val : Time → ℝ))
    (MeasurableEmbedding.subtype_coe measurableSet_Icc)
  infer_instance

/-- Actual product L2 membership survives the measurable zero extension
and gives the genuine restricted physical spacetime L2 class. -/
theorem memLp_extend_spacetime {U : Time × Plane → ℝ}
    (hU : MemLp U 2 ((volume.comap (Subtype.val : Time → ℝ)).prod (volume : Measure Plane))) :
    MemLp (extend U) 2 WeakEquation.spacetimeVolume := by
  have := finite_timeMeasure
  have ht : MeasurePreserving (Subtype.val : Time → ℝ)
      (volume.comap Subtype.val) (volume.restrict (Icc (0 : ℝ) 1)) :=
    measurePreserving_subtype_coe measurableSet_Icc
  have hm : MeasurePreserving timeEmbedding
      ((volume.comap (Subtype.val : Time → ℝ)).prod (volume : Measure Plane))
      (((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).prod (volume : Measure Plane)) :=
    ht.prod (MeasurePreserving.id _)
  have heq : (extend U) ∘ timeEmbedding = U :=
    funext (measurableEmbedding_timeEmbedding.injective.extend_apply U (fun _ => 0))
  have hcomp : MemLp ((extend U) ∘ timeEmbedding) 2
      ((volume.comap (Subtype.val : Time → ℝ)).prod (volume : Measure Plane)) := by
    rw [heq]
    exact hU
  have h : MemLp (extend U) 2
      (((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).prod (volume : Measure Plane)) := by
    rw [← hm.map_eq]
    exact measurableEmbedding_timeEmbedding.memLp_map_measure_iff.mpr hcomp
  rwa [Flow.spacetimeVolume_eq_restrictedTime_prod, restrict_Ioo_eq_restrict_Icc]

/-- A real pressure with actual joint measurability, actual spacetime L2,
every-time finite slices and the genuine tested spatial Poisson equation. -/
theorem exists_joint_pressure {u : ℝ → Plane → Plane}
    (hu : StrongLpPath u 4 (by norm_num) volume) :
    ∃ P : ℝ → Plane → ℝ,
      StronglyMeasurable (Function.uncurry P) ∧
      MemLp (Function.uncurry P) 2 WeakEquation.spacetimeVolume ∧
      LocallyIntegrableOn (Function.uncurry P) WeakEquation.spacetimeSlab ∧
      (∀ t : ℝ, t ∉ Icc (0 : ℝ) 1 → ∀ x : Plane, P t x = 0) ∧
      ∀ t : ℝ, ∀ ht : t ∈ Icc (0 : ℝ) 1,
        (P t =ᵐ[volume] CanonicalL2Pressure.pressure (hu.memLp t ht)) ∧
        MemLp (P t) 2 volume ∧
        (eLpNorm (P t) 2 volume).toReal ≤ 4 * (eLpNorm (u t) 4 volume).toReal ^ 2 ∧
        ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          Integrable (fun x => P t x * Laplacian.laplacian ψ x) volume ∧
          Integrable (fun x => fderiv ℝ (fderiv ℝ ψ) x (u t x) (u t x)) volume ∧
          (∫ x : Plane, P t x * Laplacian.laplacian ψ x) =
            -(∫ x : Plane, fderiv ℝ (fderiv ℝ ψ) x (u t x) (u t x)) := by
  have := finite_timeMeasure
  have hc := continuous_pressureClass hu
  obtain ⟨U, hU, hsection⟩ := hc.stronglyMeasurable.exists_stronglyMeasurable_jointLpRepresentative
  have hpath : MemLp (pressureClass hu) 2 (volume.comap (Subtype.val : Time → ℝ)) :=
    hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hU2 := memLp_prod_of_ae_eq_L2_sections hpath hU.aestronglyMeasurable (Eventually.of_forall hsection)
  let P : ℝ → Plane → ℝ := fun t x => extend U (t, x)
  have hP : StronglyMeasurable (Function.uncurry P) := stronglyMeasurable_extend hU
  have hP2 : MemLp (Function.uncurry P) 2 WeakEquation.spacetimeVolume := memLp_extend_spacetime hU2
  have : IsLocallyFiniteMeasure WeakEquation.spacetimeVolume := by
    unfold WeakEquation.spacetimeVolume
    infer_instance
  have hPlocal : LocallyIntegrableOn (Function.uncurry P) WeakEquation.spacetimeSlab :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hP2.locallyIntegrable (by norm_num))
  refine ⟨P, hP, hP2, hPlocal, fun t ht x => extend_eq_zero U ht x, ?_⟩
  intro t ht
  have hPt : P t =ᵐ[volume] CanonicalL2Pressure.pressure (hu.memLp t ht) := by
    have he : P t = fun x => U (⟨t, ht⟩, x) := funext (extend_apply U ht)
    rw [he]
    exact (hsection ⟨t, ht⟩).trans (coeFn_pressureClass hu ⟨t, ht⟩)
  have hm : MemLp (P t) 2 volume := (CanonicalL2Pressure.memLp_pressure (hu.memLp t ht)).ae_eq hPt.symm
  refine ⟨hPt, hm, ?_, ?_⟩
  · rw [eLpNorm_congr_ae hPt]
    exact CanonicalL2Pressure.norm_pressure_le (hu.memLp t ht)
  · intro ψ hψ hcψ
    have htst := CanonicalL2Pressure.weak_poisson (hu.memLp t ht) hψ hcψ
    have heq : (fun x => P t x * Laplacian.laplacian ψ x) =ᵐ[volume]
        (fun x => CanonicalL2Pressure.pressure (hu.memLp t ht) x * Laplacian.laplacian ψ x) := by
      filter_upwards [hPt] with x hx
      rw [hx]
    exact ⟨htst.1.congr heq.symm, htst.2.1, (integral_congr_ae heq).trans htst.2.2⟩

/-- For the actual constructed canonical field, its global strong L4
path is proved from the datum and family, rather than supplied as an oracle. -/
theorem exists_joint_pressure_constructed {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) {R : ℝ}
    (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) :
    ∃ P : ℝ → Plane → ℝ,
      StronglyMeasurable (Function.uncurry P) ∧
      MemLp (Function.uncurry P) 2 WeakEquation.spacetimeVolume ∧
      LocallyIntegrableOn (Function.uncurry P) WeakEquation.spacetimeSlab ∧
      ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
        MemLp (P t) 2 volume ∧
        (eLpNorm (P t) 2 volume).toReal ≤
          4 * (eLpNorm (BoundedEulerFlow.field w₀ R X t) 4 volume).toReal ^ 2 ∧
        ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          Integrable (fun x => P t x * Laplacian.laplacian ψ x) volume ∧
          Integrable (fun x => fderiv ℝ (fderiv ℝ ψ) x
            (BoundedEulerFlow.field w₀ R X t x) (BoundedEulerFlow.field w₀ R X t x)) volume ∧
          (∫ x : Plane, P t x * Laplacian.laplacian ψ x) =
            -(∫ x : Plane, fderiv ℝ (fderiv ℝ ψ) x
              (BoundedEulerFlow.field w₀ R X t x) (BoundedEulerFlow.field w₀ R X t x)) := by
  obtain ⟨P, hP, hP2, hPlocal, _, hslices⟩ := exists_joint_pressure
    (BoundedEulerGlobalL4Continuity.strongLp_four_field h1 hTop hsupport hX)
  exact ⟨P, hP, hP2, hPlocal, fun t ht => (hslices t ht).2⟩

/-- The bounded compact datum constructs both the actual regularized
family and an actual joint pressure with all tested spatial identities. -/
theorem exists_bounded_joint_pressure {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) :
    ∃ R > 0, (∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0) ∧
      ∃ (X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)) (P : ℝ → Plane → ℝ),
        (∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) ∧
        StronglyMeasurable (Function.uncurry P) ∧
        MemLp (Function.uncurry P) 2 WeakEquation.spacetimeVolume ∧
        LocallyIntegrableOn (Function.uncurry P) WeakEquation.spacetimeSlab ∧
        ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
          MemLp (P t) 2 volume ∧
          (eLpNorm (P t) 2 volume).toReal ≤
            4 * (eLpNorm (BoundedEulerFlow.field w₀ R X t) 4 volume).toReal ^ 2 ∧
          ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
            Integrable (fun x => P t x * Laplacian.laplacian ψ x) volume ∧
            Integrable (fun x => fderiv ℝ (fderiv ℝ ψ) x
              (BoundedEulerFlow.field w₀ R X t x) (BoundedEulerFlow.field w₀ R X t x)) volume ∧
            (∫ x : Plane, P t x * Laplacian.laplacian ψ x) =
              -(∫ x : Plane, fderiv ℝ (fderiv ℝ ψ) x
                (BoundedEulerFlow.field w₀ R X t x) (BoundedEulerFlow.field w₀ R X t x)) := by
  obtain ⟨R, hR, hsupp, X, hX, _⟩ := BoundedEulerFlow.exists_limit_regularFlow h1 hTop hc
  obtain ⟨P, hP⟩ := exists_joint_pressure_constructed h1 hTop hsupp hX
  exact ⟨R, hR, hsupp, X, P, hX, hP⟩

end EulerLean.Euler.JointPressure

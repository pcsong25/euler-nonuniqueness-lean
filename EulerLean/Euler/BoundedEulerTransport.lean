import EulerLean.Euler.BoundedEulerFlow
import EulerLean.Euler.UniformInverseTransport
import EulerLean.Euler.CanonicalUniformConvergence
import EulerLean.Euler.CanonicalContinuity
import EulerLean.Euler.FlowWeakTransport

/-!
# Actual bounded canonical transport from the constructed limit flow

The transported density is the literal inverse composition of the same
initial representative. Uniform convergence of the constructed inverse maps
gives actual strong L¹/Lq convergence. The genuine regularization errors
then identify the already constructed velocity with the actual canonical
convolution at every physical time and every spatial point.

This module supplies transport, strong paths and canonical identification;
it does not assert the Euler momentum equation, pressure, or Definition1.1.
-/

noncomputable section

namespace EulerLean.Euler.BoundedEulerTransport

open Set Filter MeasureTheory CompactLabelTransport
open scoped ENNReal Topology

theorem initial_memLp {w₀ : Plane → ℝ} (hwTop : MemLp w₀ ⊤ volume) {R : ℝ}
    (hsupport : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) R → w₀ x = 0)
    (p : ℝ≥0∞) : MemLp w₀ p volume :=
  hwTop.mono_exponent_of_measure_support_ne_top hsupport measure_closedBall_lt_top.ne le_top

/-- A fixed larger open ball contains the given closed support ball, even
when the closed-ball radius has not separately been assumed positive. -/
theorem zero_outside_open_ball {w₀ : Plane → ℝ} {R : ℝ}
    (hsupport : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) R → w₀ x = 0) :
    ∀ x : Plane, x ∉ Metric.ball (0 : Plane) (max R 0 + 1) → w₀ x = 0 := by
  intro x hx
  apply hsupport
  intro hc
  have hn : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hc
  apply hx
  simp only [Metric.mem_ball, dist_zero_right]
  linarith [le_max_left R 0]

/-- The actual inverse composition is jointly a.e. strongly measurable on
the physical slab. Nonsingularity of the inverse skew map handles null sets
of the chosen initial representative; pointwise measurability is not assumed. -/
theorem aestronglyMeasurable_inverse_composition
    {u F G : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u F G)
    (hG : Continuous (fun p : Icc (0 : ℝ) 1 × Plane => G p.1 p.2))
    {w₀ : Plane → ℝ} (hw₀ : AEStronglyMeasurable w₀ volume) :
    AEStronglyMeasurable (fun p : ℝ × Plane => w₀ (G p.1 p.2)) WeakEquation.spacetimeVolume := by
  let μ : Measure (Icc (0 : ℝ) 1 × Plane) :=
    (volume : Measure (Icc (0 : ℝ) 1)).prod (volume : Measure Plane)
  have hskew : MeasurePreserving (fun p : Icc (0 : ℝ) 1 × Plane => (p.1, G p.1 p.2)) μ μ :=
    (MeasurePreserving.id (volume : Measure (Icc (0 : ℝ) 1))).skew_product
      (g := fun t : Icc (0 : ℝ) 1 => G t) hG.measurable
      (Eventually.of_forall fun t => (hflow.inverse_at t t.2).inverse_measurePreserving.map_eq)
  have hlabel : AEStronglyMeasurable
      (fun p : Icc (0 : ℝ) 1 × Plane => w₀ (G p.1 p.2)) μ :=
    hw₀.comp_snd.comp_quasiMeasurePreserving hskew.quasiMeasurePreserving
  have htime : MeasurePreserving ((↑) : Icc (0 : ℝ) 1 → ℝ)
      (volume : Measure (Icc (0 : ℝ) 1)) ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    measurePreserving_subtype_coe measurableSet_Icc
  have hcoords : MeasurePreserving
      (fun p : Icc (0 : ℝ) 1 × Plane => ((p.1 : ℝ), p.2)) μ WeakEquation.spacetimeVolume := by
    rw [Flow.spacetimeVolume_eq_restrictedTime_prod, Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact htime.prod (MeasurePreserving.id (volume : Measure Plane))
  have hemb : MeasurableEmbedding (fun p : Icc (0 : ℝ) 1 × Plane => ((p.1 : ℝ), p.2)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id
  rw [← hcoords.map_eq]
  exact hemb.aestronglyMeasurable_map_iff.mpr hlabel

/-- The same initial representative composed with the actual limit inverse. -/
def vorticity (w₀ : Plane → ℝ) (R : ℝ) (X : ℕ → ℝ → C(Labels R, Plane))
    (t : ℝ) (x : Plane) : ℝ := w₀ (BoundedEulerFlow.inverse w₀ R X t x)

section Construction

variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
  {X : ℕ → ℝ → C(Labels R, Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))

include h1 hTop hsupport hX

theorem exactTransport :
    Flow.ExactTransport (vorticity w₀ R X) w₀ (BoundedEulerFlow.forward w₀ R X) :=
  CompactLabelTransport.exactTransport (fun t ht =>
    (BoundedEulerFlow.flow_properties h1 hTop hsupport hX).regularFlow.inverse_at t ht)

theorem initial_vorticity : vorticity w₀ R X 0 = w₀ := by
  funext x
  exact congrArg w₀ ((BoundedEulerFlow.flow_properties h1 hTop hsupport hX).inverse_initial x)

theorem vorticity_measurable :
    AEStronglyMeasurable (fun p : ℝ × Plane => vorticity w₀ R X p.1 p.2)
      WeakEquation.spacetimeVolume := by
  have hf := BoundedEulerFlow.flow_properties h1 hTop hsupport hX
  exact aestronglyMeasurable_inverse_composition hf.regularFlow hf.inverse_continuous
    h1.aestronglyMeasurable

theorem velocity_measurable :
    AEStronglyMeasurable (Function.uncurry (BoundedEulerFlow.field w₀ R X))
      WeakEquation.spacetimeVolume := by
  have hc := (RegularizedVelocityLimit.limitVelocity_properties h1 hTop hsupport hX).2.1
  apply ContinuousOn.aestronglyMeasurable (s := WeakEquation.spacetimeSlab) _
    (isOpen_Ioo.prod isOpen_univ).measurableSet
  exact hc.mono (prod_mono Ioo_subset_Icc_self subset_rfl)

theorem memLp_vorticity (p : ℝ≥0∞) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    MemLp (vorticity w₀ R X t) p volume :=
  (initial_memLp hTop hsupport p).comp_measurePreserving
    ((BoundedEulerFlow.flow_properties h1 hTop hsupport hX).regularFlow.inverse_at t ht).inverse_measurePreserving

theorem norms (p : ℝ≥0∞) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    eLpNorm (vorticity w₀ R X t) p volume = eLpNorm w₀ p volume :=
  eLpNorm_comp_measurePreserving h1.aestronglyMeasurable
    ((BoundedEulerFlow.flow_properties h1 hTop hsupport hX).regularFlow.inverse_at t ht).inverse_measurePreserving

/-- The literal same transported representative has genuine strong paths
in every finite Lp space with p≥1. -/
theorem strongLp (p : ℝ≥0∞) (hp : 1 ≤ p) (hpf : p ≠ ⊤) :
    StrongLpPath (vorticity w₀ R X) p hp volume := by
  have hf := BoundedEulerFlow.flow_properties h1 hTop hsupport hX
  exact strongLpPath_inverse_transport hf.regularFlow hf.inverse_continuous hp hpf
    (initial_memLp hTop hsupport p)

/-- Every inverse convergence, MP, displacement and representation input
of the simultaneous strong transport theorem is discharged by the actual
constructed family. The common support radius precedes all indices. -/
theorem uniformStrongLp_one_and_q {q : ℝ} (hq : 1 < q) :
    Compactness.UniformStrongLpConvergence
        (fun n => RegularizedEuler.vorticity n R w₀ (X n)) (vorticity w₀ R X) 1 le_rfl volume ∧
      Compactness.UniformStrongLpConvergence
        (fun n => RegularizedEuler.vorticity n R w₀ (X n)) (vorticity w₀ R X)
        (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq) volume := by
  have hf := BoundedEulerFlow.flow_properties h1 hTop hsupport hX
  have hU : 0 ≤ (2 * Real.pi + 1) * RegularizedEuler.initialNorm w₀ :=
    mul_nonneg (by positivity) (RegularizedEuler.initialNorm_nonneg w₀)
  have hR : 0 < max R 0 + 1 := by linarith [le_max_right R 0]
  exact UniformInverseTransport.uniformStrongLp_one_and_q_of_uniform_inverse_maps hq h1
    (initial_memLp hTop hsupport (ENNReal.ofReal q)) hf.inverse_convergence
    (fun n t ht => ((hX n).regularFlow.inverse_at t ht).inverse_measurePreserving)
    (fun t ht => (hf.regularFlow.inverse_at t ht).inverse_measurePreserving) hU hR
    (fun n t ht => Eventually.of_forall (hf.approximate_inverse_displacement n t ht))
    (fun t ht => Eventually.of_forall (hf.inverse_displacement t ht))
    (Eventually.of_forall (zero_outside_open_ball hsupport))
    (fun _ _ _ => Eventually.of_forall fun _ => rfl)
    (fun n => (hX n).strongLp 1 le_rfl (by simp))
    (fun n => (hX n).strongLp (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq) ENNReal.ofReal_ne_top)

/-- Strong vorticity convergence and the actual vanishing canonical errors
identify the already constructed velocity, at every time and every point. -/
theorem field_eq_canonicalVelocity (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    BoundedEulerFlow.field w₀ R X t x = canonicalVelocity (vorticity w₀ R X t) x := by
  have hconv := uniformStrongLp_one_and_q h1 hTop hsupport hX (q := 3) (by norm_num)
  exact eq_canonicalVelocity_of_uniformStrongLp_and_error (q := 3) (by norm_num) hconv.1 hconv.2
    (RegularizedVelocityLimit.limitVelocity_properties h1 hTop hsupport hX).1
    (RegularizedVelocityLimit.regularizationError_tendsto_zero w₀)
    (fun n t ht x => (hX n).canonical_error t ht x) t ht x

/-- The canonical predicate includes actual absolute convergence of the
singular convolution, in addition to the proved equality. -/
theorem isCanonicalVelocity :
    IsCanonicalVelocity (vorticity w₀ R X) (BoundedEulerFlow.field w₀ R X) := by
  intro t ht
  exact Eventually.of_forall fun x =>
    ⟨integrable_vorticity_smul_kernel_of_two_lt (q := 3) (by norm_num)
      (memLp_vorticity h1 hTop hsupport hX 1 t ht)
      (memLp_vorticity h1 hTop hsupport hX (ENNReal.ofReal 3) t ht) x,
      field_eq_canonicalVelocity h1 hTop hsupport hX t ht x⟩

/-- Actual strong local L² velocity paths follow from the actual common
strong vorticity paths and the now proved canonical integral identity. -/
theorem strongLocalL2Path_field : StrongLocalL2Path (BoundedEulerFlow.field w₀ R X) := by
  exact strongLocalL2Path_of_isCanonicalVelocity (q := 3) (by norm_num)
    (strongLp h1 hTop hsupport hX 1 le_rfl (by simp))
    (strongLp h1 hTop hsupport hX (ENNReal.ofReal 3)
      (one_le_ofReal_of_one_lt (by norm_num : (1 : ℝ) < 3)) ENNReal.ofReal_ne_top)
    (isCanonicalVelocity h1 hTop hsupport hX)

end Construction

/-- The bounded canonical transport construction has no supplied flow,
inverse-convergence, strong-density or canonical oracle. This concludes
transport and canonical regularity only, with no momentum/pressure assertion. -/
theorem exists_bounded_canonical_transport {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) :
    ∃ R > 0, (∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0) ∧
      ∃ X : ℕ → ℝ → C(Labels R, Plane),
        (∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) ∧
        BoundedEulerFlow.Conclusion w₀ R X ∧
        Flow.ExactTransport (vorticity w₀ R X) w₀ (BoundedEulerFlow.forward w₀ R X) ∧
        vorticity w₀ R X 0 = w₀ ∧
        AEStronglyMeasurable (fun p : ℝ × Plane => vorticity w₀ R X p.1 p.2) WeakEquation.spacetimeVolume ∧
        (∀ p : ℝ≥0∞, ∀ hp : 1 ≤ p, p ≠ ⊤ → StrongLpPath (vorticity w₀ R X) p hp volume) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, BoundedEulerFlow.field w₀ R X t x = canonicalVelocity (vorticity w₀ R X t) x) ∧
        StrongLocalL2Path (BoundedEulerFlow.field w₀ R X) := by
  obtain ⟨R, hR, hsupp, X, hX, hf⟩ := BoundedEulerFlow.exists_limit_regularFlow h1 hTop hc
  exact ⟨R, hR, hsupp, X, hX, hf, exactTransport h1 hTop hsupp hX,
    initial_vorticity h1 hTop hsupp hX, vorticity_measurable h1 hTop hsupp hX,
    strongLp h1 hTop hsupp hX, field_eq_canonicalVelocity h1 hTop hsupp hX,
    strongLocalL2Path_field h1 hTop hsupp hX⟩

end EulerLean.Euler.BoundedEulerTransport

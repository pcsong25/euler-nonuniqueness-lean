import EulerLean.Euler.CanonicalMollifierSequence
import EulerLean.Euler.CanonicalFlowContinuity
import EulerLean.Euler.OsgoodFlowApproximation
import EulerLean.Euler.MeasurePreservingLimit

/-!
# Measure-preserving flow of the actual bounded canonical field

The explicit normalized smooth approximations converge uniformly as fields.
Genuine forward/backward Osgood stability proves convergence of their actual
two-time maps. Both approximating maps preserve Lebesgue measure, so Fatou
and the proved pointwise inverse identities give measure preservation of the
actual unmollified maps. All regular-Lagrangian-flow properties are then
assembled. The vorticity is prescribed; Euler self-consistency and the
across-cutoff inverse compactness of Section 6.1 are not asserted.
-/

noncomputable section

namespace EulerLean.Euler.CanonicalRegularFlow

open Set Filter MeasureTheory
open scoped ENNReal Topology

def forward (ω : ℝ → Plane → ℝ) (t : ℝ) (x : Plane) : Plane :=
  canonicalTwoTimeFlow ω t 0 x

def inverse (ω : ℝ → Plane → ℝ) (t : ℝ) (x : Plane) : Plane :=
  canonicalTwoTimeFlow ω 0 t x

section Vorticity

variable {ω : ℝ → Plane → ℝ} {M : ℝ}
  (h1 : StrongLpPath ω 1 le_rfl volume)
  (h3 : StrongLpPath ω 3 (by norm_num) volume)
  (hTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) ⊤ volume)
  (hM : ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M)

include h1 h3 hTop hM

theorem tendstoUniformlyOn_flowSequence :
    TendstoUniformlyOn
      (fun n (p : ℝ × ℝ × Plane) => CanonicalMollifierSequence.flowSequence ω n p.1 p.2.1 p.2.2)
      (fun p => canonicalTwoTimeFlow ω p.1 p.2.1 p.2.2) atTop
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
  have hM0 : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
    (hM 0 (by norm_num))
  let U : ℝ := (2 * Real.pi + 1) * M
  let A : ℝ := 1 + 2 * U
  let C : ℝ := (28 * Real.pi + 8) * M
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA1 : 1 ≤ A := by dsimp [A]; linarith
  apply Osgood.tendstoUniformlyOn_twoTimeFlow_fields
    (F := fun t x => canonicalVelocity (ω t) x)
    (Fn := CanonicalMollifierSequence.velocitySequence ω) hU hA hC (by rfl)
    (continuousOn_canonicalVelocity_spacetime h1 h3 hTop)
    (fun n => (CanonicalMollifiedFlow.isC1FieldOn
      (MollifierApproximation.contDiff_mollifier n)
      (MollifierApproximation.hasCompactSupport_mollifier n) h1 h3 hTop hM).continuousOn)
    (fun t ht x => norm_canonicalVelocity_le_uniform_one_top
      (h1.memLp t ht) (hTop t ht) (hM t ht) x)
    (fun n => CanonicalMollifierSequence.norm_velocitySequence_le h1 hTop hM n)
    (fun t ht x y hxy => Osgood.canonicalVelocity_sub_le_osgood
      (h1.memLp t ht) (hTop t ht) (hM t ht) hA1 x y hxy)
    (fun n => CanonicalMollifierSequence.osgood_velocitySequence h1 h3 hTop hM n hA1)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := CanonicalMollifierSequence.uniform_approximation h1 hTop hM hε
  filter_upwards [eventually_ge_atTop N] with n hn p hp
  rw [dist_eq_norm]
  change ‖canonicalVelocity (ω p.1) p.2 -
    CanonicalMollifierSequence.velocitySequence ω n p.1 p.2‖ < ε
  rw [norm_sub_rev]
  exact hN n hn p.1 hp.1 p.2

/-- Measurability of any fixed pair of actual physical times follows from
the already proved joint continuity, before any measure limit argument. -/
theorem measurable_twoTimeFlow {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Measurable (canonicalTwoTimeFlow ω t s) := by
  exact ((continuous_canonicalTwoTimeFlow h1 h3 hTop hM).comp
    (show Continuous (fun x : Plane =>
      ((⟨t, ht⟩ : Icc (0 : ℝ) 1), (⟨s, hs⟩ : Icc (0 : ℝ) 1), x)) by fun_prop)).measurable

/-- Actual smooth approximations and their genuine inverse limits prove
Lebesgue measure preservation of every unmollified two-time map. -/
theorem measurePreserving_twoTimeFlow {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    MeasurePreserving (canonicalTwoTimeFlow ω t s) volume volume := by
  have hconv := tendstoUniformlyOn_flowSequence h1 h3 hTop hM
  apply MeasurePreservingLimit.measurePreserving_of_ae_tendsto_inverse
    (measurable_twoTimeFlow h1 h3 hTop hM hs ht)
    (measurable_twoTimeFlow h1 h3 hTop hM ht hs)
    (fun n => CanonicalMollifierSequence.measurePreserving_flowSequence h1 h3 hTop hM n hs ht)
    (fun n => CanonicalMollifierSequence.measurePreserving_flowSequence h1 h3 hTop hM n ht hs)
    (Eventually.of_forall fun x => hconv.tendsto_at (x := (t, s, x)) ⟨ht, hs, mem_univ x⟩)
    (Eventually.of_forall fun x => hconv.tendsto_at (x := (s, t, x)) ⟨hs, ht, mem_univ x⟩)
  exact fun x => ((canonicalTwoTimeFlow_properties h1 h3 hTop hM).2.2 s hs t ht).2 x |>.2

theorem inverse_at {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Flow.IsAEMeasurePreservingInverse (forward ω t) (inverse ω t) := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hi := ((canonicalTwoTimeFlow_properties h1 h3 hTop hM).2.2 0 hz t ht).2
  exact ⟨measurePreserving_twoTimeFlow h1 h3 hTop hM hz ht,
    measurable_twoTimeFlow h1 h3 hTop hM ht hz,
    Eventually.of_forall (fun x => (hi x).1), Eventually.of_forall (fun x => (hi x).2)⟩

/-- Genuine bounded canonical field data construct the full invertible
measure-preserving regular flow. The common good-label set is the plane. -/
theorem isInvertibleRegularLagrangianFlow :
    Flow.IsInvertibleRegularLagrangianFlow (fun t => canonicalVelocity (ω t))
      (forward ω) (inverse ω) := by
  refine ⟨(measurable_canonical_forward_inverse h1 h3 hTop hM).1,
    fun t ht => inverse_at h1 h3 hTop hM ht, Eventually.of_forall ?_⟩
  intro x
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hp := (canonicalTwoTimeFlow_properties h1 h3 hTop hM).1 0 hz x
  refine ⟨hp.1.contDiffOn.absolutelyContinuousOnInterval, hp.2.1, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (hp.2.2 t ⟨ht.1.le, ht.2.le⟩).1

end Vorticity

end EulerLean.Euler.CanonicalRegularFlow

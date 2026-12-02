import EulerLean.Euler.CanonicalSpatialCompactness
import EulerLean.Euler.CanonicalContinuity
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Actual fixed-time local-L2 compactness from finite vorticity norms

Source PDF65, the fixed-time compactness step in Lemma6.3. The already
proved spatial compact closure on the CLOSED observation ball is mapped
continuously into the actual L2 classes for planar measure restricted to
the OPEN observation ball. A genuine measurable retraction, equal to the
identity on the closed ball, defines a finite pushforward measure there.
Primary bounded-continuous-to-Lp and measure-preserving pullback operators
prove all memberships and continuity before compactness is transferred.

No global velocity L2, vorticity infinity bound, common compact support,
time equicontinuity or compactness oracle is used. Space-time compactness
and the common diagonal subsequence remain separate.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalLocalSpatialCompactness

open Set Filter MeasureTheory Metric CanonicalSpatialCompactness
open scoped ENNReal Topology BoundedContinuousFunction

def retraction (r : ℝ) (hr : 0 ≤ r) : Plane → closedBall (0 : Plane) r :=
  Function.extend Subtype.val id (fun _ => ⟨0, by simpa only [mem_closedBall, dist_self] using hr⟩)

theorem measurable_retraction (r : ℝ) (hr : 0 ≤ r) : Measurable (retraction r hr) :=
  (MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet).measurable_extend
    measurable_id measurable_const

theorem retraction_coe (r : ℝ) (hr : 0 ≤ r) (x : closedBall (0 : Plane) r) :
    retraction r hr x = x :=
  Subtype.val_injective.extend_apply id _ x

/-- The genuine finite-measure local quotient map, defined by primary Lp operators. -/
def toLocalLp (r : ℝ) (hr : 0 ≤ r) (f : closedBall (0 : Plane) r →ᵇ Plane) :
    Lp Plane 2 (volume.restrict (ball (0 : Plane) r)) := by
  let μ : Measure Plane := volume.restrict (ball (0 : Plane) r)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let ν := Measure.map (retraction r hr) μ
  have hm : MeasurePreserving (retraction r hr) μ ν := ⟨measurable_retraction r hr, rfl⟩
  exact Lp.compMeasurePreserving (retraction r hr) hm (BoundedContinuousFunction.toLp 2 ν ℝ f)

theorem continuous_toLocalLp (r : ℝ) (hr : 0 ≤ r) : Continuous (toLocalLp r hr) := by
  let μ : Measure Plane := volume.restrict (ball (0 : Plane) r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let ν := Measure.map (retraction r hr) μ
  have hm : MeasurePreserving (retraction r hr) μ ν := ⟨measurable_retraction r hr, rfl⟩
  exact (Lp.isometry_compMeasurePreserving (E := Plane) (p := 2) hm).continuous.comp
    (BoundedContinuousFunction.toLp (E := Plane) 2 ν ℝ).continuous

/-- The map agrees a.e. with the original continuous field on the observation ball. -/
theorem coeFn_toLocalLp (r : ℝ) (hr : 0 ≤ r) (f : closedBall (0 : Plane) r →ᵇ Plane) :
    ∀ᵐ x ∂volume.restrict (ball (0 : Plane) r),
      ∀ hx : x ∈ closedBall (0 : Plane) r, toLocalLp r hr f x = f ⟨x, hx⟩ := by
  let μ : Measure Plane := volume.restrict (ball (0 : Plane) r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let ν := Measure.map (retraction r hr) μ
  have hm : MeasurePreserving (retraction r hr) μ ν := ⟨measurable_retraction r hr, rfl⟩
  have hfirst := Lp.coeFn_compMeasurePreserving (BoundedContinuousFunction.toLp (E := Plane) 2 ν ℝ f) hm
  have hsecond := hm.quasiMeasurePreserving.ae (BoundedContinuousFunction.coeFn_toLp 2 ν ℝ f)
  filter_upwards [hfirst, hsecond] with x h1 h2
  intro hx
  change Lp.compMeasurePreserving _ hm _ x = _
  rw [h1]
  change ((BoundedContinuousFunction.toLp (E := Plane) 2 ν ℝ f) : _ → Plane) (retraction r hr x) = _
  rw [h2]
  exact congrArg f (retraction_coe r hr ⟨x, hx⟩)

def velocityClass {q : ℝ} (hq : 2 < q) (r : ℝ) {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hqq : MemLp ω (ENNReal.ofReal q) volume) :
    Lp Plane 2 (volume.restrict (ball (0 : Plane) r)) :=
  (memLp_two_canonicalVelocity_restrict_ball hq h1 hqq r).toLp (canonicalVelocity ω)

theorem toLocalLp_restrictedVelocity {q : ℝ} (hq : 2 < q) (r : ℝ) (hr : 0 ≤ r)
    {ω : Plane → ℝ} (h1 : MemLp ω 1 volume) (hqq : MemLp ω (ENNReal.ofReal q) volume) :
    toLocalLp r hr (restrictedVelocity hq (closedBall (0 : Plane) r) h1 hqq) =
      velocityClass hq r h1 hqq := by
  apply Lp.ext
  filter_upwards [coeFn_toLocalLp r hr (restrictedVelocity hq (closedBall (0 : Plane) r) h1 hqq),
    (memLp_two_canonicalVelocity_restrict_ball hq h1 hqq r).coeFn_toLp,
    ae_restrict_mem measurableSet_ball] with x hleft hright hx
  exact (hleft (ball_subset_closedBall hx)).trans hright.symm

/-- Actual local-L2 quotient compactness; only one finite L1+Lq bound is supplied. -/
theorem isCompact_closure_range {ι : Type*} {q M r : ℝ} (hq : 2 < q) (hr : 0 < r)
    (ω : ι → Plane → ℝ) (h1 : ∀ i, MemLp (ω i) 1 volume)
    (hqq : ∀ i, MemLp (ω i) (ENNReal.ofReal q) volume)
    (hM : ∀ i, (eLpNorm (ω i) 1 volume).toReal +
      (eLpNorm (ω i) (ENNReal.ofReal q) volume).toReal ≤ M) :
    IsCompact (closure (range (fun i => velocityClass hq r (h1 i) (hqq i)))) := by
  let F := fun i => restrictedVelocity hq (closedBall (0 : Plane) r) (h1 i) (hqq i)
  have hc := (CanonicalSpatialCompactness.isCompact_closure_range hq
    (closedBall (0 : Plane) r) ω h1 hqq hM).image (continuous_toLocalLp r hr.le)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro _ ⟨i, rfl⟩
  exact ⟨F i, subset_closure (mem_range_self i), toLocalLp_restrictedVelocity hq r hr.le (h1 i) (hqq i)⟩

end EulerLean.Euler.CanonicalLocalSpatialCompactness

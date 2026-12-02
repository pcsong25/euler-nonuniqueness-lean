import EulerLean.Euler.CanonicalBackwardFlow
import EulerLean.Euler.BoundedLpPathContinuity

/-!
# Genuine local L1 continuity of every bounded Euler inverse family

Every actual bounded compact-data evolution supplies strong L3 and conserved
finite norms from exact transport. Its actual canonical inverse maps are
jointly continuous and have a genuine pointwise displacement bound. On each
finite label ball these provide a stationary integrable majorant, so primary
DCT gives continuous L1 classes for the canonical inverse maps.

The already proved per-time a.e. equality identifies these classes with the
SAME evolution's original inverse maps at every time, including endpoints.
Only approximate per-evolution continuity is concluded. There is NO common
temporal Lipschitz claim for inverse maps. The stationary bound may depend
on this evolution's actual initial infinity norm; that dependence is used
only for individual continuity, not as a uniform compactness estimate.
No inverse-path L1 continuity, map existence or flow regularity certificate
is supplied as an extra hypothesis.
-/

noncomputable section
namespace EulerLean.Euler.EulerInverseL1Path
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

/-- Each actual bounded-data Euler inverse has a continuous local L1 class
path. No uniform temporal Lipschitz bound is assigned to inverse maps. -/
theorem exists_continuous_classes {p : ℝ} {hp : 1 < p} {w₀ : Plane → ℝ}
    (e : LagrangianEulerEvolution p hp w₀) (h1 : MemLp w₀ 1 volume)
    (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) {R : ℝ} (hR : 0 < R) :
    ∃ hY : ∀ t : Icc (0 : ℝ) 1, MemLp (e.inverseFlow t) 1 (volume.restrict (ball (0 : Plane) R)),
      Continuous (fun t : Icc (0 : ℝ) 1 ↦ (hY t).toLp (e.inverseFlow t)) := by
  let μ : Measure Plane := volume.restrict (ball (0 : Plane) R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have h3 := BoundedEvolutionLpRegularity.strongLp_three e h1 hTop hc
  have hnorm := EvolutionCanonicalFlow.norm_bounds e h1 hTop
  let M : ℝ := (eLpNorm w₀ 1 volume).toReal+(eLpNorm w₀ ⊤ volume).toReal
  have htop (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := (hnorm t ht).1
  have hM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (eLpNorm (e.vorticity t) 1 volume).toReal+(eLpNorm (e.vorticity t) ⊤ volume).toReal ≤ M :=
    (hnorm t ht).2.le
  let U : ℝ := (2*Real.pi+1)*M
  have hU : 0 ≤ U := by dsimp only [U,M]; positivity
  let g (t : Icc (0 : ℝ) 1) : Plane → Plane := CanonicalRegularFlow.inverse e.vorticity t
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hm (t : Icc (0 : ℝ) 1) : Measurable (g t) :=
    (CanonicalRegularFlow.measurePreserving_twoTimeFlow e.vorticity_l1 h3 htop hM t.property hz).measurable
  have hb (t : Icc (0 : ℝ) 1) : ∀ᵐ x ∂μ, ‖g t x‖ ≤ R+U := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hxr
    have hd := ((canonicalTwoTimeFlow_properties e.vorticity_l1 h3 htop hM).1 t t.property x).2.2 0 hz
    have hdx : ‖g t x-x‖ ≤ U*t := by
      simpa only [g,CanonicalRegularFlow.inverse,zero_sub,abs_neg,abs_of_nonneg t.property.1] using hd.2.1
    have hx : ‖x‖ ≤ R := (mem_ball_zero_iff.mp hxr).le
    have hn : ‖g t x‖ ≤ ‖g t x-x‖+‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (g t x-x) x
    have hUt := mul_le_of_le_one_right hU t.property.2
    linarith
  have hct (x : Plane) : Continuous (fun t : Icc (0 : ℝ) 1 ↦ g t x) :=
    (continuous_canonical_forward_inverse e.vorticity_l1 h3 htop hM).2.comp
      (show Continuous (fun t : Icc (0 : ℝ) 1 ↦ (t,x)) by fun_prop)
  have hB : 0 ≤ R+U := by positivity
  let hg (t : Icc (0 : ℝ) 1) : MemLp (g t) 1 μ := MemLp.of_bound (hm t).aestronglyMeasurable (R+U) (hb t)
  have hcg : Continuous (fun t ↦ (hg t).toLp (g t)) :=
    BoundedLpPathContinuity.continuous_l1 hB hm hb (Eventually.of_forall hct)
  have heq (t : Icc (0 : ℝ) 1) : e.inverseFlow t =ᵐ[μ] g t :=
    (EvolutionCanonicalFlow.inverse_eq_canonical_inverse e h1 hTop h3 t t.property).filter_mono
      (ae_mono Measure.restrict_le_self)
  let hY (t : Icc (0 : ℝ) 1) : MemLp (e.inverseFlow t) 1 μ := (hg t).ae_eq (heq t).symm
  refine ⟨hY,?_⟩
  have hclasses (t : Icc (0 : ℝ) 1) : (hY t).toLp (e.inverseFlow t)=(hg t).toLp (g t) := by
    apply Lp.ext
    exact (hY t).coeFn_toLp.trans ((heq t).trans (hg t).coeFn_toLp.symm)
  simpa only [hclasses] using hcg

end EulerLean.Euler.EulerInverseL1Path

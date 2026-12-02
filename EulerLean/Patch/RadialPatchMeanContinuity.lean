/-
Actual moving-profile patch means. A continuous parameter-angle radius
with a common finite upper bound gives a genuine common compact density
carrier. The real pi^-1 indicator height and true weighted integrability
precede dominated convergence. At each fixed parameter its actual null
radial boundary makes the changing indicator eventually constant almost
everywhere, yielding continuity of the literal domain integral.

No density transport, assigned continuous mean, centroid orbit or PDE is
assumed. The norm bound uses the actual density integral and becomes a
probability average bound only after genuine unit mass is supplied.
-/
import EulerLean.Patch.RadialDensityPath
import EulerLean.Patch.CenteredDensityEstimate

noncomputable section
namespace EulerLean.Patch.RadialPatchMeanContinuity
open Set Filter MeasureTheory Euler
open scoped Topology

def mean {A:Type*} (R:A→ℝ→ℝ) (G:A→Plane→Plane) (a:A):Plane :=
  ∫y:Plane,RadialAreaCentroid.density (R a) y • G a y

theorem density_nonneg_le (R:ℝ→ℝ) (y:Plane):
    0≤RadialAreaCentroid.density R y ∧ RadialAreaCentroid.density R y≤Real.pi⁻¹ := by
  by_cases hy:y∈RadialDomain.domain R
  · simp only [RadialAreaCentroid.density,indicator_of_mem hy]
    exact ⟨(inv_pos.mpr Real.pi_pos).le,le_rfl⟩
  · simp only [RadialAreaCentroid.density,indicator_of_notMem hy]
    exact ⟨le_rfl,(inv_pos.mpr Real.pi_pos).le⟩

theorem density_zero_outside {R:ℝ→ℝ} {B:ℝ} (hB:∀θ,R θ≤B) {y:Plane}
    (hy:y∉Metric.closedBall (0:Plane) B):RadialAreaCentroid.density R y=0 := by
  apply indicator_of_notMem
  intro hd
  exact hy (by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hd.le.trans (hB _))

theorem integrable_weighted {A:Type*} [TopologicalSpace A] {R:A→ℝ→ℝ} {G:A→Plane→Plane}
    (hR:Continuous (Function.uncurry R)) {B:ℝ} (hB:∀a θ,R a θ≤B)
    (hG:Continuous (Function.uncurry G)) (a:A):
    Integrable (fun y:Plane=>RadialAreaCentroid.density (R a) y • G a y) volume := by
  exact CenteredDensityEstimate.integrable_weighted (RadialDensityPath.memLp hR a ⊤)
    (Eventually.of_forall (fun y hy=>density_zero_outside (hB a) hy))
    ((hG.comp (continuous_const.prodMk continuous_id)).continuousOn)

theorem norm_mean_le {A:Type*} [TopologicalSpace A] {R:A→ℝ→ℝ} {G:A→Plane→Plane}
    (hR:Continuous (Function.uncurry R)) {B U:ℝ} (hB:∀a θ,R a θ≤B)
    (hG:Continuous (Function.uncurry G)) (hBound:∀a y,‖G a y‖≤U) (a:A):
    ‖mean R G a‖≤U*(∫y:Plane,RadialAreaCentroid.density (R a) y) := by
  have hi:=integrable_weighted hR hB hG a
  have hμ:Integrable (RadialAreaCentroid.density (R a)) volume:=
    (memLp_one_iff_integrable.mp (RadialDensityPath.memLp hR a 1))
  apply (norm_integral_le_integral_norm _).trans
  have hh:=integral_mono hi.norm (hμ.mul_const U) (fun y=>by
    rw [norm_smul,Real.norm_of_nonneg (density_nonneg_le (R a) y).1]
    exact mul_le_mul_of_nonneg_left (hBound a y) (density_nonneg_le (R a) y).1)
  rw [integral_mul_const] at hh
  exact hh.trans_eq (mul_comm _ _)

theorem continuous_mean {A:Type*} [TopologicalSpace A] [FirstCountableTopology A]
    {R:A→ℝ→ℝ} {G:A→Plane→Plane} (hR:Continuous (Function.uncurry R))
    {B U:ℝ} (hB:∀a θ,R a θ≤B) (_hU:0≤U)
    (hG:Continuous (Function.uncurry G)) (hBound:∀a y,‖G a y‖≤U):Continuous (mean R G) := by
  let bound:Plane→ℝ:=(Metric.closedBall (0:Plane) B).indicator (fun _=>Real.pi⁻¹*U)
  have hI:Integrable bound volume:=
    ((continuous_const:Continuous (fun _:Plane=>Real.pi⁻¹*U)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:Plane) B)).integrable_indicator measurableSet_closedBall
  have hDom (a:A):∀y:Plane,‖RadialAreaCentroid.density (R a) y • G a y‖≤bound y := by
    intro y
    change _ ≤ (Metric.closedBall (0:Plane) B).indicator (fun _=>Real.pi⁻¹*U) y
    by_cases hy:y∈Metric.closedBall (0:Plane) B
    · rw [indicator_of_mem hy,norm_smul,Real.norm_of_nonneg (density_nonneg_le (R a) y).1]
      exact mul_le_mul (density_nonneg_le (R a) y).2 (hBound a y) (norm_nonneg _) (inv_pos.mpr Real.pi_pos).le
    · rw [density_zero_outside (hB a) hy,zero_smul,norm_zero,indicator_of_notMem hy]
  apply continuous_iff_continuousAt.mpr
  intro a
  change ContinuousAt (fun b:A=>∫y:Plane,RadialAreaCentroid.density (R b) y • G b y) a
  apply continuousAt_of_dominated (bound:=bound)
  · exact Eventually.of_forall (fun b=>(integrable_weighted hR hB hG b).aestronglyMeasurable)
  · exact Eventually.of_forall (fun b=>Eventually.of_forall (hDom b))
  · exact hI
  · have hRa:Continuous (R a):=hR.comp (continuous_const.prodMk continuous_id)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (RadialBoundaryNull.volume_boundary hRa (hB a))] with y hy
    have he:∀ᶠb in 𝓝 a,RadialAreaCentroid.density (R b) y=RadialAreaCentroid.density (R a) y := by
      filter_upwards [RadialDensityPath.indicator_eventually_eq hR hy] with b hb
      by_cases ha:y∈RadialDomain.domain (R a)
      · simp only [RadialAreaCentroid.density,indicator_of_mem (hb.mpr ha),indicator_of_mem ha]
      · simp only [RadialAreaCentroid.density,indicator_of_notMem (fun hh=>ha (hb.mp hh)),indicator_of_notMem ha]
    have hGy:Continuous (fun b:A=>G b y):=hG.comp
      (continuous_id.prodMk (continuous_const:Continuous (fun _:A=>y)))
    have ht: Tendsto (fun b:A=>RadialAreaCentroid.density (R a) y • G b y) (𝓝 a)
        (𝓝 (RadialAreaCentroid.density (R a) y • G a y)):=
      (hGy.const_smul (RadialAreaCentroid.density (R a) y)).tendsto a
    apply ht.congr'
    filter_upwards [he] with b hb
    rw [hb]

end EulerLean.Patch.RadialPatchMeanContinuity

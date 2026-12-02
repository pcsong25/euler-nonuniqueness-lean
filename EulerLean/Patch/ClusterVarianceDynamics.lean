import EulerLean.Patch.MaterialMoment
import EulerLean.Patch.CentroidDynamics
import EulerLean.Patch.CorrectedEnergyStatic
import EulerLean.Patch.LogEnergyCancellation

/-!
# Actual internal/exterior cluster variance dynamics

One actual bounded-speed invertible MP regular Lagrangian flow transports
all components. Actual initial patch properties, coarse support and true
centering justify every weighted integral before the internal/exterior
split. The exterior field is the actual transport field minus the actual
canonical signed cluster field. No variance equation is an input.
-/

noncomputable section

namespace EulerLean.Patch.ClusterVarianceDynamics

open Set Filter MeasureTheory Measure Euler TransportMoment
open scoped ENNReal Topology NNReal

def clusterVorticity {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (t : ℝ) : Plane → ℝ :=
  ClusterEnergy.vorticity ε (fun j => μ j t)

def exteriorField {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  u t x - canonicalVelocity (clusterVorticity ε μ t) x

def exteriorVarianceRate {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (i : ι) (t : ℝ) : ℝ :=
  2 * ∫ x : Plane, μ i t x * inner ℝ (x - CorrectedEnergyStatic.center (μ i t))
    (exteriorField ε μ u t x - exteriorField ε μ u t (CorrectedEnergyStatic.center (μ i t)))

def sourceRate {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (i : ι) (t : ℝ) : ℝ :=
  ClusterImpulse.internalVarianceRate ε (fun j => μ j t) i + exteriorVarianceRate ε μ u i t

theorem cluster_exactTransport {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ} {X : ℝ → Plane → Plane}
    (htransport : ∀ i, Flow.ExactTransport (μ i) (μ₀ i) X) :
    Flow.ExactTransport (clusterVorticity ε μ) (ClusterEnergy.vorticity ε μ₀) X := by
  intro t ht
  filter_upwards [ae_all_iff.mpr (fun i => htransport i t ht)] with x hx
  simp only [clusterVorticity, ClusterEnergy.vorticity, hx]

theorem norm_exteriorField_le {ι : Type*} [Fintype ι]
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    (htransport : ∀ i, Flow.ExactTransport (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    {U : ℝ} (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    ‖exteriorField ε μ u t x‖ ≤ U +
      2 * Real.pi * (eLpNorm (ClusterEnergy.vorticity ε μ₀) ⊤ volume).toReal +
        (eLpNorm (ClusterEnergy.vorticity ε μ₀) 1 volume).toReal :=
  LogEnergyCancellation.norm_exteriorField_le hflow (cluster_exactTransport ε htransport)
    (ClusterEnergy.memLp_vorticity ε μ₀ h1) (ClusterEnergy.memLp_vorticity ε μ₀ hTop) hspeed ht x

/-- A single actual coarse support ball is chosen before all times and
component indices, including the empty finite-family case. -/
theorem exists_common_support {ι : Type*} [Fintype ι]
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    (htransport : ∀ i, Flow.ExactTransport (μ i) (μ₀ i) X) (hc : ∀ i, HasCompactSupport (μ₀ i))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∃ R > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ i t x = 0 := by
  choose R hR hs using fun i => coarse_support hflow (htransport i) (hc i) hU hspeed
  have hsum : 0 ≤ ∑ i, R i := Finset.sum_nonneg (fun i _ => (hR i).le)
  refine ⟨1 + ∑ i, R i, by linarith, fun t ht i => ?_⟩
  have hi : R i ≤ 1 + ∑ j, R j :=
    (Finset.single_le_sum (fun j _ => (hR j).le) (Finset.mem_univ i)).trans (by linarith)
  filter_upwards [hs i t ht] with x hx
  intro hout
  exact hx (fun hin => hout ((Metric.closedBall_subset_closedBall hi) (Metric.ball_subset_closedBall hin)))

theorem centered_linear_zero {w : Plane → ℝ} (hTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0)
    (hmass : (∫ x : Plane, w x) = 1) (v : Plane) :
    Integrable (fun x : Plane => w x * inner ℝ (x - CorrectedEnergyStatic.center w) v) volume ∧
      (∫ x : Plane, w x * inner ℝ (x - CorrectedEnergyStatic.center w) v) = 0 := by
  have hi : Integrable (fun x : Plane => w x • (x - CorrectedEnergyStatic.center w)) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs (continuous_id.sub continuous_const).continuousOn
  have hz := CenteredDensityEstimate.first_moment_centroid hTop hs hmass
  have hL := (innerSL ℝ v).integral_comp_comm hi
  have hI := (innerSL ℝ v).integrable_comp hi
  change (∫ x : Plane, w x • (x - CorrectedEnergyStatic.center w)) = 0 at hz
  rw [hz, map_zero] at hL
  exact ⟨by simpa only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm] using hI,
    by simpa only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm] using hL⟩

theorem integrable_centered_pairing {w : Plane → ℝ} (hTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0)
    {v : Plane → Plane} (hv : AEStronglyMeasurable v volume) {U : ℝ} (hU : ∀ x, ‖v x‖ ≤ U) :
    Integrable (fun x : Plane => w x * inner ℝ (x - CorrectedEnergyStatic.center w) (v x)) volume := by
  have hi : Integrable (fun x : Plane => w x • (x - CorrectedEnergyStatic.center w)) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs (continuous_id.sub continuous_const).continuousOn
  have hm : AEStronglyMeasurable (fun x : Plane =>
      inner ℝ (w x • (x - CorrectedEnergyStatic.center w)) (v x)) volume :=
    hi.aestronglyMeasurable.inner hv
  have hh : Integrable (fun x : Plane => inner ℝ (w x • (x - CorrectedEnergyStatic.center w)) (v x)) volume := by
    apply (hi.norm.const_mul U).mono' hm
    exact Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hU x) (norm_nonneg _)).trans_eq (mul_comm _ _))
  simpa only [real_inner_smul_left] using hh

/-- At an actual measurable velocity slice all three scalar weighted
integrals exist before splitting and removing the centered constant. -/
theorem split_at {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (i : ι) (t : ℝ)
    (h1 : ∀ j, MemLp (μ j t) 1 volume) (hTop : ∀ j, MemLp (μ j t) ⊤ volume)
    (hmass : (∫ x : Plane, μ i t x) = 1) {R : ℝ}
    (hs : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ j t x = 0)
    (hu : AEStronglyMeasurable (u t) volume) {U : ℝ} (hspeed : ∀ x, ‖u t x‖ ≤ U) :
    Integrable (fun x : Plane => μ i t x * inner ℝ (x - CorrectedEnergyStatic.center (μ i t)) (u t x)) volume ∧
      Integrable (fun x : Plane => μ i t x * inner ℝ (x - CorrectedEnergyStatic.center (μ i t))
        (canonicalVelocity (clusterVorticity ε μ t) x)) volume ∧
      Integrable (fun x : Plane => μ i t x * inner ℝ (x - CorrectedEnergyStatic.center (μ i t))
        (exteriorField ε μ u t x - exteriorField ε μ u t (CorrectedEnergyStatic.center (μ i t)))) volume ∧
      sourceRate ε μ u i t = MaterialMoment.varianceRate (μ i) u t := by
  let b := CorrectedEnergyStatic.center (μ i t)
  have hfull := integrable_centered_pairing (hTop i) (hs i) hu hspeed
  have hint := ClusterImpulse.integrable_cluster_moment ε (fun j => μ j t) h1 hTop hs i b
  have hconst := centered_linear_zero (hTop i) (hs i) hmass (exteriorField ε μ u t b)
  have hext : Integrable (fun x : Plane => μ i t x * inner ℝ (x - b) (exteriorField ε μ u t x)) volume := by
    convert! hfull.sub hint using 1
    funext x
    simp only [exteriorField, inner_sub_right, Pi.sub_apply, b, clusterVorticity]
    ring
  have hcenter : Integrable (fun x : Plane => μ i t x * inner ℝ (x - b)
      (exteriorField ε μ u t x - exteriorField ε μ u t b)) volume := by
    convert! hext.sub hconst.1 using 1
    funext x
    simp only [inner_sub_right, Pi.sub_apply]
    ring
  have heq : (∫ x : Plane, μ i t x * inner ℝ (x - b)
      (exteriorField ε μ u t x - exteriorField ε μ u t b)) =
      (∫ x : Plane, μ i t x * inner ℝ (x - b) (u t x)) -
        ∫ x : Plane, μ i t x * inner ℝ (x - b) (canonicalVelocity (clusterVorticity ε μ t) x) := by
    simp_rw [inner_sub_right, mul_sub]
    rw [integral_sub hext hconst.1, hconst.2, sub_zero]
    simp_rw [exteriorField, inner_sub_right, mul_sub]
    exact integral_sub hfull hint
  refine ⟨hfull, hint, hcenter, ?_⟩
  change 2 * (∫ x : Plane, μ i t x * inner ℝ (x - b) (canonicalVelocity (clusterVorticity ε μ t) x)) +
      2 * (∫ x : Plane, μ i t x * inner ℝ (x - b)
        (exteriorField ε μ u t x - exteriorField ε μ u t b)) =
      2 * (∫ x : Plane, μ i t x * inner ℝ (x - b) (u t x))
  rw [heq]
  ring

/-- Actual transported finite norms, mass, positivity and centering at
every physical time. The common coarse support is derived from the flow. -/
theorem transported_properties {ι : Type*} [Fintype ι]
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    (htransport : ∀ i, Flow.ExactTransport (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      (MemLp (μ i t) 1 volume ∧ eLpNorm (μ i t) 1 volume = eLpNorm (μ₀ i) 1 volume) ∧
      (MemLp (μ i t) ⊤ volume ∧ eLpNorm (μ i t) ⊤ volume = eLpNorm (μ₀ i) ⊤ volume) ∧
      (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i t x) ∧ (∫ x : Plane, μ i t x) = 1 ∧
      Integrable (fun x : Plane => μ i t x • (x - CorrectedEnergyStatic.center (μ i t))) volume ∧
      (∫ x : Plane, μ i t x • (x - CorrectedEnergyStatic.center (μ i t))) = 0 ∧
      Integrable (fun x : Plane => μ i t x * ‖x - CorrectedEnergyStatic.center (μ i t)‖ ^ 2) volume := by
  obtain ⟨R, _, hs⟩ := exists_common_support hflow htransport hc hU hspeed
  intro t ht i
  have hp := CentroidDynamics.transported_patch_properties hflow (htransport i)
    (h1 i) (hTop i) (hpos i) (hmass i) ht
  refine ⟨Invariants.memLp_and_eLpNorm_at_every_time hflow (htransport i) (h1 i) t ht,
    Invariants.memLp_and_eLpNorm_at_every_time hflow (htransport i) (hTop i) t ht,
    hp.2.2.1, hp.2.2.2, ?_, ?_, ?_⟩
  · exact CenteredDensityEstimate.integrable_weighted hp.2.1 (hs t ht i)
      (continuous_id.sub continuous_const).continuousOn
  · exact CenteredDensityEstimate.first_moment_centroid hp.2.1 (hs t ht i) hp.2.2.2
  · exact CenteredDensityEstimate.integrable_weighted hp.2.1 (hs t ht i)
      (((continuous_id.sub continuous_const).norm.pow 2).continuousOn)

theorem sourceRate_eq_varianceRate_ae {ι : Type*} [Fintype ι]
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (htransport : ∀ i, Flow.ExactTransport (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∀ i, ∀ᵐ t ∂timeMeasure,
      Integrable (fun x : Plane => μ i t x * inner ℝ (x - CorrectedEnergyStatic.center (μ i t))
        (canonicalVelocity (clusterVorticity ε μ t) x)) volume ∧
      Integrable (fun x : Plane => μ i t x * inner ℝ (x - CorrectedEnergyStatic.center (μ i t))
        (exteriorField ε μ u t x - exteriorField ε μ u t (CorrectedEnergyStatic.center (μ i t)))) volume ∧
      sourceRate ε μ u i t = MaterialMoment.varianceRate (μ i) u t := by
  obtain ⟨R, _, hs⟩ := exists_common_support hflow htransport hc hU hspeed
  have hu' := hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at hu'
  intro i
  filter_upwards [hu'.prodMk_left, ae_restrict_mem measurableSet_Icc] with t hut ht
  have h1t (j : ι) := (Invariants.memLp_iff_at_every_time hflow (htransport j) 1 t ht).mpr (h1 j)
  have hTt (j : ι) := (Invariants.memLp_iff_at_every_time hflow (htransport j) ⊤ t ht).mpr (hTop j)
  have hmt : (∫ x : Plane, μ i t x) = 1 :=
    (Invariants.casimirs_at_every_time hflow (htransport i) id
      (memLp_one_iff_integrable.mp (h1 i)) t ht).2.trans (hmass i)
  exact (split_at ε μ u i t h1t hTt hmt (hs t ht) hut (hspeed t ht)).2

/-- The literal actual variance has the source internal-plus-exterior
rate, temporal L1, genuine a.e. derivative and every-time initial FTC. -/
theorem variance_transport {ι : Type*} [Fintype ι]
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (htransport : ∀ i, Flow.ExactTransport (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i)) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∀ i, Integrable (sourceRate ε μ u i) timeMeasure ∧
      AbsolutelyContinuousOnInterval (fun t => CorrectedEnergyStatic.variance (μ i t)) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (fun s => CorrectedEnergyStatic.variance (μ i s)) (sourceRate ε μ u i t) t) ∧
      (∀ᵐ t ∂timeMeasure, Integrable (fun x : Plane => μ i t x *
        inner ℝ (x - CorrectedEnergyStatic.center (μ i t))
          (exteriorField ε μ u t x - exteriorField ε μ u t (CorrectedEnergyStatic.center (μ i t)))) volume) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        Integrable (fun x : Plane => μ i t x * ‖x - CorrectedEnergyStatic.center (μ i t)‖ ^ 2) volume ∧
        CorrectedEnergyStatic.variance (μ i t) = CorrectedEnergyStatic.variance (μ₀ i) +
          ∫ s in 0..t, sourceRate ε μ u i s := by
  intro i
  have hm := MaterialMoment.variance_transport hflow (htransport i)
    (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hmass i) (hμ i) hu hU hspeed
  have he := sourceRate_eq_varianceRate_ae hflow ε μ μ₀ htransport h1 hTop hmass hc hu hU hspeed i
  have heq : sourceRate ε μ u i =ᵐ[timeMeasure] MaterialMoment.varianceRate (μ i) u :=
    he.mono fun _ ht => ht.2.2
  refine ⟨hm.1.congr heq.symm, hm.2.1, ?_, he.mono (fun _ ht => ht.2.1), fun t ht => ?_⟩
  · filter_upwards [hm.2.2.1, heq.filter_mono
      (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))] with t hdt het
    rw [het]
    exact hdt
  · refine ⟨(hm.2.2.2 t ht).1, ?_⟩
    have hinit : (∫ x : Plane, μ₀ i x * ‖x - centroid (μ i) 0‖ ^ 2) =
        CorrectedEnergyStatic.variance (μ₀ i) := by
      rw [MaterialMoment.centroid_initial hflow (htransport i)]
      rfl
    change MaterialMoment.centeredMoment 1 (μ i) t = _
    rw [(hm.2.2.2 t ht).2, hinit]
    congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (heq.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl))).symm

/-- On an actual support tube the genuine Lipschitz estimate gives the
quadratic exterior rate bound, after absolute integrability is established. -/
theorem exteriorVarianceRate_bound_at {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (i : ι) (t : ℝ)
    (h1 : ∀ j, MemLp (μ j t) 1 volume) (hTop : ∀ j, MemLp (μ j t) ⊤ volume)
    (hmass : (∫ x : Plane, μ i t x) = 1)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i t x) {R : ℝ}
    (hs : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ j t x = 0)
    (hu : AEStronglyMeasurable (u t) volume) {U : ℝ} (hspeed : ∀ x, ‖u t x‖ ≤ U)
    {r : ℝ} (hr : 0 < r)
    (htube : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (CorrectedEnergyStatic.center (μ i t)) r → μ i t x = 0)
    {K : ℝ≥0} (hLip : LipschitzOnWith K (exteriorField ε μ u t)
      (Metric.ball (CorrectedEnergyStatic.center (μ i t)) r)) :
    |exteriorVarianceRate ε μ u i t| ≤ 2 * (K : ℝ) * CorrectedEnergyStatic.variance (μ i t) := by
  let b := CorrectedEnergyStatic.center (μ i t)
  have hq : Integrable (fun x : Plane => μ i t x * ‖x - b‖ ^ 2) volume :=
    CenteredDensityEstimate.integrable_weighted (hTop i) (hs i)
      (((continuous_id.sub continuous_const).norm.pow 2).continuousOn)
  have hE := (split_at ε μ u i t h1 hTop hmass hs hu hspeed).2.2.1
  have hbound : ∀ᵐ x ∂(volume : Measure Plane),
      ‖μ i t x * inner ℝ (x - b) (exteriorField ε μ u t x - exteriorField ε μ u t b)‖ ≤
        (K : ℝ) * (μ i t x * ‖x - b‖ ^ 2) := by
    filter_upwards [hpos, htube] with x hp hx
    by_cases hz : μ i t x = 0
    · simp only [hz, zero_mul, norm_zero, mul_zero, le_refl]
    have hxin : x ∈ Metric.ball b r := by_contra fun hn => hz (hx hn)
    have hb : b ∈ Metric.ball b r := Metric.mem_ball_self hr
    have hV : ‖exteriorField ε μ u t x - exteriorField ε μ u t b‖ ≤ (K : ℝ) * ‖x - b‖ := by
      simpa only [dist_eq_norm] using hLip.dist_le_mul x hxin b hb
    rw [norm_mul, Real.norm_of_nonneg hp]
    calc
      _ ≤ μ i t x * (‖x - b‖ * ‖exteriorField ε μ u t x - exteriorField ε μ u t b‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hp
      _ ≤ μ i t x * (‖x - b‖ * ((K : ℝ) * ‖x - b‖)) := by gcongr
      _ = _ := by ring
  have hnorm : ‖∫ x : Plane, μ i t x * inner ℝ (x - b)
      (exteriorField ε μ u t x - exteriorField ε μ u t b)‖ ≤
      ∫ x : Plane, (K : ℝ) * (μ i t x * ‖x - b‖ ^ 2) := by
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hE.norm (hq.const_mul (K : ℝ)) hbound)
  rw [integral_const_mul] at hnorm
  change ‖∫ x : Plane, μ i t x * inner ℝ (x - b)
    (exteriorField ε μ u t x - exteriorField ε μ u t b)‖ ≤
      (K : ℝ) * CorrectedEnergyStatic.variance (μ i t) at hnorm
  change |2 * ∫ x : Plane, μ i t x * inner ℝ (x - b)
    (exteriorField ε μ u t x - exteriorField ε μ u t b)| ≤ _
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hnorm)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

theorem exteriorVarianceRate_bound_of_derivative_at {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (i : ι) (t : ℝ)
    (h1 : ∀ j, MemLp (μ j t) 1 volume) (hTop : ∀ j, MemLp (μ j t) ⊤ volume)
    (hmass : (∫ x : Plane, μ i t x) = 1)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i t x) {R : ℝ}
    (hs : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ j t x = 0)
    (hu : AEStronglyMeasurable (u t) volume) {U : ℝ} (hspeed : ∀ x, ‖u t x‖ ≤ U)
    {r : ℝ} (hr : 0 < r)
    (htube : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (CorrectedEnergyStatic.center (μ i t)) r → μ i t x = 0)
    {K : ℝ≥0}
    (hV : ∀ x ∈ Metric.ball (CorrectedEnergyStatic.center (μ i t)) r,
      DifferentiableAt ℝ (exteriorField ε μ u t) x)
    (hD : ∀ x ∈ Metric.ball (CorrectedEnergyStatic.center (μ i t)) r,
      ‖fderiv ℝ (exteriorField ε μ u t) x‖ ≤ (K : ℝ)) :
    |exteriorVarianceRate ε μ u i t| ≤ 2 * (K : ℝ) * CorrectedEnergyStatic.variance (μ i t) := by
  have hLip : LipschitzOnWith K (exteriorField ε μ u t)
      (Metric.ball (CorrectedEnergyStatic.center (μ i t)) r) :=
    (convex_ball (CorrectedEnergyStatic.center (μ i t)) r).lipschitzOnWith_of_nnnorm_fderiv_le
      hV (fun x hx => by exact_mod_cast hD x hx)
  exact exteriorVarianceRate_bound_at ε μ u i t h1 hTop hmass hpos hs hu hspeed hr htube hLip

/-- The source-facing exterior estimate derives every current patch
property from the same flow and initial data. Only the actual local
support tube and actual derivative bound at this time are supplied. -/
theorem exteriorVarianceRate_bound {ι : Type*} [Fintype ι]
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (htransport : ∀ i, Flow.ExactTransport (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    (i : ι) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : AEStronglyMeasurable (u t) volume)
    {r : ℝ} (hr : 0 < r)
    (htube : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (CorrectedEnergyStatic.center (μ i t)) r → μ i t x = 0)
    {K : ℝ≥0}
    (hV : ∀ x ∈ Metric.ball (CorrectedEnergyStatic.center (μ i t)) r,
      DifferentiableAt ℝ (exteriorField ε μ u t) x)
    (hD : ∀ x ∈ Metric.ball (CorrectedEnergyStatic.center (μ i t)) r,
      ‖fderiv ℝ (exteriorField ε μ u t) x‖ ≤ (K : ℝ)) :
    |exteriorVarianceRate ε μ u i t| ≤ 2 * (K : ℝ) * CorrectedEnergyStatic.variance (μ i t) := by
  obtain ⟨R, _, hs⟩ := exists_common_support hflow htransport hc hU hspeed
  have hp := CentroidDynamics.transported_patch_properties hflow (htransport i)
    (h1 i) (hTop i) (hpos i) (hmass i) ht
  exact exteriorVarianceRate_bound_of_derivative_at ε μ u i t
    (fun j => (Invariants.memLp_iff_at_every_time hflow (htransport j) 1 t ht).mpr (h1 j))
    (fun j => (Invariants.memLp_iff_at_every_time hflow (htransport j) ⊤ t ht).mpr (hTop j))
    hp.2.2.2 hp.2.2.1 (hs t ht) hu (hspeed t ht) hr htube hV hD

end EulerLean.Patch.ClusterVarianceDynamics

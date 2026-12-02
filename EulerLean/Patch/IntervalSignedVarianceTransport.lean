import EulerLean.Patch.IntervalClusterEnergy
import EulerLean.Patch.IntervalLogTransport

/-!
# Actual signed variance transport on the original physical interval

Source: the positive rotation correction and internal/exterior variance
split in (7.4), PDF p.77. The SAME actual flow first gives each original
physical variance law. Actual current finite norms, unit mass and one
common coarse carrier are derived before the genuine canonical split
identifies its source internal-plus-exterior rate on one conull time set.

Finite signed sums then give the existing literal signed variance/rate
L1, AC, AE derivative and every-closed-time FTC. The actual total variance
is also AC, hence CLOSED C0, independently of any concentration estimate.
Strengths are arbitrary fixed real numbers. No Pe, rotation, separation,
centroid/variance ODE, current-density certificate or variance bound is
assumed. All densities, maps, physical times and existing definitions are
retained; no normalized canonical decomposition is granted as an oracle.
-/

noncomputable section
namespace EulerLean.Patch.IntervalSignedVarianceTransport
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open scoped ENNReal Topology

theorem component_transport {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∀ i, Integrable (ClusterVarianceDynamics.sourceRate ε μ u i)
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval (fun t => CorrectedEnergyStatic.variance (μ i t)) 0 T ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (fun s => CorrectedEnergyStatic.variance (μ i s))
          (ClusterVarianceDynamics.sourceRate ε μ u i t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 2) volume ∧
        CorrectedEnergyStatic.variance (μ i t) = CorrectedEnergyStatic.variance (μ₀ i) +
          ∫ s in 0..t, ClusterVarianceDynamics.sourceRate ε μ u i s := by
  have hv (i : ι) := IntervalCentroidTransport.variance_transport hT hflow (htransport i)
    (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hmass i) (hμ i) hu hU hspeed
  obtain ⟨R, _, hs⟩ := IntervalClusterEnergy.exists_common_support hT hflow htransport hc hU hspeed
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      MemLp (μ i t) 1 volume ∧ MemLp (μ i t) ⊤ volume ∧ (∫ x : Plane, μ i t x) = 1 := by
    obtain ⟨_, _, hprops⟩ := IntervalLogTransport.memLp_support_mass hT hflow (htransport i)
      (h1 i) (hTop i) (hc i) hU hspeed
    exact ⟨(hprops t ht).1, (hprops t ht).2.1, (hprops t ht).2.2.2.trans (hmass i)⟩
  have hEq : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), ∀ i,
      ClusterVarianceDynamics.sourceRate ε μ u i t = MaterialMoment.varianceRate (μ i) u t := by
    filter_upwards [hu.prodMk_left, ae_restrict_mem measurableSet_Icc] with t hut ht
    exact fun i => (ClusterVarianceDynamics.split_at ε μ u i t (fun j => (hp t ht j).1)
      (fun j => (hp t ht j).2.1) (hp t ht i).2.2 (hs t ht) hut (hspeed t ht)).2.2.2
  intro i
  have hEqI : ClusterVarianceDynamics.sourceRate ε μ u i =ᵐ[
      (volume : Measure ℝ).restrict (Icc 0 T)] MaterialMoment.varianceRate (μ i) u :=
    hEq.mono fun t ht => ht i
  have hi := (hv i).1.congr hEqI.symm
  refine ⟨hi, (hv i).2.1, ?_, ?_⟩
  · filter_upwards [(hv i).2.2.1,
      hEqI.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))] with t hdt het
    rw [het]
    exact hdt
  · intro t ht
    have hSub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
    have hInt : (∫ s in 0..t, ClusterVarianceDynamics.sourceRate ε μ u i s) =
        ∫ s in 0..t, MaterialMoment.varianceRate (μ i) u s := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact integral_congr_ae (hEqI.filter_mono (ae_mono (Measure.restrict_mono hSub le_rfl)))
    refine ⟨((hv i).2.2.2 t ht).1, ?_⟩
    rw [hInt]
    exact ((hv i).2.2.2 t ht).2

/-- The original signed source rate has a genuine physical FTC law;
total variance continuity follows BEFORE any quantitative bound is used. -/
theorem signed_variance_transport {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (RigidClusterEnergyTransport.signedVarianceRate ε μ u)
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval (RigidClusterEnergyTransport.signedVariance ε μ) 0 T ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (RigidClusterEnergyTransport.signedVariance ε μ)
          (RigidClusterEnergyTransport.signedVarianceRate ε μ u t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, RigidClusterEnergyTransport.signedVariance ε μ t =
        RigidClusterEnergyTransport.signedVariance ε μ 0 +
          ∫ s in 0..t, RigidClusterEnergyTransport.signedVarianceRate ε μ u s) ∧
      AbsolutelyContinuousOnInterval (fun t => ∑ i, CorrectedEnergyStatic.variance (μ i t)) 0 T ∧
      ContinuousOn (fun t => ∑ i, CorrectedEnergyStatic.variance (μ i t)) (Icc (0 : ℝ) T) := by
  have hv := component_transport hT ε μ μ₀ hflow htransport h1 hTop hmass hc hμ hu hU hspeed
  have hSAC : AbsolutelyContinuousOnInterval (RigidClusterEnergyTransport.signedVariance ε μ) 0 T :=
    IntervalClusterEnergy.ac_finset_sum Finset.univ
      (fun i t => ε i * CorrectedEnergyStatic.variance (μ i t)) (fun i _ => (hv i).2.1.const_mul (ε i))
  have hSD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (RigidClusterEnergyTransport.signedVariance ε μ)
        (RigidClusterEnergyTransport.signedVarianceRate ε μ u t) t := by
    filter_upwards [ae_all_iff.mpr (fun i => (hv i).2.2.1)] with t hdt
    exact HasDerivAt.fun_sum (fun i _ => (hdt i).const_mul (ε i))
  have hLaw := IntervalClusterEnergy.energyLaw_of_ac_derivative hT.le hSAC hSD
  have hTotalAC : AbsolutelyContinuousOnInterval (fun t => ∑ i, CorrectedEnergyStatic.variance (μ i t)) 0 T :=
    IntervalClusterEnergy.ac_finset_sum Finset.univ
      (fun i t => CorrectedEnergyStatic.variance (μ i t)) (fun i _ => (hv i).2.1)
  exact ⟨hLaw.1, hSAC, hSD, hLaw.2.2.2, hTotalAC, hTotalAC.continuousOn.mono Icc_subset_uIcc⟩

end EulerLean.Patch.IntervalSignedVarianceTransport

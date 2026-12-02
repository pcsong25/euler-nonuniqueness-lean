import EulerLean.Patch.ClusterCorrectedTransport
import EulerLean.Patch.ClusterVarianceDynamics
import EulerLean.Patch.CenteredStreamRate

/-!
# Actual finite-cluster source energy rate

Source: equation (7.3), PDF page 76. The exterior field is the ORIGINAL
physical velocity minus the actual singular canonical cluster field. The
proved transported centroid dynamics and genuine weighted partial-time
integrability identify the raw corrected-energy rate with the literal
centered stream rate and internal averaging error. Actual local scalar
extension and the proved Q transport then give AC, an actual a.e. derivative
and every-time FTC for this rate. No energy law or centroid ODE is an input.
The further material-Hessian bounds and rigid-frame cancellation are separate.
-/

noncomputable section
namespace EulerLean.Patch.ClusterSourceEnergyRate

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open scoped ENNReal Topology

/-- The literal source (7.3) rate, using the actual exterior field. -/
def sourceRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (P : ℝ × Plane → ℝ) (t : ℝ) : ℝ :=
  -(∑ i, ε i * CenteredStreamRate.centeredRate (μ i t) P
      (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) t
      (PointEnergyVelocity.pointVelocity ε (centers μ) P t i)) -
    ∑ i, ε i * inner ℝ (perp (PointEnergyVelocity.pointVelocity ε (centers μ) P t i))
      (CentroidDynamics.internalError ε μ i t)

/-- The actual stream gradient at a center identifies the physical point
velocity with the same point velocity in the proved centroid equation. -/
theorem pointVelocity_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (P : ℝ × Plane → ℝ) (t : ℝ)
    (hstream : ∀ i, perp (gradient (fun y : Plane => P (t, y)) (centers μ i t)) =
      ClusterVarianceDynamics.exteriorField ε μ u t (centers μ i t)) (i : ι) :
    PointEnergyVelocity.pointVelocity ε (centers μ) P t i =
      CentroidDynamics.pointVelocity ε μ (ClusterVarianceDynamics.exteriorField ε μ u) i t := by
  unfold PointEnergyVelocity.pointVelocity
  rw [hstream i]
  rfl

/-- The centered-stream exterior error is the ACTUAL centroid exterior
error; both centers are the literal first moment of the same density. -/
theorem exteriorError_eq {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (i : ι) (t : ℝ) :
    CenteredStreamRate.exteriorError (μ i t)
      (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) t =
        CentroidDynamics.exteriorError (μ i) (ClusterVarianceDynamics.exteriorField ε μ u) t := rfl

/-- Finite algebra at a genuine derivative/integrable slice. The final
transport theorem derives both slice hypotheses from the actual RLF. -/
theorem rawRate_eq_sourceRate_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (P : ℝ × Plane → ℝ) (t : ℝ)
    (hi : ∀ i, Integrable (fun x : Plane => μ i t x * fderiv ℝ P (t, x) (1, 0)) volume)
    (hderiv : ∀ i, deriv (centers μ i) t =
      CentroidDynamics.sourceRate ε μ (ClusterVarianceDynamics.exteriorField ε μ u) i t)
    (hstream : ∀ i, perp (gradient (fun y : Plane => P (t, y)) (centers μ i t)) =
      ClusterVarianceDynamics.exteriorField ε μ u t (centers μ i t)) :
    rawRate ε μ P t = sourceRate ε μ u P t := by
  have hsummand (i : ι) :
      ε i * inner ℝ (perp (PointEnergyVelocity.pointVelocity ε (centers μ) P t i))
          (deriv (centers μ i) t) =
        ε i * (inner ℝ (perp (PointEnergyVelocity.pointVelocity ε (centers μ) P t i))
          (CentroidDynamics.internalError ε μ i t) +
          inner ℝ (perp (PointEnergyVelocity.pointVelocity ε (centers μ) P t i))
            (CenteredStreamRate.exteriorError (μ i t)
              (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) t)) := by
    rw [hderiv i, CentroidDynamics.sourceRate, ← pointVelocity_eq ε μ u P t hstream i,
      inner_add_right, inner_add_right]
    have hz : inner ℝ (perp (PointEnergyVelocity.pointVelocity ε (centers μ) P t i))
        (PointEnergyVelocity.pointVelocity ε (centers μ) P t i) = 0 := by
      rw [real_inner_comm]
      exact AdaptedRadius.inner_self_perp _
    rw [hz, zero_add, exteriorError_eq]
  have hm := moment_total_eq_sum ε (fun i => μ i t)
    (fun x : Plane => fderiv ℝ P (t, x) (1, 0)) hi
  unfold rawRate ExteriorEnergyCancellation.partialTimeRate PointEnergyTransport.rate
    PointEnergyVelocity.velocityRate
  change -(∫ x : Plane, ClusterEnergy.vorticity ε (fun i => μ i t) x *
      fderiv ℝ P (t, x) (1, 0)) - _ = _
  rw [hm]
  simp_rw [hsummand]
  unfold sourceRate CenteredStreamRate.centeredRate
  simp only [CenteredStreamRate.timePartial, CenteredStreamRate.center,
    centers, CorrectedEnergyStatic.center, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Genuine common conull derivative and integrable-section sets supply
all hypotheses of the slice algebra. The ORIGINAL local scalar and the
ORIGINAL physical transport velocity are retained. -/
theorem rawRate_eq_sourceRate_ae {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (htransport : ∀ i, Flow.ExactTransport (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i)) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x‖ ≤ U)
    {P : ℝ × Plane → ℝ} {K S : Set (ℝ × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S)
    (hTube : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      μ i t x ≠ 0 → (t, x) ∈ K)
    (hstreamCenter : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      perp (gradient (fun y : Plane => P (t, y)) (centers μ i t)) =
        ClusterVarianceDynamics.exteriorField ε μ u t (centers μ i t)) :
    rawRate ε μ P =ᵐ[timeMeasure] sourceRate ε μ u P := by
  let V := ClusterVarianceDynamics.exteriorField ε μ u
  have hfield (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
      u t x = canonicalVelocity (ClusterEnergy.vorticity ε (fun i => μ i t)) x + V t x := by
    dsimp only [V, ClusterVarianceDynamics.exteriorField, ClusterVarianceDynamics.clusterVorticity]
    abel
  have hd := CentroidDynamics.centroid_source_dynamics hflow ε μ μ₀ V htransport h1 hTop
    hpos hmass hc hμ hu hU hspeed hfield
  have hderiv : ∀ᵐ t ∂timeMeasure, ∀ i, deriv (centers μ i) t =
      CentroidDynamics.sourceRate ε μ V i t := by
    have hh := ae_all_iff.mpr (fun i => (hd i).2.2.1.mono (fun _ ht => ht.deriv))
    have htime : (volume : Measure ℝ).restrict (Ioo 0 1) = timeMeasure :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    rwa [htime] at hh
  have hi := component_time_integrable_local hK hS hKS hP hflow htransport h1 hc hμ hu hU hspeed hTube
  filter_upwards [ae_all_iff.mpr (fun i => (hi i).prod_right_ae), hderiv,
    ae_restrict_mem measurableSet_Icc] with t hit hdt ht
  exact rawRate_eq_sourceRate_at ε μ u P t hit hdt (hstreamCenter t ht)

/-- The actual local-source corrected energy obeys equation (7.3): its
rate is integrable, Q is AC, the actual derivative is this rate a.e., and
the SAME original Q satisfies every-time FTC on the physical interval.
All centroid and energy dynamics are derived, never supplied as fields. -/
theorem energy_transport_source_local {ι : Type*} [Fintype ι] [LinearOrder ι]
    (η : ℝ) (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (htransport : ∀ i, Flow.ExactTransport (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hεsum : ∑ i, ε i = 0)
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i)) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x‖ ≤ U)
    {P : ℝ × Plane → ℝ} {K S : Set (ℝ × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S)
    (hTube : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      μ i t x ≠ 0 → (t, x) ∈ K)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (t, centers μ i t) ∈ K)
    (hstream : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane), total ε μ t x ≠ 0 →
      perp (gradient (fun y : Plane => P (t, y)) x) =
        LogEnergyCancellation.exteriorField (total ε μ) u t x)
    (hstreamCenter : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      perp (gradient (fun y : Plane => P (t, y)) (centers μ i t)) =
        ClusterVarianceDynamics.exteriorField ε μ u t (centers μ i t))
    {ell : ℝ} (hell : 0 < ell)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖) :
    Integrable (sourceRate ε μ u P) timeMeasure ∧
      AbsolutelyContinuousOnInterval (energy η ε μ P) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (energy η ε μ P) (sourceRate ε μ u P t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        energy η ε μ P t = energy η ε μ P 0 + ∫ s in 0..t, sourceRate ε μ u P s := by
  have heq := rawRate_eq_sourceRate_ae ε μ μ₀ hflow htransport h1 hTop hpos hmass hc
    hμ hu hU hspeed hK hS hKS hP hTube hstreamCenter
  have hmain := energy_transport_local η ε μ μ₀ hflow htransport h1 hTop hmass hc hεsum
    hμ hu hU hspeed hK hS hKS hP hTube hCenters hstream hell hsep
  have hi : Integrable (sourceRate ε μ u P) timeMeasure := hmain.1.congr heq
  have hFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      energy η ε μ P t = energy η ε μ P 0 + ∫ s in 0..t, sourceRate ε μ u P s := by
    rw [hmain.2.2.2 t ht]
    congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (heq.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl)))
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hi hFTC
  exact ⟨hi, hac, hd, hFTC⟩

/-- With actual local C2 stream data on the stopped neighborhoods, the
centered rate is the literal integral of the constant-and-linear-subtracted
material scalar in (7.3). All such tested integrals are proved integrable.
The transporting point velocity is frozen in space in each scalar. -/
theorem sourceRate_eq_remainders_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (P : ℝ × Plane → ℝ) (t : ℝ) {r : ℝ} (hr : 0 < r)
    (hTop : ∀ i, MemLp (μ i t) ⊤ volume)
    (hmass : ∀ i, (∫ x : Plane, μ i t x) = 1)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t) r → μ i t x = 0)
    (hP : ∀ i x, ‖x - centers μ i t‖ < 2 * r → ContDiffAt ℝ 2 P (t, x))
    (hstream : ∀ i x, ‖x - centers μ i t‖ < 2 * r →
      perp (gradient (fun y : Plane => P (t, y)) x) =
        ClusterVarianceDynamics.exteriorField ε μ u t x) :
    (∀ i, Integrable (fun x : Plane => μ i t x * CenteredStreamRate.remainder
      (AdaptedTimeDerivative.materialScalar P t
        (PointEnergyVelocity.pointVelocity ε (centers μ) P t i)) (centers μ i t) x) volume) ∧
      sourceRate ε μ u P t =
        -(∑ i, ε i * ∫ x : Plane, μ i t x * CenteredStreamRate.remainder
          (AdaptedTimeDerivative.materialScalar P t
            (PointEnergyVelocity.pointVelocity ε (centers μ) P t i)) (centers μ i t) x) -
          ∑ i, ε i * inner ℝ (perp (PointEnergyVelocity.pointVelocity ε (centers μ) P t i))
            (CentroidDynamics.internalError ε μ i t) := by
  have hId (i : ι) := CenteredStreamRate.centeredRate_eq_remainder (μ := μ i t)
    (P := P) (V := Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
    (t := t) hr (hTop i) (hmass i) (hs i) (hP i) (hstream i)
    (PointEnergyVelocity.pointVelocity ε (centers μ) P t i)
  refine ⟨fun i => (hId i).2.2.2.1, ?_⟩
  unfold sourceRate
  congr 2
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℝ => ε i * z) (hId i).2.2.2.2.2

end EulerLean.Patch.ClusterSourceEnergyRate

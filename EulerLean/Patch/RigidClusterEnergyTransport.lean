import EulerLean.Patch.ClusterSourceEnergyRate
import EulerLean.Patch.RigidEnergyCorrection

/-!
# Actual rigid corrected-cluster energy transport

Source: the positive rotation correction and equation (7.4), PDF page 77.
The rotation rate is only absolutely continuous. The actual component
variance laws and the actual local corrected-energy law imply AC and the
product derivative. The proved internal impulse identities cancel translation
and internal rotation, leaving the literal exterior variance contribution.
Every temporal integral and every-time FTC below is derived from those actual
AC functions and their a.e. derivatives; no corrected-energy law is an input.
The frame center and translation velocity are arbitrary vectors at each time.
Their identification with the manuscript's actual moving frame is separate.
-/

noncomputable section
namespace EulerLean.Patch.RigidClusterEnergyTransport

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open scoped ENNReal Topology

def signedVariance {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ε i * CorrectedEnergyStatic.variance (μ i t)

def signedVarianceRate {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  ∑ i, ε i * ClusterVarianceDynamics.sourceRate ε μ u i t

/-- The manuscript's correction has a positive Omega/2 coefficient. -/
def energy {ι : Type*} [Fintype ι] [LinearOrder ι]
    (η : ℝ) (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (P : ℝ × Plane → ℝ) (Ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  ClusterCorrectedTransport.energy η ε μ P t + Ω t / 2 * signedVariance ε μ t

/-- The literal rate in (7.4), with the actual exterior field, actual
point velocities, actual internal averaging errors, and actual variances. -/
def sourceRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (P : ℝ × Plane → ℝ) (c a : ℝ → Plane) (Ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(∑ i, ε i * CenteredStreamRate.centeredRate (μ i t) P
      (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) t
      (PointEnergyVelocity.pointVelocity ε (centers μ) P t i)) -
    (∑ i, ε i * inner ℝ (perp (RigidEnergyCorrection.relativeVelocity (fun j => μ j t)
      (PointEnergyVelocity.pointVelocity ε (centers μ) P t) (c t) (a t) (Ω t) i))
      (CentroidDynamics.internalError ε μ i t)) +
    deriv Ω t / 2 * signedVariance ε μ t +
    Ω t / 2 * ∑ i, ε i * ClusterVarianceDynamics.exteriorVarianceRate ε μ u i t

/-- A genuine AC scalar and its actual a.e. derivative give integrability
of that rate and every-time FTC, including both endpoints. -/
theorem integrable_and_ftc_of_ac_hasDerivAt {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hg : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), HasDerivAt f (g t) t) :
    Integrable g timeMeasure ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      f t = f 0 + ∫ s in 0..t, g s := by
  have he : deriv f =ᵐ[timeMeasure] g := by
    have hh := hg.mono fun _ ht => ht.deriv
    have htime : (volume : Measure ℝ).restrict (Ioo 0 1) = timeMeasure :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    rwa [htime] at hh
  have hi : Integrable g timeMeasure :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hf.intervalIntegrable_deriv).congr he
  refine ⟨hi, fun t ht => ?_⟩
  have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le ht.1, uIcc_of_le zero_le_one] using Icc_subset_Icc le_rfl ht.2
  have hFTC : (∫ s in 0..t, g s) = f t - f 0 := by
    calc
      _ = ∫ s in 0..t, deriv f s := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae (he.filter_mono (ae_mono (Measure.restrict_mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl))).symm
      _ = _ := (hf.mono hsub).integral_deriv_eq_sub
  linarith

/-- The actual finite signed sum of component variances inherits the
proved variance dynamics of the same transported components. -/
theorem signedVariance_transport {ι : Type*} [Fintype ι]
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (htransport : ∀ i, Flow.ExactTransport (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i)) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x‖ ≤ U) :
    Integrable (signedVarianceRate ε μ u) timeMeasure ∧
      AbsolutelyContinuousOnInterval (signedVariance ε μ) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (signedVariance ε μ) (signedVarianceRate ε μ u t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        signedVariance ε μ t = signedVariance ε μ 0 + ∫ s in 0..t, signedVarianceRate ε μ u s := by
  have hv := ClusterVarianceDynamics.variance_transport hflow ε μ μ₀ htransport h1 hTop
    hmass hc hμ hu hU hspeed
  have hac : AbsolutelyContinuousOnInterval (signedVariance ε μ) 0 1 :=
    PointEnergyTransport.ac_finset_sum Finset.univ _ (fun i _ => (hv i).2.1.const_mul (ε i))
  have hd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
      HasDerivAt (signedVariance ε μ) (signedVarianceRate ε μ u t) t := by
    filter_upwards [ae_all_iff.mpr (fun i => (hv i).2.2.1)] with t ht
    exact HasDerivAt.fun_sum (fun i _ => (ht i).const_mul (ε i))
  have hFTC := integrable_and_ftc_of_ac_hasDerivAt hac hd
  exact ⟨hFTC.1, hac, hd, hFTC.2⟩

/-- At every genuine finite-norm compact-support slice, the actual
internal-work identity cancels precisely the internal rotation term. -/
theorem sourceRate_eq_productRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (P : ℝ × Plane → ℝ) (c a : ℝ → Plane) (Ω : ℝ → ℝ) (t : ℝ)
    (h1 : ∀ i, MemLp (μ i t) 1 volume) (hTop : ∀ i, MemLp (μ i t) ⊤ volume) {R : ℝ}
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → μ i t x = 0) :
    sourceRate ε μ u P c a Ω t = ClusterSourceEnergyRate.sourceRate ε μ u P t +
      deriv Ω t / 2 * signedVariance ε μ t + Ω t / 2 * signedVarianceRate ε μ u t := by
  have hw := RigidEnergyCorrection.internal_work_eq ε (fun i => μ i t) h1 hTop hs
    (PointEnergyVelocity.pointVelocity ε (centers μ) P t) (c t) (a t) (Ω t)
  change (∑ i, ε i * inner ℝ (perp (PointEnergyVelocity.pointVelocity ε (centers μ) P t i))
      (CentroidDynamics.internalError ε μ i t)) = _ at hw
  simp only [sourceRate, ClusterSourceEnergyRate.sourceRate, signedVarianceRate,
    ClusterVarianceDynamics.sourceRate, mul_add, Finset.sum_add_distrib]
  rw [hw]
  dsimp only [CentroidDynamics.internalError]
  ring

/-- Actual local scalar regularity, the same bounded transported cluster,
and an AC Omega imply the manuscript's rigid corrected-energy law (7.4).
All rate integrability and every-time FTC conclusions are derived. -/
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
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖)
    (c a : ℝ → Plane) {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 1) :
    Integrable (sourceRate ε μ u P c a Ω) timeMeasure ∧
      AbsolutelyContinuousOnInterval (energy η ε μ P Ω) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (energy η ε μ P Ω) (sourceRate ε μ u P c a Ω t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        energy η ε μ P Ω t = energy η ε μ P Ω 0 + ∫ s in 0..t, sourceRate ε μ u P c a Ω s := by
  have hQ := ClusterSourceEnergyRate.energy_transport_source_local η ε μ μ₀ hflow htransport
    h1 hTop hpos hmass hc hεsum hμ hu hU hspeed hK hS hKS hP hTube hCenters
    hstream hstreamCenter hell hsep
  have hI := signedVariance_transport hflow ε μ μ₀ htransport h1 hTop hmass hc hμ hu hU hspeed
  have hΩhalf : AbsolutelyContinuousOnInterval (fun t => Ω t / 2) 0 1 := by
    simpa only [div_eq_mul_inv, mul_comm] using hΩ.const_mul (2 : ℝ)⁻¹
  have hac : AbsolutelyContinuousOnInterval (energy η ε μ P Ω) 0 1 :=
    hQ.2.1.add (hΩhalf.fun_mul hI.2.1)
  obtain ⟨R, _, hs⟩ := ClusterVarianceDynamics.exists_common_support hflow htransport hc hU hspeed
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := sourceRate_eq_productRate ε μ u P c a Ω t
    (fun i => (Invariants.memLp_iff_at_every_time hflow (htransport i) 1 t ht).mpr (h1 i))
    (fun i => (Invariants.memLp_iff_at_every_time hflow (htransport i) ⊤ t ht).mpr (hTop i)) (hs t ht)
  have hΩd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), HasDerivAt Ω (deriv Ω t) t := by
    filter_upwards [hΩ.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (ht (by simpa only [uIcc_of_le zero_le_one] using Ioo_subset_Icc_self htm)).hasDerivAt
  have hd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
      HasDerivAt (energy η ε μ P Ω) (sourceRate ε μ u P c a Ω t) t := by
    filter_upwards [hQ.2.2.1, hI.2.2.1, hΩd, ae_restrict_mem measurableSet_Ioo]
      with t hQt hIt hΩt ht
    rw [heq t (Ioo_subset_Icc_self ht)]
    convert! hQt.add ((hΩt.div_const 2).mul hIt) using 1
    ring
  have hFTC := integrable_and_ftc_of_ac_hasDerivAt hac hd
  exact ⟨hFTC.1, hac, hd, hFTC.2⟩

end EulerLean.Patch.RigidClusterEnergyTransport

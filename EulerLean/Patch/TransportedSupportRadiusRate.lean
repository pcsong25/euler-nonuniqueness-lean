import EulerLean.Patch.SupportRadiusSourceRate
import EulerLean.Foundation.IntegratedGronwall

/-!
# Actual original-time transported support rate on one conull time set

Source: (7.9), PDF pp.79--80. The SAME original-interval invertible MP
RLF and exact component transport supply actual current norms, positivity,
unit masses, preserved heights and centroid jets. The rotation angle is
the literal primitive of the merely AC Omega. Fubini and a finite common
intersection give ONE conull time set before ALL components and points.

The variance and physical moment bounds are the independent concentration
and (7.8) inputs, intended to be discharged by their proved source
applications. No maximum AC, radius rate, future support conclusion or
per-time parameter choice is assumed. Actual A(t) stays in the cost.
-/

noncomputable section
namespace EulerLean.Patch.TransportedSupportRadiusRate

open Set Filter MeasureTheory Euler TransportMoment AdaptedRadius
  AdaptedParameterScalar AdaptedRateDecomposition SupportRadiusMaterialRate MaterialStreamHessian
open scoped ENNReal Topology

def angle (Ω : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Ω s

theorem source_uniform_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ell r A0 Ω0 Cvar Cm : ℝ} (hell : 0 < ell) (hr : 0 < r) (hrl : r ≤ ell / 16)
    (hA0 : 0 ≤ A0) (hΩ0 : 0 ≤ Ω0) (hCvar : 0 ≤ Cvar) (hCm : 0 ≤ Cm) :
    ∃ R > 0, R ≤ r / 2 ∧ R ≤ ell / 32 ∧ ∃ C > 0,
      ∀ {η T spre : ℝ}, 0 < η → 0 < T → 0 ≤ spre →
      ∀ (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
        (u X Y : ℝ → Plane → Plane),
        Flow.IsInvertibleRegularLagrangianFlowOn T u X Y →
        (∀ j, Flow.ExactTransportOn T (μ j) (μ₀ j) X) →
        (∀ j, |ε j| = 1) →
        (∀ j, MemLp (μ₀ j) 1 volume) → (∀ j, MemLp (μ₀ j) ⊤ volume) →
        (∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ j x) →
        (∀ j, ∀ᵐ x ∂(volume : Measure Plane), μ₀ j x ≤ (Real.pi * η ^ 2)⁻¹) →
        (∀ j, (∫ x : Plane, μ₀ j x) = 1) → (∀ j, HasCompactSupport (μ₀ j)) →
        (∀ j, AEStronglyMeasurable (Function.uncurry (μ j))
          (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) →
        AEStronglyMeasurable (Function.uncurry u)
          (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) →
        ∀ U : ℝ, 0 ≤ U → (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U) →
        ∀ (Ψ : ℝ × Plane → ℝ) (c vframe : ℝ → Plane) (Ω A B H : ℝ → ℝ),
        AbsolutelyContinuousOnInterval Ω 0 T →
        (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) → (∀ t ∈ Icc (0 : ℝ) T, A t ≤ A0) →
        (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t) → (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t) →
        (∀ t ∈ Icc (0 : ℝ) T, |Ω t| ≤ Ω0) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.ball (centroid (μ j) t) r → μ j t x = 0) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centroid (μ i) t - centroid (μ j) t‖) →
        (∀ t ∈ Icc (0 : ℝ) T, (∑ j, CorrectedEnergyStatic.variance (μ j t)) ≤ Cvar * η ^ 2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ j,
          (∫ x : Plane, μ j t x * ‖x - centroid (μ j) t‖ ^ 24) ≤ Cm * (η * (1 + (spre + t))) ^ 8) →
        ∀ J : ℝ → ι → Set ℝ,
        (∀ t ∈ Icc (0 : ℝ) T, ∀ j, IsOpen (J t j)) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ j, t ∈ J t j) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ j,
          ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
            (J t j ×ˢ Metric.ball (centroid (μ j) t) (2 * r))) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ j s, s ∈ J t j →
          ∀ x ∈ Metric.ball (centroid (μ j) t) (2 * r), ContDiffAt ℝ 3 Ψ (s, x)) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ j s, s ∈ J t j →
          ∀ x ∈ Metric.ball (centroid (μ j) t) (2 * r),
            perp (gradient (fun z : Plane => Ψ (s, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u s x) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centroid (μ j) t‖ < 2 * r →
          ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ A t) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centroid (μ j) t‖ < 2 * r →
          ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
            (PointEnergyVelocity.pointVelocity ε (ClusterCorrectedTransport.centers μ) Ψ t j) (t, x)‖ ≤ B t) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centroid (μ j) t‖ < 2 * r →
          ‖spatialHessian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ H t) →
        ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ (i : ι) (y : Plane),
          let a := parameterPath (fun j => centroid (μ j)) (angle Ω) Ω
          let ρ := physicalRadius ε i Ψ (a t, framePoint i (a t) y)
          Real.exp 1 * η ≤ ρ → ‖y‖ < R →
          let k := ActualAdaptedTimeCost.cost η (A t) (B t) (H t)
            (RigidEnergyRateEstimate.defectBound ε μ Ψ c vframe Ω t) (Ω t) (deriv Ω t)
          ContDiffAt ℝ 1 (physicalRadius ε i Ψ) (a t, framePoint i (a t) y) ∧
            |fderiv ℝ (physicalRadius ε i Ψ) (a t, framePoint i (a t) y)
              (deriv a t, u t (framePoint i (a t) y))| ≤
              C * (η / ρ ^ 2 + η ^ 3 * (1 + (spre + t)) ^ 4 / ρ ^ 12 + η ^ 2 * (1 + H t) + k * ρ ^ 3) := by
  obtain ⟨R, hR, hRr, hRell, C, hC, hRate⟩ :=
    SupportRadiusSourceRate.source_uniform_bound (ι := ι) hell hr hrl hA0 hΩ0 hCvar hCm
  refine ⟨R, hR, hRr, hRell, C, hC, ?_⟩
  intro η T spre hη hT hpre ε μ μ₀ u X Y hflow htransport hε h1 hTop hpos hheight hmass hc hμ hu U hU hspeed
    Ψ c vframe Ω A B H hΩ hAsel hAle hB0 hH0 hΩbound hs hsep hvar hm24 J hJ htJ hV hΨ hstream hA hB hH
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : ι) :=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htransport j)
      (h1 j) (hTop j) (hpos j) (hmass j) ht
  have hCurrentHeight (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : ι) :
      ∀ᵐ x ∂(volume : Measure Plane), μ j t x ≤ (Real.pi * η ^ 2)⁻¹ := by
    have hi := hflow.inverse_at t ht
    have heq := (hi.transport_iff (μ j t) (μ₀ j)).mp (htransport j t ht)
    filter_upwards [heq, hi.inverse_measurePreserving.quasiMeasurePreserving.ae (hheight j)] with x hx hh
    rw [hx]
    exact hh
  have hcent (j : ι) := IntervalCentroidTransport.centroid_transport hT hflow (htransport j)
    (memLp_one_iff_integrable.mp (h1 j)) (hc j) (hμ j) hu hU hspeed
  have hΩHD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt Ω (deriv Ω t) t := by
    filter_upwards [hΩ.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (ht (by simpa only [uIcc_of_le hT.le] using Ioo_subset_Icc_self htm)).hasDerivAt
  have hΩint : IntervalIntegrable Ω volume 0 T := hΩ.continuousOn.intervalIntegrable
  have hθHD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt (angle Ω) (Ω t) t :=
    IntegratedGronwall.ae_hasDerivAt_primitive hT.le hΩint
  filter_upwards [ae_all_iff.mpr (fun j => (hcent j).2.2.1), hΩHD, hθHD,
    hu.prodMk_left.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
    ae_restrict_mem measurableSet_Ioo] with t hbt hΩt hθt hut htm
  have ht : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htm
  intro i y
  dsimp only
  intro hcontact hy
  exact hRate ε μ u Ψ c vframe (angle Ω) Ω t hε
    (fun j => (hp t ht j).1) (fun j => (hp t ht j).2.1) (fun j => (hp t ht j).2.2.1)
    (fun j => (hp t ht j).2.2.2) hut U (hspeed t ht) η (spre + t) (A t) (B t) (H t)
    hη (add_nonneg hpre ht.1) (hAsel t ht) (hAle t ht) (hB0 t ht) (hH0 t ht) (hΩbound t ht)
    (hs t ht) (hsep t ht) (hvar t ht) (hm24 t ht) hbt hθt hΩt
    (J t) (hJ t ht) (htJ t ht) (hV t ht) (hΨ t ht) (hstream t ht) (hA t ht) (hB t ht) (hH t ht)
    i y (hCurrentHeight t ht i) hcontact hy

end EulerLean.Patch.TransportedSupportRadiusRate

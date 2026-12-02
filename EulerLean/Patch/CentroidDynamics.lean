import EulerLean.Patch.ClusterImpulse

/-!
# Actual transported centroid dynamics and source averaging errors

Source: equation (7.1), PDF page 75. One actual invertible MP regular
Lagrangian flow transports all component densities. Initial properties are
transferred by exact transport, and the genuine material first-moment theorem
supplies the centroid's AC and AE derivative. The source rate is identified
with the actual velocity average after proving every weighted integrability.
No centroid ODE, future support estimate, or Euler PDE is supplied as an oracle.
-/

noncomputable section
namespace EulerLean.Patch.CentroidDynamics

open Set Filter MeasureTheory Euler TransportMoment ClusterEnergy
open scoped ENNReal Topology

def internalError {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (i : ι) (t : ℝ) : Plane :=
  ClusterImpulse.internalError ε (fun j => μ j t) i

def exteriorError (μ : ℝ → Plane → ℝ) (V : ℝ → Plane → Plane) (t : ℝ) : Plane :=
  ∫ x : Plane, μ t x • (V t x - V t (centroid μ t))

def pointVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane) (i : ι) (t : ℝ) : Plane :=
  CentroidAveragingError.pointField ε (fun j => μ j t) i + V t (centroid (μ i) t)

def sourceRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane) (i : ι) (t : ℝ) : Plane :=
  pointVelocity ε μ V i t + internalError ε μ i t + exteriorError (μ i) V t

/-- Exact transport and the genuine inverse MP map preserve the physical
patch properties at EVERY time, rather than assuming them along the orbit. -/
theorem transported_patch_properties {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransport μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ x) (hmass : (∫ x : Plane, μ₀ x) = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MemLp (μ t) 1 volume ∧ MemLp (μ t) ⊤ volume ∧
      (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ t x) ∧ (∫ x : Plane, μ t x) = 1 := by
  have heq := ((hflow.inverse_at t ht).transport_iff (μ t) μ₀).mp (htransport t ht)
  have hp := (hflow.inverse_at t ht).inverse_measurePreserving.quasiMeasurePreserving.ae hpos
  refine ⟨(Invariants.memLp_iff_at_every_time hflow htransport 1 t ht).mpr h1,
    (Invariants.memLp_iff_at_every_time hflow htransport ⊤ t ht).mpr hTop, ?_, ?_⟩
  · filter_upwards [heq, hp] with x hx hpx
    rw [hx]
    exact hpx
  · exact (Invariants.casimirs_at_every_time hflow htransport id
      (memLp_one_iff_integrable.mp h1) t ht).2.trans hmass

/-- The initial centroid is that of the ACTUAL supplied datum. -/
theorem centroid_initial {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransport μ μ₀ X) :
    centroid μ 0 = ∫ x : Plane, μ₀ x • x := by
  apply integral_congr_ae
  filter_upwards [hflow.trajectories, htransport 0 (by simp)] with x hx ht
  rw [hx.2.1] at ht
  rw [ht]

/-- At an actual measurable velocity slice all source errors and velocity
averages are genuinely integrable before the source equation is identified. -/
theorem sourceRate_eq_centroidRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u V : ℝ → Plane → Plane) {t U : ℝ}
    (h1 : ∀ j, MemLp (μ j t) 1 volume) (hTop : ∀ j, MemLp (μ j t) ⊤ volume)
    (hmass : ∀ j, (∫ x : Plane, μ j t x) = 1)
    (hu : AEStronglyMeasurable (u t) volume) (hspeed : ∀ x, ‖u t x‖ ≤ U)
    (hfield : ∀ x, u t x = canonicalVelocity (vorticity ε (fun j => μ j t)) x + V t x) (i : ι) :
    Integrable (fun x : Plane => μ i t x • u t x) volume ∧
      Integrable (fun x : Plane => μ i t x • V t x) volume ∧
      Integrable (fun x : Plane => μ i t x • (V t x - V t (centroid (μ i) t))) volume ∧
      sourceRate ε μ V i t = centroidRate (μ i) u t := by
  have hiu : Integrable (fun x : Plane => μ i t x • u t x) volume :=
    (memLp_one_iff_integrable.mp (h1 i)).smul_bdd U hu (Eventually.of_forall hspeed)
  have hic := (ClusterImpulse.averagedField_eq_pair_sum ε (fun j => μ j t) h1 hTop i).1
  have hμ := memLp_one_iff_integrable.mp (h1 i)
  have heq (x : Plane) : V t x = u t x - canonicalVelocity (vorticity ε (fun j => μ j t)) x := by
    rw [hfield x]
    abel
  have hiV : Integrable (fun x : Plane => μ i t x • V t x) volume := by
    simpa only [heq, smul_sub, Pi.sub_def] using hiu.sub hic
  have hiC : Integrable (fun x : Plane => μ i t x • V t (centroid (μ i) t)) volume :=
    hμ.smul_const _
  have hiE : Integrable (fun x : Plane => μ i t x • (V t x - V t (centroid (μ i) t))) volume := by
    simpa only [smul_sub, Pi.sub_def] using hiV.sub hiC
  have hE : exteriorError (μ i) V t = (∫ x : Plane, μ i t x • V t x) - V t (centroid (μ i) t) := by
    unfold exteriorError
    simp_rw [smul_sub]
    rw [integral_sub hiV hiC, integral_smul_const, hmass i, one_smul]
  have hRate : centroidRate (μ i) u t = ClusterImpulse.averagedField ε (fun j => μ j t) i +
      (∫ x : Plane, μ i t x • V t x) := by
    unfold centroidRate ClusterImpulse.averagedField
    simp_rw [hfield, smul_add]
    exact integral_add hic hiV
  refine ⟨hiu, hiV, hiE, ?_⟩
  rw [sourceRate, pointVelocity, internalError, hE, hRate,
    ClusterImpulse.internalError_eq_average_sub_point ε (fun j => μ j t) h1 hTop i]
  abel

/-- Genuine AC/AE source (7.1), derived from one actual transported family
on the original physical interval [0,1]. No future geometry is needed for
this exact equation. The error estimates are a separate specialization. -/
theorem centroid_source_dynamics {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ) (V : ℝ → Plane → Plane)
    (htransport : ∀ i, Flow.ExactTransport (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i)) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x‖ ≤ U)
    (hfield : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      u t x = canonicalVelocity (vorticity ε (fun j => μ j t)) x + V t x) :
    ∀ i, Integrable (sourceRate ε μ V i) timeMeasure ∧
      AbsolutelyContinuousOnInterval (centroid (μ i)) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (centroid (μ i)) (sourceRate ε μ V i t) t) ∧
      centroid (μ i) 0 = ∫ x : Plane, μ₀ i x • x := by
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (j : ι) :=
    transported_patch_properties hflow (htransport j) (h1 j) (hTop j) (hpos j) (hmass j) ht
  have hu' := hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at hu'
  have heq (i : ι) : sourceRate ε μ V i =ᵐ[timeMeasure] centroidRate (μ i) u := by
    filter_upwards [hu'.prodMk_left, ae_restrict_mem measurableSet_Icc] with t hut ht
    exact (sourceRate_eq_centroidRate ε μ u V
      (fun j => (hp t ht j).1) (fun j => (hp t ht j).2.1) (fun j => (hp t ht j).2.2.2)
      hut (hspeed t ht) (hfield t ht) i).2.2.2
  intro i
  have ht := centroid_transport hflow (htransport i) (memLp_one_iff_integrable.mp (h1 i))
    (hc i) (hμ i) hu hU hspeed
  refine ⟨ht.1.congr (heq i).symm, ht.2.1, ?_, centroid_initial hflow (htransport i)⟩
  filter_upwards [ht.2.2.1, (heq i).filter_mono
    (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))] with t hdt het
  rw [het]
  exact hdt

/-- On the actual provided separated support neighborhoods, the two source
errors obey their genuine static bounds. Every time-slice patch property is
derived from the same flow and original data before the estimates are used.
These hypotheses describe a stopped interval; no future confinement is asserted. -/
theorem source_error_bounds_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ) (V : ℝ → Plane → Plane)
    (htransport : ∀ j, Flow.ExactTransport (μ j) (μ₀ j) X)
    (h1 : ∀ j, MemLp (μ₀ j) 1 volume) (hTop : ∀ j, MemLp (μ₀ j) ⊤ volume)
    (hpos : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ j x)
    (hmass : ∀ j, (∫ x : Plane, μ₀ j x) = 1) (hε : ∀ j, |ε j| = 1)
    (i : ι) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {r ell H : ℝ}
    (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 8)
    (hs : ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centroid (μ j) t) r → μ j t x = 0)
    (hsep : ∀ j, j ≠ i → ell ≤ ‖centroid (μ i) t - centroid (μ j) t‖)
    (hV : ∀ x, ‖x - centroid (μ i) t‖ < 2 * r → ContDiffAt ℝ 2 (V t) x)
    (hH : ∀ x, ‖x - centroid (μ i) t‖ < 2 * r → ‖fderiv ℝ (fderiv ℝ (V t)) x‖ ≤ H) :
    ‖internalError ε μ i t‖ ≤ (256 * (Fintype.card ι : ℝ) / ell ^ 3) *
      ∑ j, ∫ x : Plane, μ j t x * ‖x - centroid (μ j) t‖ ^ 2 ∧
      ‖exteriorError (μ i) V t‖ ≤ H * ∫ x : Plane, μ i t x * ‖x - centroid (μ i) t‖ ^ 2 := by
  have hp (j : ι) := transported_patch_properties hflow (htransport j)
    (h1 j) (hTop j) (hpos j) (hmass j) ht
  have hI := CentroidAveragingError.internal_centroid_error ε (fun j => μ j t) i hε
    (fun j => (hp j).1) (fun j => (hp j).2.1) (fun j => (hp j).2.2.1)
    (fun j => (hp j).2.2.2) hr hell hrl hs hsep
  have heq : (∫ x : Plane, μ i t x • CentroidAveragingError.internalField ε (fun j => μ j t) i x) -
      CentroidAveragingError.pointField ε (fun j => μ j t) i = internalError ε μ i t := by
    rw [hI.2.1]
    simp only [internalError, ClusterImpulse.internalError, CentroidAveragingError.pointField,
      smul_sub, Finset.sum_sub_distrib]
  have hE := CentroidAveragingError.exterior_centroid_error hr (hp i).2.1 (hp i).2.2.1
    (hp i).2.2.2 (hs i) hV hH
  refine ⟨?_, ?_⟩
  · rw [← heq]
    exact hI.2.2.2
  · exact hE.2

end EulerLean.Patch.CentroidDynamics

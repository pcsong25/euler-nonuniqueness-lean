import EulerLean.Patch.ClusterVarianceDynamics
import EulerLean.Patch.RigidEnergyRateEstimate
import EulerLean.Patch.RotationCost
import EulerLean.Patch.PointwiseClusterReplacement
import EulerLean.Euler.IntervalFlow

/-!
# Actual representative extension for the prescribed source exterior field

The paper specifies u=K*(sum epsilon_i mu_i)+V on its physical interval.
The auxiliary velocity below uses that literal formula at ALL real times.
It equals the original velocity throughout [0,T], hence preserves the
SAME actual flow, inverse maps, exact transports, joint a.e. measurability
and speed there. This changes no physical trajectory or PDE on [0,T].
Its algebraically defined exterior field is V globally, so genuine local
source jets outside the interval are usable without extra assumptions on
the original representative. Actual point velocities and finite norm
budgets are identified with the literal prescribed-field formulas.
-/

noncomputable section
namespace EulerLean.Patch.PrescribedExteriorTransport

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open scoped ENNReal NNReal Topology

variable {ι : Type*} [Fintype ι]

def velocity (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane)
    (t : ℝ) (x : Plane) : Plane :=
  canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x

theorem velocity_eq_on {ε : ι → ℝ} {μ : ι → ℝ → Plane → ℝ}
    {u V : ℝ → Plane → Plane} {T : ℝ}
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : velocity ε μ V t = u t :=
  funext fun x => (hfield t ht x).symm

/-- This GLOBAL identity is why the representative extension is useful:
actual exterior derivatives retain the prescribed source field. -/
theorem exteriorField_velocity (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (V : ℝ → Plane → Plane) : ClusterVarianceDynamics.exteriorField ε μ (velocity ε μ V) = V := by
  funext t x
  simp only [ClusterVarianceDynamics.exteriorField, velocity, add_sub_cancel_left]

theorem exteriorVelocity_velocity (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (V : ℝ → Plane → Plane) : PointwiseClusterReplacement.exteriorVelocity ε μ (velocity ε μ V) = V := by
  funext t x
  simp only [PointwiseClusterReplacement.exteriorVelocity, velocity,
    ClusterVarianceDynamics.clusterVorticity, add_sub_cancel_left]

theorem uncurry_velocity_ae_eq {ε : ι → ℝ} {μ : ι → ℝ → Plane → ℝ}
    {u V : ℝ → Plane → Plane} {T : ℝ}
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x) :
    Function.uncurry (velocity ε μ V) =ᵐ[
      ((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)] Function.uncurry u := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with p hp
  exact congrFun (velocity_eq_on hfield hp) p.2

theorem aestronglyMeasurable_velocity {ε : ι → ℝ} {μ : ι → ℝ → Plane → ℝ}
    {u V : ℝ → Plane → Plane} {T : ℝ}
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
    AEStronglyMeasurable (Function.uncurry (velocity ε μ V))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) :=
  hu.congr (uncurry_velocity_ae_eq hfield).symm

theorem speed_velocity {ε : ι → ℝ} {μ : ι → ℝ → Plane → ℝ}
    {u V : ℝ → Plane → Plane} {T U : ℝ}
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖velocity ε μ V t x‖ ≤ U := by
  intro t ht x
  rw [velocity_eq_on hfield ht]
  exact hspeed t ht x

/-- The SAME common conull trajectory set and inverse maps are retained.
The velocity is changed only outside the actual physical interval. -/
theorem regularLagrangianFlow_velocity {ε : ι → ℝ} {μ : ι → ℝ → Plane → ℝ}
    {u V X Y : ℝ → Plane → Plane} {T : ℝ}
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x)
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y) :
    Flow.IsInvertibleRegularLagrangianFlowOn T (velocity ε μ V) X Y := by
  refine ⟨hflow.measurable, hflow.inverse_at, ?_⟩
  filter_upwards [hflow.trajectories] with x hx
  refine ⟨hx.1, hx.2.1, ?_⟩
  filter_upwards [hx.2.2, ae_restrict_mem measurableSet_Ioo] with t ht htm
  rw [velocity_eq_on hfield (Ioo_subset_Icc_self htm)]
  exact ht

/-- Exact transport does not depend on the velocity representative:
the literal component densities, initial densities and maps are unchanged. -/
theorem transported_family {ε : ι → ℝ} {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    {u V X Y : ℝ → Plane → Plane} {T : ℝ}
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x)
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X) :
    Flow.IsInvertibleRegularLagrangianFlowOn T (velocity ε μ V) X Y ∧
      ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X :=
  ⟨regularLagrangianFlow_velocity hfield hflow, htransport⟩

variable [DecidableEq ι]

def sourcePointVelocity (ε : ι → ℝ) (b : ι → ℝ → Plane) (V : ℝ → Plane → Plane)
    (t : ℝ) (i : ι) : Plane :=
  (∑ j ∈ Finset.univ.erase i, ε j • kernel (b i t - b j t)) + V t (b i t)

def sourceRelativeVelocity (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (V : ℝ → Plane → Plane) (c a : ℝ → Plane) (Ω : ℝ → ℝ) (t : ℝ) (i : ι) : Plane :=
  sourcePointVelocity ε (centers μ) V t i - a t - Ω t • perp (centers μ i t - c t)

def sourceDefect (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (V : ℝ → Plane → Plane) (c a : ℝ → Plane) (Ω : ℝ → ℝ) (t : ℝ) : ℝ≥0 :=
  Finset.univ.sup fun i => ‖sourceRelativeVelocity ε μ V c a Ω t i‖₊

theorem pointVelocity_eq_source (ε : ι → ℝ) (b : ι → ℝ → Plane)
    (P : ℝ × Plane → ℝ) (V : ℝ → Plane → Plane) (t : ℝ)
    (hstream : ∀ i, perp (gradient (fun x => P (t, x)) (b i t)) = V t (b i t)) :
    PointEnergyVelocity.pointVelocity ε b P t = sourcePointVelocity ε b V t := by
  funext i
  simp only [PointEnergyVelocity.pointVelocity, sourcePointVelocity, hstream i]

theorem relativeVelocity_eq_source (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (P : ℝ × Plane → ℝ) (V : ℝ → Plane → Plane) (c a : ℝ → Plane)
    (Ω : ℝ → ℝ) (t : ℝ)
    (hstream : ∀ i, perp (gradient (fun x => P (t, x)) (centers μ i t)) = V t (centers μ i t)) :
    RigidEnergyCorrection.relativeVelocity (fun j => μ j t)
      (PointEnergyVelocity.pointVelocity ε (centers μ) P t) (c t) (a t) (Ω t) =
      sourceRelativeVelocity ε μ V c a Ω t := by
  rw [pointVelocity_eq_source ε (centers μ) P V t hstream]
  rfl

theorem defectBound_eq_source (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (P : ℝ × Plane → ℝ) (V : ℝ → Plane → Plane) (c a : ℝ → Plane)
    (Ω : ℝ → ℝ) (t : ℝ)
    (hstream : ∀ i, perp (gradient (fun x => P (t, x)) (centers μ i t)) = V t (centers μ i t)) :
    RigidEnergyRateEstimate.defectBound ε μ P c a Ω t = sourceDefect ε μ V c a Ω t := by
  unfold RigidEnergyRateEstimate.defectBound sourceDefect
  rw [relativeVelocity_eq_source ε μ P V c a Ω t hstream]

/-- Literal equality of the actual source budget at a genuine stream
slice. No integrability or budget bound is inferred from this algebra. -/
theorem budget_eq_source_at (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (P : ℝ × Plane → ℝ) (V : ℝ → Plane → Plane) (c a : ℝ → Plane)
    (Ω A B H : ℝ → ℝ) (t : ℝ)
    (hstream : ∀ i, perp (gradient (fun x => P (t, x)) (centers μ i t)) = V t (centers μ i t)) :
    RotationCost.budget A B H (fun s => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω s : ℝ)) Ω t =
      RotationCost.budget A B H (fun s => (sourceDefect ε μ V c a Ω s : ℝ)) Ω t := by
  simp only [RotationCost.budget, defectBound_eq_source ε μ P V c a Ω t hstream]

theorem defectBound_ae_eq_source (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (P : ℝ × Plane → ℝ) (V : ℝ → Plane → Plane) (c a : ℝ → Plane)
    (Ω : ℝ → ℝ) {T : ℝ}
    (hstream : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      perp (gradient (fun x => P (t, x)) (centers μ i t)) = V t (centers μ i t)) :
    (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) =ᵐ[
      (volume : Measure ℝ).restrict (Icc 0 T)] fun t => (sourceDefect ε μ V c a Ω t : ℝ) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact congrArg (fun q : ℝ≥0 => (q : ℝ)) (defectBound_eq_source ε μ P V c a Ω t (hstream t ht))

theorem aestronglyMeasurable_defectBound (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (P : ℝ × Plane → ℝ) (V : ℝ → Plane → Plane) (c a : ℝ → Plane)
    (Ω : ℝ → ℝ) {T : ℝ}
    (hstream : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      perp (gradient (fun x => P (t, x)) (centers μ i t)) = V t (centers μ i t))
    (hsource : AEStronglyMeasurable (fun t => (sourceDefect ε μ V c a Ω t : ℝ))
      ((volume : Measure ℝ).restrict (Icc 0 T))) :
    AEStronglyMeasurable (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ))
      ((volume : Measure ℝ).restrict (Icc 0 T)) :=
  hsource.congr (defectBound_ae_eq_source ε μ P V c a Ω hstream).symm

theorem integrable_budget_iff_source (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (P : ℝ × Plane → ℝ) (V : ℝ → Plane → Plane) (c a : ℝ → Plane)
    (Ω A B H : ℝ → ℝ) {T : ℝ}
    (hstream : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      perp (gradient (fun x => P (t, x)) (centers μ i t)) = V t (centers μ i t)) :
    Integrable (RotationCost.budget A B H
      (fun t => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t : ℝ)) Ω)
      ((volume : Measure ℝ).restrict (Icc 0 T)) ↔
    Integrable (RotationCost.budget A B H (fun t => (sourceDefect ε μ V c a Ω t : ℝ)) Ω)
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact budget_eq_source_at ε μ P V c a Ω A B H t (hstream t ht)

theorem integral_budget_eq_source (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (P : ℝ × Plane → ℝ) (V : ℝ → Plane → Plane) (c a : ℝ → Plane)
    (Ω A B H : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hstream : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      perp (gradient (fun x => P (t, x)) (centers μ i t)) = V t (centers μ i t)) :
    (∫ t in 0..T, RotationCost.budget A B H
      (fun s => (RigidEnergyRateEstimate.defectBound ε μ P c a Ω s : ℝ)) Ω t) =
    ∫ t in 0..T, RotationCost.budget A B H (fun s => (sourceDefect ε μ V c a Ω s : ℝ)) Ω t := by
  apply intervalIntegral.integral_congr
  intro t ht
  exact budget_eq_source_at ε μ P V c a Ω A B H t
    (hstream t (by simpa only [uIcc_of_le hT] using ht))

end EulerLean.Patch.PrescribedExteriorTransport

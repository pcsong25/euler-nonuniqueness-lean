import EulerLean.Patch.SourceExteriorSpatialNormC0
import EulerLean.Patch.SourceExteriorMaterialNormC1
import EulerLean.Patch.LiteralNormSourceSupport

/-!
# Literal C1 source coefficients from actual transport and field data

Source PDF p.24, the actual coefficients and budget in (3.12). The SAME
original transport derives all centroid/mean AC and the true source-defect
L1. Closed spatial slices and actual spatial jet continuity give literal
A/H compact identities, continuity and genuine L1 of A, H and H squared.
C1 of the ACTUAL Jacobian only on an OPEN INTERIOR tube gives the literal
FULL independent frozen i / receiving j B. A genuine integrable material
envelope gives B L1 before assembling the actual source budget.

The exterior is fixed internally as original u minus the canonical WHOLE
modeled cluster. No supplied centroid AC, mean derivative, coefficient
measurability, desired norm bounds, budget-integrability certificate,
Pe, time infinity or endpoint material jet is used. Closed V continuity
on the whole physical slab is an honest input, available for the actual
remote hierarchy field. Spatial neighborhoods need be open only in space.
The material tube and caps concern ONLY Ioo(0,T). The positive interval
and qualitative transported field inputs remain explicit. This proves
qualitative coefficient/budget data, not numerical budget smallness,
finite-history construction or the main theorem.
-/

noncomputable section
namespace EulerLean.Patch.LiteralSourceCoefficientDataC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport MaterialStreamHessian
open scoped ENNReal Topology
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem coefficient_certificates {r T ell : ℝ} (hr : 0 < r) (hT : 0 < T) (hell : 0 < ell)
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {Umax : ℝ} (hUmax : 0 ≤ Umax) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ Umax)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t-centers μ j t‖)
    (hVC : ContinuousOn (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      (Icc (0 : ℝ) T ×ˢ univ))
    {U : ℝ → Set Plane}
    (hU : ∀ t ∈ Icc (0 : ℝ) T, IsOpen (U t))
    (hSlice : ∀ t ∈ Icc (0 : ℝ) T,
      ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t) (U t))
    (hGC : ContinuousOn (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
      {p | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ U p.1})
    (hHC : ContinuousOn (spatialHessian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)))
      {p | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ U p.1})
    (hSpatialTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x,
      x ∈ Metric.closedBall (centers μ i t) (2*r) → x ∈ U t)
    {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hG : ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))) S)
    (hMaterialTube : ∀ t ∈ Ioo (0 : ℝ) T, ∀ j x,
      x ∈ Metric.closedBall (centers μ j t) (2*r) → (t,x) ∈ S)
    {E : ℝ → ℝ} (hE : Integrable E ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hBound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i j x,
      x ∈ Metric.closedBall (centers μ j t) (2*r) →
      ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ)
          (ClusterVarianceDynamics.exteriorField ε μ u) t i) (t,x)‖ ≤ E t)
    {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T) :
    let V := ClusterVarianceDynamics.exteriorField ε μ u
    let A := SourceExteriorNormIdentification.spatialNorm (2*r) (centers μ) V
    let B := SourceExteriorNormIdentification.materialNorm (2*r) ε (centers μ) V
    let H := SourceExteriorNormIdentification.hessianNorm (2*r) (centers μ) V
    AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
    AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
    AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
    (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) ∧ (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t) ∧
    (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x-centers μ i t‖ < 2*r →
      ‖spatialJacobian (Function.uncurry V) (t,x)‖ ≤ A t) ∧
    (∀ t ∈ Ioo (0 : ℝ) T, ∀ i j x, ‖x-centers μ j t‖ < 2*r →
      ‖materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i) (t,x)‖ ≤ B t) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x-centers μ j t‖ < 2*r →
      ‖spatialHessian (Function.uncurry V) (t,x)‖ ≤ H t) ∧
    Integrable (LiteralNormSourceSupport.budget r ε μ V Ω) ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  let V := ClusterVarianceDynamics.exteriorField ε μ u
  have hgraph (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      (t,centers μ i t) ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Plane) := ⟨ht,mem_univ _⟩
  have hMean := SourceMeanCenterC0.transported_source_data ε hT hell hflow htransport h1 hc hμ hu
    hUmax hspeed hsep hΩ (S := fun _ => Icc (0 : ℝ) T ×ˢ univ) (fun _ => hVC) hgraph
  have hb (i : ι) : ContinuousOn (centers μ i) (Icc (0 : ℝ) T) :=
    (hMean.1 i).continuousOn.mono Icc_subset_uIcc
  have hr2 : 0 < 2*r := by positivity
  have hSpatial := SourceExteriorSpatialNormC0.properties hr2 hb hU hSlice hGC hHC hSpatialTube
  have hSpatialI := SourceExteriorSpatialNormC0.integrable hr2 hb hU hSlice hGC hHC hSpatialTube
  have hMaterial := SourceExteriorMaterialNormC1.properties hr2 hell ε hb hsep hVC hgraph hS hG hMaterialTube
  have hMaterialI := SourceExteriorMaterialNormC1.integrable hr2 hell ε hb hsep hVC hgraph hS hG hMaterialTube hE hBound
  have hD : Integrable (fun t => |deriv Ω t|) ((volume : Measure ℝ).restrict (Icc 0 T)) := by
    simpa only [Real.norm_eq_abs] using CompactLabelScalarMaximum.integrable_norm_deriv hT hΩ
  have hBudgetI : Integrable (LiteralNormSourceSupport.budget r ε μ V Ω)
      ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    ((((hSpatialI.1.add hMaterialI).add hSpatialI.2.1).add hSpatialI.2.2).add hD).add hMean.2.2.2.2.2.2.2
  refine ⟨hSpatialI.1.aestronglyMeasurable,hMaterialI.aestronglyMeasurable,
    hSpatialI.2.1.aestronglyMeasurable,
    fun t _ => (SourceExteriorNormIdentification.norms_nonneg (2*r) ε (centers μ) V t).1,
    fun t _ => (SourceExteriorNormIdentification.norms_nonneg (2*r) ε (centers μ) V t).2.1,
    fun t _ => (SourceExteriorNormIdentification.norms_nonneg (2*r) ε (centers μ) V t).2.2,
    ?_,?_,?_,hBudgetI⟩
  · intro t ht i x hx
    exact (hSpatial.2.2 t ht).2.2.2.2.2.2 i x (Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hx.le)) |>.2.2.1
  · intro t ht i j x hx
    exact (hMaterial.2.2 t ht).2.2.2.2 i j x (Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hx.le))
  · intro t ht j x hx
    exact (hSpatial.2.2 t ht).2.2.2.2.2.2 j x (Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hx.le)) |>.2.2.2

end EulerLean.Patch.LiteralSourceCoefficientDataC1

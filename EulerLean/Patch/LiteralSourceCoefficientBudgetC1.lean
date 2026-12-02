import EulerLean.Patch.LiteralSourceCoefficientDataC1

/-!
# Actual C1 coefficient certificates from the genuine literal full budget

Source PDF p.24,(3.12). The original transport and true closed spatial /
interior C1 field data derive actual literal union norms and FULL
independent frozen-index/receiving-index point bounds. The actual material
raw norm is finite BEFORE its real value supplies a point bound. Every
nonnegative budget term is literal, so B is bounded by that SAME budget.

A genuine, separately proved full-budget L1 hypothesis then supplies the
integrable material envelope required by the existing coefficient
producer. No free envelope, desired point bound, coefficient ASM or
numerical-smallness-to-integrability inference is assumed. Actual source
applications obtain that L1 from HierarchySourceBudgetParametersC1;
this composition does not prove it from a numerical bound or C1 alone.
All material jets/caps remain Ioo-only, with original clocks and fields.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.LiteralSourceCoefficientBudgetC1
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
    {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (hBudgetI : Integrable (LiteralNormSourceSupport.budget r ε μ
      (ClusterVarianceDynamics.exteriorField ε μ u) Ω)
      ((volume : Measure ℝ).restrict (Icc 0 T))) :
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
  have hGraph (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      (t,centers μ i t) ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Plane) := ⟨ht,mem_univ _⟩
  have hMean := SourceMeanCenterC0.transported_source_data ε hT hell hflow htransport h1 hc hμ hu
    hUmax hspeed hsep hΩ (S := fun _ => Icc (0 : ℝ) T ×ˢ univ) (fun _ => hVC) hGraph
  have hb (i : ι) : ContinuousOn (centers μ i) (Icc (0 : ℝ) T) :=
    (hMean.1 i).continuousOn.mono Icc_subset_uIcc
  have hMaterial := SourceExteriorMaterialNormC1.properties (by positivity : 0 < 2*r) hell ε hb hsep
    hVC hGraph hS hG hMaterialTube
  have hBudgetDominates (t : ℝ) : SourceExteriorNormIdentification.materialNorm (2*r) ε (centers μ) V t ≤
      LiteralNormSourceSupport.budget r ε μ V Ω t := by
    obtain ⟨hA,hB,hH⟩ := SourceExteriorNormIdentification.norms_nonneg (2*r) ε (centers μ) V t
    have hW := (PrescribedExteriorTransport.sourceDefect ε μ V
      (SourceMeanCenter.center μ) (deriv (SourceMeanCenter.center μ)) Ω t).coe_nonneg
    dsimp only [LiteralNormSourceSupport.budget,RotationCost.budget]
    linarith only [hA,hH,sq_nonneg (SourceExteriorNormIdentification.hessianNorm (2*r) (centers μ) V t),
      abs_nonneg (deriv Ω t),hW]
  have hBound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i j x,
      x ∈ Metric.closedBall (centers μ j t) (2*r) →
      ‖materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i) (t,x)‖ ≤
          LiteralNormSourceSupport.budget r ε μ V Ω t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    intro i j x hx
    exact ((hMaterial.2.2 t ht).2.2.2.2 i j x hx).trans (hBudgetDominates t)
  exact LiteralSourceCoefficientDataC1.coefficient_certificates hr hT hell ε hflow htransport h1 hc hμ hu
    hUmax hspeed hsep hVC hU hSlice hGC hHC hSpatialTube hS hG hMaterialTube hBudgetI hBound hΩ

end EulerLean.Patch.LiteralSourceCoefficientBudgetC1

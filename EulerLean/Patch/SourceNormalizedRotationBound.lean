import EulerLean.Patch.SourceNormalizedMidpointC1
import EulerLean.Patch.SourceActionRotationC0
import EulerLean.Patch.SourceShapePathRegularity

/-!
# Actual normalized source rotation at every closed query

Frozen source PDF pp.23--24,33--35,(3.11)--(3.12). SAME original tag
transport and a genuine current finite carrier give BOTH weighted first
moments before actual centroid normalization. The genuine source chart
then identifies the literal physical action with A, and the literal
normalized rotation with -1/A, of magnitude at most2. The original
probability divisor is ONE. The query may be an endpoint or have T=0.
No supplied moment, action/rotation identity, time jet, phase continuity,
rotation AC/variation or numerical source budget is assumed. This closed
pointwise leaf prepares the actual instantaneous supremum bound.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNormalizedRotationBound
open Set MeasureTheory ClusterCorrectedTransport SourceNormalizationJetsC1 Vortex
open scoped ENNReal

theorem at_time {T d tin τ s : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : Fin 4 → ℝ → Plane → ℝ} {μ₀ : Fin 4 → Plane → ℝ}
    (htr : ∀ j, Flow.ExactTransportOn T (μ j) (μ₀ j) X)
    (hTop : ∀ j, MemLp (μ₀ j) ⊤ volume)
    (ht : time tin τ s ∈ Icc (0 : ℝ) T) (b : Fin 4 → Plane) (R : Fin 4 → ℝ)
    (hs : ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (b j) (R j) → μ j (time tin τ s) x=0)
    (A U V θ : ℝ) (ξ : Plane) (hA : |A-1| ≤ 1/16) (hU : |U| ≤ 1/16) (hV : |V| ≤ 1/16)
    (hchart : CenteredChart.axesCLM (fun j => centers
      (SourceNormalizationExteriorC1.components tin τ d μ) j s)=
        FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ))) :
    SourceActionRotationC0.action d μ (time tin τ s)=A ∧
      τ*SourceActionRotationC0.rotation τ d μ (time tin τ s)= -A⁻¹ ∧
      |τ*SourceActionRotationC0.rotation τ d μ (time tin τ s)| ≤ 2 := by
  let ν := SourceNormalizationExteriorC1.components tin τ d μ
  have hMom := SourceNormalizedMidpointC1.at_time hd hflow htr hTop ht b R hs
  have hC (j : Fin 4) : centers ν j s=d⁻¹ • centers μ j (time tin τ s) := (hMom.1 j).2.2
  have hhalf (a b : Plane) : (d⁻¹ • a-d⁻¹ • b)/(2 : Plane)=(2*d)⁻¹ • (a-b) := by
    simp only [Complex.real_smul,div_eq_mul_inv]
    push_cast
    simp only [mul_inv_rev]
    ring
  have hEq : Intrinsic.A (CenteredChart.axesCLM (fun j => centers ν j s)).1.1
      (CenteredChart.axesCLM (fun j => centers ν j s)).1.2=
        SourceActionRotationC0.action d μ (time tin τ s) := by
    change Intrinsic.A ((centers ν 0 s-centers ν 1 s)/(2 : Plane))
      ((centers ν 2 s-centers ν 3 s)/(2 : Plane))=_
    simp_rw [hC]
    exact congrArg₂ Intrinsic.A (hhalf _ _) (hhalf _ _)
  have hp : (A,U,V)∈smallSaddleBox := by
    refine ⟨?_,?_,?_⟩ <;> constructor <;>
      linarith [(abs_le.mp hA).1,(abs_le.mp hA).2,(abs_le.mp hU).1,(abs_le.mp hU).2,
        (abs_le.mp hV).1,(abs_le.mp hV).2]
  have hAction : SourceActionRotationC0.action d μ (time tin τ s)=A :=
    hEq.symm.trans (SourceShapePathRegularity.coordinates_eq ((A,U,V),(θ,ξ)) hp hchart).1
  have hApos : 0 < A := by linarith [(abs_le.mp hA).1]
  have hRotation : τ*SourceActionRotationC0.rotation τ d μ (time tin τ s)= -A⁻¹ := by
    rw [SourceActionRotationC0.rotation,hAction]
    field_simp
  refine ⟨hAction,hRotation,?_⟩
  rw [hRotation,abs_neg,abs_of_pos (inv_pos.mpr hApos)]
  exact (inv_le_comm₀ hApos (by norm_num : (0:ℝ)<2)).mpr (by linarith [(abs_le.mp hA).1])

end EulerLean.Patch.SourceNormalizedRotationBound

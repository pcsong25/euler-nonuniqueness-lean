import EulerLean.Patch.HierarchySourceMidpointDynamicsC1
import EulerLean.Patch.SourceProbabilityMoments
import EulerLean.Vortex.CenteredChart

/-!
# Actual normalized midpoint/offset on the original closed clock

Source PDF pp.23,33--34, (3.11),(4.6)--(4.7). SAME original transport
and initial Top give current Top. An honest current finite carrier gives
BOTH physical and normalized weighted first-moment integrability BEFORE
actual centroid identities. Real linearity identifies the literal chart
offset with d-inverse times the physical midpoint, then its actual norm
and square. Probability density divisor remains ONE; no moving reference
translation, circulation division, time jet or midpoint oracle occurs.
The physical query may be an endpoint or belong to a zero-length interval.
-/

noncomputable section
namespace EulerLean.Patch.SourceNormalizedMidpointC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport SourceNormalizationJetsC1
open HierarchySourceMidpointDynamicsC1
open scoped ENNReal

theorem at_time {T d tin τ s : ℝ} (hd : 0 < d)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : Fin 4 → ℝ → Plane → ℝ} {μ₀ : Fin 4 → Plane → ℝ}
    (htr : ∀ j, Flow.ExactTransportOn T (μ j) (μ₀ j) X)
    (hTop : ∀ j, MemLp (μ₀ j) ⊤ volume)
    (ht : time tin τ s ∈ Icc (0 : ℝ) T) (b : Fin 4 → Plane) (R : Fin 4 → ℝ)
    (hs : ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (b j) (R j) → μ j (time tin τ s) x=0) :
    let ν := SourceNormalizationExteriorC1.components tin τ d μ
    let ξ := (Vortex.CenteredChart.axesCLM (fun j => centers ν j s)).2
    (∀ j, Integrable (fun x : Plane => μ j (time tin τ s) x • x) volume ∧
      Integrable (fun y : Plane => ν j s y • y) volume ∧
      centers ν j s=d⁻¹ • centers μ j (time tin τ s)) ∧
      midpoint ν s=d⁻¹ • midpoint μ (time tin τ s) ∧
      ξ=d⁻¹ • midpoint μ (time tin τ s) ∧
      ‖ξ‖=‖midpoint μ (time tin τ s)‖/d ∧
      ‖ξ‖^2=‖midpoint μ (time tin τ s)‖^2/d^2 := by
  dsimp only
  let ν := SourceNormalizationExteriorC1.components tin τ d μ
  have hMoments (j : Fin 4) :
      Integrable (fun x : Plane => μ j (time tin τ s) x • x) volume ∧
      Integrable (fun y : Plane => ν j s y • y) volume ∧
      centers ν j s=d⁻¹ • centers μ j (time tin τ s) := by
    have hh := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j) (hTop j) _ ht).1
    exact SourceProbabilityMoments.centroid hd hh (hs j)
  have hMid : midpoint ν s=d⁻¹ • midpoint μ (time tin τ s) := by
    simp only [HierarchySourceMidpointDynamicsC1.midpoint,(hMoments _).2.2,
      smul_add,smul_sub,smul_smul,mul_comm]
  have hOffset : (Vortex.CenteredChart.axesCLM (fun j => centers ν j s)).2=midpoint ν s :=
    (midpoint_eq_offset ν s).symm
  have hNorm : ‖(Vortex.CenteredChart.axesCLM (fun j => centers ν j s)).2‖=
      ‖midpoint μ (time tin τ s)‖/d := by
    rw [hOffset,hMid,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,div_eq_mul_inv,mul_comm]
  refine ⟨hMoments,hMid,hOffset.trans hMid,hNorm,?_⟩
  rw [hNorm,div_pow]

end EulerLean.Patch.SourceNormalizedMidpointC1

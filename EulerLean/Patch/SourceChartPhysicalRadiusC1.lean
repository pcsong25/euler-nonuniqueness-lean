import EulerLean.Patch.SourceProbabilityMoments
import EulerLean.Vortex.OffsetErrors

/-!
# Physical source-chart radius from actual normalized density moments

Source PDF pp.11--12,34, box(2.5) and normalization(3.11). At ONE query,
actual current Top and finite AE carriers give BOTH genuine weighted
first integrabilities BEFORE the actual normalized-centroid identity.
The SAME actual source-chart axes identify every normalized point minus
its arithmetic mean with the reconstructed centered configuration.
The original small-box geometry gives radius two, and true four-center
linearity then gives physical radius2d about the actual arithmetic mean.

The probability dilation divisor is ONE and no moving translation is
introduced. No trajectory, phase continuity/jet, Euler/centroid ODE,
variance, desired radius, concentration or nonexit is assumed. The C1
suffix locates this static consumer in the actual C1 source chain.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceChartPhysicalRadiusC1
open Set Filter MeasureTheory Euler CanonicalSpatialRescaling CorrectedEnergyStatic Vortex
open scoped ENNReal

theorem bound_at {d : ℝ} (hd : 0 < d) (μ : Fin 4 → Plane → ℝ)
    (hTop : ∀ j, MemLp (μ j) ⊤ volume) (b : Fin 4 → Plane) (R : Fin 4 → ℝ)
    (hCarrier : ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (b j) (R j) → μ j x = 0)
    {A U V θ : ℝ} {ξ : Plane}
    (hA : |A-1| ≤ 1/16) (hU : |U| ≤ 1/16) (hV : |V| ≤ 1/16) (hξ : ‖ξ‖ ≤ 1/16)
    (hChart : CenteredChart.axesCLM (fun j => center (density d 1 (μ j))) =
      FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ))) :
    (∀ j, Integrable (fun x : Plane => μ j x • x) volume ∧
      Integrable (fun y : Plane => density d 1 (μ j) y • y) volume ∧
      center (density d 1 (μ j)) = d⁻¹ • center (μ j)) ∧
    ∀ j, ‖center (μ j)-Vortex.centroid (center (μ 0)) (center (μ 1))
      (center (μ 2)) (center (μ 3))‖ ≤ 2*d := by
  have hMom (j : Fin 4) := SourceProbabilityMoments.centroid hd (hTop j) (hCarrier j)
  let y : Fin 4 → Plane := fun j => center (density d 1 (μ j))
  have hRec := OffsetErrors.configuration_reconstruction y
  have hCentered (j : Fin 4) :
      y j-Vortex.centroid (y 0) (y 1) (y 2) (y 3) =
        CenteredGeometry.configuration A U V θ ξ j := by
    have hj := congrFun hRec j
    rw [hChart] at hj
    change Vortex.centroid (y 0) (y 1) (y 2) (y 3)+
      CenteredGeometry.configuration A U V θ ξ j = y j at hj
    exact sub_eq_iff_eq_add.mpr (hj.symm.trans (add_comm _ _))
  have hNorm (j : Fin 4) : ‖y j-Vortex.centroid (y 0) (y 1) (y 2) (y 3)‖ ≤ 2 := by
    rw [hCentered]
    exact (CenteredGeometry.source_box_geometry A U V θ ξ hA hU hV hξ).2.1 j
  have hPhys (j : Fin 4) : center (μ j) = d • y j := by
    dsimp only [y]
    rw [(hMom j).2.2,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hMean : Vortex.centroid (center (μ 0)) (center (μ 1)) (center (μ 2)) (center (μ 3)) =
      d • Vortex.centroid (y 0) (y 1) (y 2) (y 3) := by
    simp only [hPhys,Vortex.centroid,←smul_add,smul_div_assoc]
  refine ⟨hMom,?_⟩
  intro j
  rw [hPhys,hMean,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
  exact (mul_le_mul_of_nonneg_left (hNorm j) hd.le).trans_eq (mul_comm d 2)

end EulerLean.Patch.SourceChartPhysicalRadiusC1

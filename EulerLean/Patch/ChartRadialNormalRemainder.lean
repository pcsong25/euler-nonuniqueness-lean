import EulerLean.Patch.RadialNormalRemainderReality
import EulerLean.Patch.RadialNormalRemainderDifference
import EulerLean.Patch.WienerChartTame

/-!
# The actual normal remainder composed with the SAME selected radial chart

Source PDF pp.82/84, the radial low-mode reduction in (7.14)--(7.16).
The coefficient input is the actual weighted realization of v. The graph
is EXACTLY WienerRadialChart.shapeCoefficients, with its already chosen
low-mode correction. No second chart is selected at a higher order.

Genuine second-order input summability gives genuine graph and nonlinear
output summability. The graph has first-order norm <=9/8*||v|| and
second-order norm <=5/4*rawE2. The SAME chart differences give <=3/2*||v - w||
and <=rawD2+8*(||v||+||w||)*||v - w||. Their actual product inequalities
transfer the full normal bound to 128*|epsilon|*A^2*||v||*rawE2 and BOTH
tame difference terms to 1536*|epsilon|*A^2*(S1*rawD2+S2*||v - w||).
Only ||v||,||w||<=1 / 16 are small; higher norms need only be finite.

Actual real-input preservation and the literal fixed-graph physical
remainder value are proved for these SAME coefficients. The bounds hold
before high-mode projection, so no projection estimate is assumed.
Area inverse/chart, contour existence and time evolution remain separate.
-/

noncomputable section
namespace EulerLean.Patch.ChartRadialNormalRemainder
open WeightedWienerSpace WienerLowChartStability WienerRadialChart WienerLogDifference CircularMultiplier
open WienerNormalRemainder
local notation "E" => Space ℤ

def inputCoefficients (ρ : ℝ) (v : E) : ℤ → ℂ := WeightedWienerSpace.coefficients (weight ρ 1) v

def coefficients {ρ : ℝ} (hρ : 0 ≤ ρ) (ε : ℝ) (v : E) : ℤ → ℂ :=
  RadialNormalRemainder.coefficients ε (shapeCoefficients hρ v)

theorem shape_first_order {ρ : ℝ} (hρ : 0 ≤ ρ) (v : E) (hv : ‖v‖ ≤ 1 / 16) :
    Summable (fun m => weight ρ 1 m * ‖shapeCoefficients hρ v m‖) ∧
      wienerNorm ρ 1 (shapeCoefficients hρ v) ≤ (9/8:ℝ)*‖v‖ ∧
      wienerNorm ρ 1 (shapeCoefficients hρ v) ≤ 1 / 2 := by
  have hs := summable_coefficients (weight_pos ρ 1) (v+chart hρ 1 v)
  have he : wienerNorm ρ 1 (shapeCoefficients hρ v) = ‖v+chart hρ 1 v‖ :=
    (norm_eq_wienerNorm ρ 1 _).symm
  have hC := (chart_spec hρ 1 v hv).1
  have hAdd := _root_.norm_add_le v (chart hρ 1 v)
  have hSq := mul_le_mul_of_nonneg_right hv (norm_nonneg v)
  have hb : wienerNorm ρ 1 (shapeCoefficients hρ v) ≤ (9/8:ℝ)*‖v‖ := by
    rw [he]
    nlinarith only [hC,hAdd,hSq]
  exact ⟨hs,hb,hb.trans (by nlinarith only [hv])⟩

theorem norm_le_second_order (ρ : ℝ) (v : E)
    (hv : Summable (fun m => weight ρ 2 m * ‖inputCoefficients ρ v m‖)) :
    ‖v‖ ≤ wienerNorm ρ 2 (inputCoefficients ρ v) := by
  rw [norm_eq_wienerNorm ρ 1 v]
  exact (summable_lower (k := 1) hv).2

theorem shape_second_order {ρ : ℝ} (hρ : 0 ≤ ρ) (v : E) (hv : ‖v‖ ≤ 1 / 16)
    (h2 : Summable (fun m => weight ρ 2 m * ‖inputCoefficients ρ v m‖)) :
    Summable (fun m => weight ρ 2 m * ‖shapeCoefficients hρ v m‖) ∧
      wienerNorm ρ 2 (shapeCoefficients hρ v) ≤ (5/4:ℝ)*wienerNorm ρ 2 (inputCoefficients ρ v) := by
  have h := WienerChartTame.shape_second_order hρ v hv h2
  have hN := norm_le_second_order ρ v h2
  have hSq := mul_le_mul_of_nonneg_right hv (norm_nonneg v)
  refine ⟨h.1,?_⟩
  have hb : wienerNorm ρ 2 (shapeCoefficients hρ v) ≤ wienerNorm ρ 2 (inputCoefficients ρ v)+4*‖v‖^2 := h.2
  nlinarith only [hb,hN,hSq]

theorem shape_difference_first_order {ρ : ℝ} (hρ : 0 ≤ ρ) (v w : E)
    (hv : ‖v‖ ≤ 1 / 16) (hw : ‖w‖ ≤ 1 / 16) :
    Summable (fun m => weight ρ 1 m * ‖(shapeCoefficients hρ v-shapeCoefficients hρ w) m‖) ∧
      wienerNorm ρ 1 (shapeCoefficients hρ v-shapeCoefficients hρ w) ≤ (3/2:ℝ)*‖v - w‖ := by
  have hs := weighted_sub (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _
    (shape_first_order hρ v hv).1 (shape_first_order hρ w hw).1
  have he : wienerNorm ρ 1 (shapeCoefficients hρ v-shapeCoefficients hρ w) =
      ‖(v+chart hρ 1 v)-(w+chart hρ 1 w)‖ := by
    rw [shapeCoefficients,shapeCoefficients,← WienerLogDifference.coefficients_sub,← norm_eq_wienerNorm]
  have hvec : (v+chart hρ 1 v)-(w+chart hρ 1 w) = (v - w)+(chart hρ 1 v-chart hρ 1 w) := by abel
  have hC := chart_tame hρ 1 v w hv hw
  have hAdd := _root_.norm_add_le (v - w) (chart hρ 1 v-chart hρ 1 w)
  have hSmall : ‖v‖+‖w‖ ≤ 1/8 := by linarith only [hv,hw]
  have hm := mul_le_mul_of_nonneg_right hSmall (norm_nonneg (v - w))
  refine ⟨hs,?_⟩
  rw [he,hvec]
  nlinarith only [hC,hAdd,hm]

theorem shape_difference_second_order {ρ : ℝ} (hρ : 0 ≤ ρ) (v w : E)
    (hv : ‖v‖ ≤ 1 / 16) (hw : ‖w‖ ≤ 1 / 16)
    (hv2 : Summable (fun m => weight ρ 2 m * ‖inputCoefficients ρ v m‖))
    (hw2 : Summable (fun m => weight ρ 2 m * ‖inputCoefficients ρ w m‖)) :
    Summable (fun m => weight ρ 2 m * ‖(shapeCoefficients hρ v-shapeCoefficients hρ w) m‖) ∧
      wienerNorm ρ 2 (shapeCoefficients hρ v-shapeCoefficients hρ w) ≤
        wienerNorm ρ 2 (inputCoefficients ρ (v - w))+8*(‖v‖+‖w‖)*‖v - w‖ := by
  have hd := weighted_sub (weight ρ 2) (fun m => (weight_pos ρ 2 m).le) _ _ hv2 hw2
  have he : inputCoefficients ρ (v - w) = inputCoefficients ρ v-inputCoefficients ρ w :=
    WienerLogDifference.coefficients_sub _ _ _
  rw [← he] at hd
  exact WienerChartTame.shape_difference_second_order hρ v w hv hw hd


theorem tame_numeric {S R D Z : ℝ} (hS : 0 ≤ S) (_hR : 0 ≤ R) (hD : 0 ≤ D) (hZ : 0 ≤ Z)
    (hSR : S ≤ R) (hs : S ≤ 1/8) :
    ((9/8:ℝ)*S)*(Z+8*S*D)+((5/4:ℝ)*R)*((3/2:ℝ)*D) ≤ 3*(S*Z+R*D) := by
  have hSq := (mul_le_mul_of_nonneg_right hs hS).trans
    (mul_le_mul_of_nonneg_left hSR (by norm_num : (0:ℝ) ≤ 1/8))
  nlinarith only [mul_le_mul_of_nonneg_right hSq hD,mul_nonneg hS hZ]

theorem weighted_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (ε : ℝ) (v : E) (hv : ‖v‖ ≤ 1 / 16)
    (hv2 : Summable (fun m => weight ρ 2 m * ‖inputCoefficients ρ v m‖)) :
    Summable (fun m => weight ρ 1 m * ‖coefficients hρ ε v m‖) ∧
      wienerNorm ρ 1 (coefficients hρ ε v) ≤
        128* |ε| *RadialNormalRemainder.phase ρ^2*‖v‖*wienerNorm ρ 2 (inputCoefficients ρ v) := by
  have hS1 := shape_first_order hρ v hv
  have hS2 := shape_second_order hρ v hv hv2
  have h := RadialNormalRemainder.weighted_bound hρ hS2.1 hS1.2.2 ε
  have hN := RegularLogRemainderDifference.wienerNorm_nonneg
  have hprod := mul_le_mul hS1.2.1 hS2.2 (hN ρ 2 _) (by positivity : 0 ≤ (9/8:ℝ)*‖v‖)
  have hscaled := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 64* |ε| *RadialNormalRemainder.phase ρ^2)
  have hpos := mul_nonneg (abs_nonneg ε) (mul_nonneg (sq_nonneg (RadialNormalRemainder.phase ρ))
    (mul_nonneg (norm_nonneg v) (hN ρ 2 (inputCoefficients ρ v))))
  have hb : wienerNorm ρ 1 (coefficients hρ ε v) ≤
      64* |ε| *RadialNormalRemainder.phase ρ^2*wienerNorm ρ 1 (shapeCoefficients hρ v)*wienerNorm ρ 2 (shapeCoefficients hρ v) := h.2
  refine ⟨h.1,?_⟩
  nlinarith only [hb,hscaled,hpos]

theorem weighted_difference {ρ : ℝ} (hρ : 0 ≤ ρ) (ε : ℝ) (v w : E)
    (hv : ‖v‖ ≤ 1 / 16) (hw : ‖w‖ ≤ 1 / 16)
    (hv2 : Summable (fun m => weight ρ 2 m * ‖inputCoefficients ρ v m‖))
    (hw2 : Summable (fun m => weight ρ 2 m * ‖inputCoefficients ρ w m‖)) :
    Summable (fun m => weight ρ 1 m * ‖(coefficients hρ ε v-coefficients hρ ε w) m‖) ∧
      wienerNorm ρ 1 (coefficients hρ ε v-coefficients hρ ε w) ≤
        1536* |ε| *RadialNormalRemainder.phase ρ^2*
          ((‖v‖+‖w‖)*wienerNorm ρ 2 (inputCoefficients ρ (v - w))+
            (wienerNorm ρ 2 (inputCoefficients ρ v)+wienerNorm ρ 2 (inputCoefficients ρ w))*‖v - w‖) := by
  have hV1 := shape_first_order hρ v hv
  have hW1 := shape_first_order hρ w hw
  have hV2 := shape_second_order hρ v hv hv2
  have hW2 := shape_second_order hρ w hw hw2
  have hD1 := shape_difference_first_order hρ v w hv hw
  have hD2 := shape_difference_second_order hρ v w hv hw hv2 hw2
  have h := RadialNormalRemainderDifference.weighted_difference hρ hV2.1 hW2.1 hV1.2.2 hW1.2.2 ε
  have hN := RegularLogRemainderDifference.wienerNorm_nonneg
  have hS1 : wienerNorm ρ 1 (shapeCoefficients hρ v)+wienerNorm ρ 1 (shapeCoefficients hρ w) ≤
      (9/8:ℝ)*(‖v‖+‖w‖) := (add_le_add hV1.2.1 hW1.2.1).trans_eq (by ring)
  have hS2 : wienerNorm ρ 2 (shapeCoefficients hρ v)+wienerNorm ρ 2 (shapeCoefficients hρ w) ≤
      (5/4:ℝ)*(wienerNorm ρ 2 (inputCoefficients ρ v)+wienerNorm ρ 2 (inputCoefficients ρ w)) :=
    (add_le_add hV2.2 hW2.2).trans_eq (by ring)
  have hP1 := mul_le_mul hS1 hD2.2 (hN ρ 2 _) (by positivity : 0 ≤ (9/8:ℝ)*(‖v‖+‖w‖))
  have hP2 := mul_le_mul hS2 hD1.2 (hN ρ 1 _) (mul_nonneg (by norm_num : (0:ℝ) ≤ 5/4)
    (add_nonneg (hN ρ 2 (inputCoefficients ρ v)) (hN ρ 2 (inputCoefficients ρ w))))
  have hn := tame_numeric (add_nonneg (norm_nonneg v) (norm_nonneg w))
    (add_nonneg (hN ρ 2 (inputCoefficients ρ v)) (hN ρ 2 (inputCoefficients ρ w)))
    (norm_nonneg (v - w)) (hN ρ 2 (inputCoefficients ρ (v - w)))
    (add_le_add (norm_le_second_order ρ v hv2) (norm_le_second_order ρ w hw2))
    (by linarith only [hv,hw])
  have harg := (add_le_add hP1 hP2).trans hn
  have hscaled := mul_le_mul_of_nonneg_left harg (by positivity : 0 ≤ 512* |ε| *RadialNormalRemainder.phase ρ^2)
  refine ⟨h.1,?_⟩
  exact (h.2.trans hscaled).trans_eq (by ring)

theorem coefficients_reality {ρ : ℝ} (hρ : 0 ≤ ρ) (ε : ℝ) (v : E)
    (hv : ‖v‖ ≤ 1 / 16) (hv2 : Summable (fun m => weight ρ 2 m * ‖inputCoefficients ρ v m‖))
    (hr : WienerReality.reality v = v) (m : ℤ) :
    coefficients hρ ε v (-m) = star (coefficients hρ ε v m) := by
  exact RadialNormalRemainderReality.coefficients_reality hρ (shape_second_order hρ v hv hv2).1
    (shape_first_order hρ v hv).2.2 (WienerRadialChart.coefficients_real hρ v hv hr) ε m

theorem actual_value {ρ : ℝ} (hρ : 0 ≤ ρ) (ε : ℝ) (v : E)
    (hv : ‖v‖ ≤ 1 / 16) (hv2 : Summable (fun m => weight ρ 2 m * ‖inputCoefficients ρ v m‖))
    (hr : WienerReality.reality v = v) (θ : ℝ) :
    FourierAngularDerivative.angular (coefficients hρ ε v) θ =
      ((RadialSelfNormalExpansion.remainder ε (shapeCoefficients hρ v) θ : ℝ):ℂ) := by
  exact RadialNormalRemainderValue.actual_remainder hρ (shape_second_order hρ v hv hv2).1
    (shape_first_order hρ v hv).2.2 (WienerRadialChart.coefficients_real hρ v hv hr) ε θ

end EulerLean.Patch.ChartRadialNormalRemainder

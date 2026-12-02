import EulerLean.Vortex.SaddleCoordinates
import EulerLean.Vortex.CenteredChart

/-!
# Proposition2.1: exact saddle equations

Source: Proposition2.1, PDF pp.12–13, arXiv:2610.40553v1.
`proposition_2_1` collects the full stated saddle conclusions, for the actual
centrally symmetric isolated ODE, using the genuine labeled local chart.
The scalar coefficient is a function of (A,U,V), with the paper's coordinate
order changed only by a fixed permutation. The reference orientation conclusion
uses this chart's θ and only A=1,U=V=0, not an assumed polar reference identity.

The centered open chart, geometry and uniform derivative estimates preceding
the proposition are separately proved in LocalChart, CenteredGeometry and
CenteredChart. The outgoing/global/PDE claims are not part of this proposition.
-/

noncomputable section

namespace EulerLean.Vortex

/-- All stated conclusions of source Proposition2.1; this is a transparent
proposition package, and the theorem below constructs its proof. -/
def Proposition21Conclusion : Prop :=
  (∀ (z w : ℝ → Plane) (t θ₀ : ℝ),
    HasDerivAt z (positiveVelocity (z t) (w t)) t →
    HasDerivAt w (negativeVelocity (z t) (w t)) t →
    (((z t, w t), (0 : Plane))) ∈ LocalChart.physicalDomain θ₀ →
    let a := coordinateRate (Intrinsic.A (z t) (w t), ActualSaddle.U (z t) (w t),
      ActualSaddle.V (z t) (w t))
    HasDerivAt (fun s => Intrinsic.A (z s) (w s)) 0 t ∧
      HasDerivAt (fun s => ActualSaddle.E (z s) (w s)) 0 t ∧
      HasDerivAt (fun s => ActualSaddle.U (z s) (w s)) (a * ActualSaddle.U (z t) (w t)) t ∧
      HasDerivAt (fun s => ActualSaddle.V (z s) (w s)) (-a * ActualSaddle.V (z t) (w t)) t) ∧
  (∀ z w : Plane, 0 < Intrinsic.A z w → 0 < Intrinsic.R z w →
    ActualSaddle.U z w * ActualSaddle.V z w = ActualSaddle.E z w / Intrinsic.A z w - 2) ∧
  (∀ A U V : ℝ, |A - 1| ≤ 1 / 16 → |U| ≤ 1 / 16 → |V| ≤ 1 / 16 →
    ContDiffAt ℝ (⊤ : ℕ∞) coordinateRate (A, U, V) ∧ 0 < coordinateRate (A, U, V)) ∧
  (∀ A : ℝ, 0 < A → coordinateRate (A, 0, 0) = 2 * Real.sqrt 2 / A) ∧
  (∀ (z w : ℝ → Plane) (t θ₀ : ℝ),
    HasDerivAt z (positiveVelocity (z t) (w t)) t →
    HasDerivAt w (negativeVelocity (z t) (w t)) t →
    (((z t, w t), (0 : Plane))) ∈ LocalChart.physicalDomain θ₀ →
    Intrinsic.A (z t) (w t) = 1 → ActualSaddle.U (z t) (w t) = 0 →
    ActualSaddle.V (z t) (w t) = 0 →
      HasDerivAt (fun s => ForwardChart.meanAngle θ₀ (z s) (w s)) (-1) t)

/-- The actual point-vortex field proves the entire source Proposition2.1. -/
theorem proposition_2_1 : Proposition21Conclusion := by
  refine ⟨?_, ActualSaddle.U_mul_V, coordinateRate_smallChart_smooth_pos,
    coordinateRate_reference, ?_⟩
  · intro z w t θ₀ hz hw hq
    exact actual_saddle_coordinate_equations hz hw hq
  · intro z w t θ₀ hz hw hq hA hU hV
    exact ForwardChart.hasDerivAt_meanAngle_of_unit_coordinates hz hw hq hA hU hV

end EulerLean.Vortex

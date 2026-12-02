import EulerLean.Vortex.LocalChart
import EulerLean.Vortex.Orientation

/-!
# The actual saddle coefficient as a function of the source coordinates

Source: Proposition2.1, equations(2.6), PDF pp.12–13. The scalar coefficient
below is expressed in (A,U,V), using the proved inverse chart. Its identification
with the coefficient derived from the actual complex point-vortex ODE is proved,
not assumed. All angle branches are those of the genuine local chart.
-/

noncomputable section

namespace EulerLean.Vortex

open Set

/-- Source a(U,V,A), with the fixed coordinate order (A,U,V). -/
def coordinateRate (p : ℝ × ℝ × ℝ) : ℝ :=
  let r := inverseSaddleShape p
  saddleRate r.1 r.2.1 r.2.2

/-- The actual complex-field coefficient agrees with a function of A,U,V alone. -/
theorem actual_rate_eq_coordinateRate (θ₀ : ℝ) (q : FullChartSmooth.AxesOffset)
    (hq : q ∈ LocalChart.physicalDomain θ₀) :
    ActualSaddle.rate q.1.1 q.1.2 =
      coordinateRate (Intrinsic.A q.1.1 q.1.2, ActualSaddle.U q.1.1 q.1.2,
        ActualSaddle.V q.1.1 q.1.2) := by
  obtain ⟨hz, hw⟩ := LocalChart.physical_nonzero θ₀ q hq
  have hR := Intrinsic.R_pos hz hw
  have hφ := LocalChart.relativeAngle_mem_Ioo θ₀ q hq
  have hrel := LocalChart.lifted_phase_relations θ₀ q hq.1 hR
  have hu := ActualSaddle.U_eq_shapeU q.1.1 q.1.2 _ hq.1 hR hrel.1
  have hv := ActualSaddle.V_eq_shapeV q.1.1 q.1.2 _ hq.1 hR hrel.1
  have hcf : q.1.1 - q.1.2 ≠ 0 ∧ q.1.1 + q.1.2 ≠ 0 := by
    constructor
    · intro h
      have hz_eq : q.1.1 = q.1.2 := sub_eq_zero.mp h
      have hA := hq.1
      simp only [hz_eq, Intrinsic.A, sub_self] at hA
      exact (lt_irrefl 0) hA
    · intro h
      have hz_eq : q.1.1 = -q.1.2 := eq_neg_of_add_eq_zero_left h
      have hA := hq.1
      simp only [hz_eq, Intrinsic.A, Complex.normSq_neg, sub_self] at hA
      exact (lt_irrefl 0) hA
  rw [ActualSaddle.rate_eq_saddleRate _ _ _ hR hcf.1 hcf.2 hrel.2]
  unfold coordinateRate
  rw [hu, hv, LocalChart.inverseSaddleShape_shapeCoordinates _ _ _ hq.1 hR hφ]

/-- Smoothness and strict positivity hold on the original source shape box. -/
theorem coordinateRate_smallChart_smooth_pos (A U V : ℝ) (hA : |A - 1| ≤ 1 / 16)
    (hU : |U| ≤ 1 / 16) (hV : |V| ≤ 1 / 16) :
    ContDiffAt ℝ (⊤ : ℕ∞) coordinateRate (A, U, V) ∧ 0 < coordinateRate (A, U, V) := by
  unfold coordinateRate inverseSaddleShape
  exact saddleRate_smallChart_smooth_pos A U V hA hU hV

/-- The reference coefficient is exactly 2√2/A, not merely comparable to it. -/
theorem coordinateRate_reference (A : ℝ) (hA : 0 < A) :
    coordinateRate (A, 0, 0) = 2 * Real.sqrt 2 / A := by
  have hs := LocalChart.inverseSaddleShape_shapeCoordinates A A (Real.pi / 2) hA hA
    (by constructor <;> linarith [Real.pi_pos])
  simp only [shapeU_reference, shapeV_reference] at hs
  unfold coordinateRate
  rw [hs]
  exact saddleRate_reference A hA

/-- The source coordinate-only saddle equations follow from the actual ODE. -/
theorem actual_saddle_coordinate_equations {z w : ℝ → Plane} {t θ₀ : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hq : (((z t, w t), (0 : Plane))) ∈ LocalChart.physicalDomain θ₀) :
    let a := coordinateRate (Intrinsic.A (z t) (w t), ActualSaddle.U (z t) (w t),
      ActualSaddle.V (z t) (w t))
    HasDerivAt (fun s => Intrinsic.A (z s) (w s)) 0 t ∧
      HasDerivAt (fun s => ActualSaddle.E (z s) (w s)) 0 t ∧
      HasDerivAt (fun s => ActualSaddle.U (z s) (w s)) (a * ActualSaddle.U (z t) (w t)) t ∧
      HasDerivAt (fun s => ActualSaddle.V (z s) (w s)) (-a * ActualSaddle.V (z t) (w t)) t := by
  obtain ⟨hz0, hw0⟩ := LocalChart.physical_nonzero θ₀ _ hq
  have hA := hq.1
  have hm : z t - w t ≠ 0 := by
    intro h
    simp only [Intrinsic.A, sub_eq_zero.mp h, sub_self] at hA
    exact (lt_irrefl 0) hA
  have hp : z t + w t ≠ 0 := by
    intro h
    rw [Intrinsic.A, eq_neg_of_add_eq_zero_left h, Complex.normSq_neg, sub_self] at hA
    exact (lt_irrefl 0) hA
  have h := ActualSaddle.actual_saddle_equations hz hw hz0 hw0 hm hp hA
  rwa [actual_rate_eq_coordinateRate θ₀ _ hq] at h

/-- The fixed-phase local angle used by the actual chart has angular velocity Im(z′/z). -/
theorem ForwardChart.hasDerivAt_normalizedAngle {z : ℝ → Plane} {z' : Plane} {t α : ℝ}
    (hz : HasDerivAt z z' t)
    (hslit : Reconstruction.phase (-α) * z t ∈ Complex.slitPlane) :
    HasDerivAt (fun s => ForwardChart.normalizedAngle α (z s)) (z' / z t).im t := by
  have hlog := (hz.const_mul (Reconstruction.phase (-α))).clog_real hslit
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
  apply (him.const_add α).congr_deriv
  simp only [Complex.imCLM_apply]
  congr 1
  have hp : Reconstruction.phase (-α) ≠ 0 := by
    unfold Reconstruction.phase
    exact Complex.exp_ne_zero _
  exact mul_div_mul_left z' (z t) hp

/-- The θ coordinate of the actual chart obeys the true mean angular equation. -/
theorem ForwardChart.hasDerivAt_meanAngle {z w : ℝ → Plane} {t θ₀ : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hq : (((z t, w t), (0 : Plane))) ∈ LocalChart.physicalDomain θ₀) :
    HasDerivAt (fun s => ForwardChart.meanAngle θ₀ (z s) (w s))
      (-Intrinsic.A (z t) (w t) / Intrinsic.R (z t) (w t) ^ 2 -
        2 * Intrinsic.A (z t) (w t) * Intrinsic.B (z t) (w t) ^ 2 /
          (Intrinsic.R (z t) (w t) ^ 2 * Intrinsic.Delta (z t) (w t))) t := by
  have hdomain := LocalChart.physical_subset_forwardDomain θ₀ hq
  obtain ⟨hz0, hw0⟩ := LocalChart.physical_nonzero θ₀ _ hq
  have hA := hq.1
  have hm : z t - w t ≠ 0 := by
    intro h
    simp only [Intrinsic.A, sub_eq_zero.mp h, sub_self] at hA
    exact (lt_irrefl 0) hA
  have hp : z t + w t ≠ 0 := by
    intro h
    rw [Intrinsic.A, eq_neg_of_add_eq_zero_left h, Complex.normSq_neg, sub_self] at hA
    exact (lt_irrefl 0) hA
  have hα := ForwardChart.hasDerivAt_normalizedAngle hz hdomain.2.1
  have hβ := ForwardChart.hasDerivAt_normalizedAngle hw hdomain.2.2
  exact ((hα.add hβ).div_const 2).congr_deriv
    (Orientation.mean_angular_velocity_eq hz0 hw0 hm hp)

/-- At the reference shape, the θ of this very chart has derivative exactly −1. -/
theorem ForwardChart.hasDerivAt_meanAngle_unit_reference {z w : ℝ → Plane} {t θ₀ θ : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hq : (((z t, w t), (0 : Plane))) ∈ LocalChart.physicalDomain θ₀)
    (hzin : z t = Reconstruction.positive 1 1 (Real.pi / 2) θ)
    (hwin : w t = Reconstruction.negative 1 1 (Real.pi / 2) θ) :
    HasDerivAt (fun s => ForwardChart.meanAngle θ₀ (z s) (w s)) (-1) t := by
  apply (ForwardChart.hasDerivAt_meanAngle hz hw hq).congr_deriv
  rw [hzin, hwin]
  have hcf := Reconstruction.reconstruction_collision_free 1 1 (Real.pi / 2) θ
    (by norm_num) (by norm_num)
  exact (Orientation.mean_angular_velocity_eq hcf.1 hcf.2.1 hcf.2.2.1 hcf.2.2.2).symm.trans
    (Orientation.mean_angular_velocity_unit_reference θ)

/-- Unit reference shape coordinates reconstruct the actual labeled axes. -/
theorem actual_axes_reference_of_coordinates (θ₀ : ℝ) (q : FullChartSmooth.AxesOffset)
    (hq : q ∈ LocalChart.physicalDomain θ₀)
    (hA : Intrinsic.A q.1.1 q.1.2 = 1)
    (hU : ActualSaddle.U q.1.1 q.1.2 = 0) (hV : ActualSaddle.V q.1.1 q.1.2 = 0) :
    q.1 = (Reconstruction.positive 1 1 (Real.pi / 2) (ForwardChart.meanAngle θ₀ q.1.1 q.1.2),
      Reconstruction.negative 1 1 (Real.pi / 2) (ForwardChart.meanAngle θ₀ q.1.1 q.1.2)) := by
  have hi := congrArg Prod.fst (LocalChart.inverseTuple_forward θ₀ q hq)
  change Reconstruction.fromSaddle (Intrinsic.A q.1.1 q.1.2)
    (ActualSaddle.U q.1.1 q.1.2) (ActualSaddle.V q.1.1 q.1.2)
    (ForwardChart.meanAngle θ₀ q.1.1 q.1.2) = q.1 at hi
  rw [hA, hU, hV] at hi
  have hr := LocalChart.fromSaddle_shape_inverse 1 1 (Real.pi / 2)
    (ForwardChart.meanAngle θ₀ q.1.1 q.1.2) (by norm_num) (by norm_num)
    (by constructor <;> linarith [Real.pi_pos])
  simp only [shapeU_reference, shapeV_reference] at hr
  exact hi.symm.trans hr

/-- The exact reference θ′ statement with only the source coordinate conditions. -/
theorem ForwardChart.hasDerivAt_meanAngle_of_unit_coordinates {z w : ℝ → Plane} {t θ₀ : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t)
    (hq : (((z t, w t), (0 : Plane))) ∈ LocalChart.physicalDomain θ₀)
    (hA : Intrinsic.A (z t) (w t) = 1)
    (hU : ActualSaddle.U (z t) (w t) = 0) (hV : ActualSaddle.V (z t) (w t) = 0) :
    HasDerivAt (fun s => ForwardChart.meanAngle θ₀ (z s) (w s)) (-1) t := by
  have hr := actual_axes_reference_of_coordinates θ₀ _ hq hA hU hV
  exact ForwardChart.hasDerivAt_meanAngle_unit_reference hz hw hq
    (congrArg Prod.fst hr) (congrArg Prod.snd hr)

end EulerLean.Vortex

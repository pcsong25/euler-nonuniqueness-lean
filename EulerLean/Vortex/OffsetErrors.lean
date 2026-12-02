import EulerLean.Vortex.ConfigurationField
import EulerLean.Vortex.CenteredChart
import EulerLean.Vortex.SaddleCoordinates
import EulerLean.Foundation.KernelCancellation

/-!
# Actual internal midpoint-offset errors

Source: Lemma 2.3, PDF pp.16–17. The offset is the dimensionless ξ=χ/d.
The actual four-label field gives even axis equations. Exact second kernel
differences give quadratic axis errors, while the centroid uses first differences.
The unweighted centroid is allowed to move.
-/

noncomputable section

namespace EulerLean.Vortex.OffsetErrors

open ConfigurationField CenteredGeometry FullChartSmooth Set

def positiveAxisVelocity (ξ z w : Plane) : Plane :=
  (field (points ξ z w) 0 - field (points ξ z w) 1) / 2

def negativeAxisVelocity (ξ z w : Plane) : Plane :=
  (field (points ξ z w) 2 - field (points ξ z w) 3) / 2

def centroidVelocity (ξ z w : Plane) : Plane :=
  centroid (field (points ξ z w) 0) (field (points ξ z w) 1)
    (field (points ξ z w) 2) (field (points ξ z w) 3)

def kernelEvenError (v ξ : Plane) : Plane :=
  (kernel (v + ξ) + kernel (v - ξ)) / 2 - kernel v

theorem field_points_zero (ξ z w : Plane) :
    field (points ξ z w) 0 = kernel (2 * z) - kernel (z - w + ξ) - kernel (z + w + ξ) := by
  rw [field_zero]
  change kernel ((ξ / 2 + z) - (ξ / 2 - z)) -
    kernel ((ξ / 2 + z) - (-ξ / 2 + w)) - kernel ((ξ / 2 + z) - (-ξ / 2 - w)) = _
  rw [show (ξ / 2 + z) - (ξ / 2 - z) = 2 * z by ring,
    show (ξ / 2 + z) - (-ξ / 2 + w) = z - w + ξ by ring,
    show (ξ / 2 + z) - (-ξ / 2 - w) = z + w + ξ by ring]

theorem field_points_one (ξ z w : Plane) :
    field (points ξ z w) 1 = -kernel (2 * z) + kernel (z + w - ξ) + kernel (z - w - ξ) := by
  rw [field_one]
  change kernel ((ξ / 2 - z) - (ξ / 2 + z)) -
    kernel ((ξ / 2 - z) - (-ξ / 2 + w)) - kernel ((ξ / 2 - z) - (-ξ / 2 - w)) = _
  rw [show (ξ / 2 - z) - (ξ / 2 + z) = -(2 * z) by ring,
    show (ξ / 2 - z) - (-ξ / 2 + w) = -(z + w - ξ) by ring,
    show (ξ / 2 - z) - (-ξ / 2 - w) = -(z - w - ξ) by ring]
  simp only [kernel_neg]
  abel

theorem field_points_two (ξ z w : Plane) :
    field (points ξ z w) 2 = -kernel (2 * w) + kernel (w - z - ξ) + kernel (w + z - ξ) := by
  rw [field_two]
  change kernel ((-ξ / 2 + w) - (ξ / 2 + z)) +
    kernel ((-ξ / 2 + w) - (ξ / 2 - z)) - kernel ((-ξ / 2 + w) - (-ξ / 2 - w)) = _
  rw [show (-ξ / 2 + w) - (ξ / 2 + z) = w - z - ξ by ring,
    show (-ξ / 2 + w) - (ξ / 2 - z) = w + z - ξ by ring,
    show (-ξ / 2 + w) - (-ξ / 2 - w) = 2 * w by ring]
  abel

theorem field_points_three (ξ z w : Plane) :
    field (points ξ z w) 3 = kernel (2 * w) - kernel (w + z + ξ) - kernel (w - z + ξ) := by
  rw [field_three]
  change kernel ((-ξ / 2 - w) - (ξ / 2 + z)) +
    kernel ((-ξ / 2 - w) - (ξ / 2 - z)) - kernel ((-ξ / 2 - w) - (-ξ / 2 + w)) = _
  rw [show (-ξ / 2 - w) - (ξ / 2 + z) = -(w + z + ξ) by ring,
    show (-ξ / 2 - w) - (ξ / 2 - z) = -(w - z + ξ) by ring,
    show (-ξ / 2 - w) - (-ξ / 2 + w) = -(2 * w) by ring]
  simp only [kernel_neg]
  abel

/-- The exact positive half-separation row printed in the source, even in ξ. -/
theorem positiveAxisVelocity_eq (ξ z w : Plane) :
    positiveAxisVelocity ξ z w = kernel (2 * z) -
      (kernel (z - w + ξ) + kernel (z - w - ξ) +
        kernel (z + w + ξ) + kernel (z + w - ξ)) / 2 := by
  rw [positiveAxisVelocity, field_points_zero, field_points_one]
  ring

theorem negativeAxisVelocity_eq (ξ z w : Plane) :
    negativeAxisVelocity ξ z w = -kernel (2 * w) +
      (kernel (w - z + ξ) + kernel (w - z - ξ) +
        kernel (w + z + ξ) + kernel (w + z - ξ)) / 2 := by
  rw [negativeAxisVelocity, field_points_two, field_points_three]
  ring

theorem positiveAxisVelocity_even (ξ z w : Plane) :
    positiveAxisVelocity (-ξ) z w = positiveAxisVelocity ξ z w := by
  rw [positiveAxisVelocity_eq, positiveAxisVelocity_eq]
  simp only [← sub_eq_add_neg, sub_neg_eq_add]
  ring

theorem negativeAxisVelocity_even (ξ z w : Plane) :
    negativeAxisVelocity (-ξ) z w = negativeAxisVelocity ξ z w := by
  rw [negativeAxisVelocity_eq, negativeAxisVelocity_eq]
  simp only [← sub_eq_add_neg, sub_neg_eq_add]
  ring

theorem positiveAxisVelocity_error (ξ z w : Plane) :
    positiveAxisVelocity ξ z w - positiveVelocity z w =
      -kernelEvenError (z - w) ξ - kernelEvenError (z + w) ξ := by
  rw [positiveAxisVelocity_eq]
  unfold positiveVelocity kernelEvenError
  ring

theorem negativeAxisVelocity_error (ξ z w : Plane) :
    negativeAxisVelocity ξ z w - negativeVelocity z w =
      kernelEvenError (w - z) ξ + kernelEvenError (w + z) ξ := by
  rw [negativeAxisVelocity_eq]
  unfold negativeVelocity kernelEvenError
  ring

theorem kernelEvenError_eq_second_difference (v ξ : Plane) :
    kernelEvenError v ξ = (kernel (v + ξ) - 2 * kernel v + kernel (v - ξ)) / 2 := by
  unfold kernelEvenError
  ring

theorem norm_kernelEvenError_le {v ξ : Plane} {r : ℝ} (hr : 0 < r)
    (hv : r ≤ ‖v‖) (hp : r ≤ ‖v + ξ‖) (hm : r ≤ ‖v - ξ‖) :
    ‖kernelEvenError v ξ‖ ≤ ‖ξ‖ ^ 2 / r ^ 3 := by
  rw [kernelEvenError_eq_second_difference, norm_div]
  norm_num only [Complex.norm_ofNat]
  exact (div_le_div_of_nonneg_right (norm_kernel_second_difference_le hr hv hp hm)
    (by norm_num)).trans_eq (by ring)

theorem offset_kernel_arguments {v ξ : Plane} (hv : 3 / 4 ≤ ‖v‖) (hξ : ‖ξ‖ ≤ 1 / 16) :
    1 / 2 ≤ ‖v‖ ∧ 1 / 2 ≤ ‖v + ξ‖ ∧ 1 / 2 ≤ ‖v - ξ‖ := by
  have hp := norm_sub_norm_le v (-ξ)
  have hm := norm_sub_norm_le v ξ
  simp only [norm_neg, sub_neg_eq_add] at hp
  constructor
  · linarith
  · constructor <;> linarith

theorem norm_positiveAxisVelocity_error_le {ξ z w : Plane} (hξ : ‖ξ‖ ≤ 1 / 16)
    (hm : 3 / 4 ≤ ‖z - w‖) (hp : 3 / 4 ≤ ‖z + w‖) :
    ‖positiveAxisVelocity ξ z w - positiveVelocity z w‖ ≤ 16 * ‖ξ‖ ^ 2 := by
  obtain ⟨hm0, hmp, hmm⟩ := offset_kernel_arguments hm hξ
  obtain ⟨hp0, hpp, hpm⟩ := offset_kernel_arguments hp hξ
  have h₁ := norm_kernelEvenError_le (by norm_num : (0 : ℝ) < 1 / 2) hm0 hmp hmm
  have h₂ := norm_kernelEvenError_le (by norm_num : (0 : ℝ) < 1 / 2) hp0 hpp hpm
  rw [positiveAxisVelocity_error]
  have htri := norm_sub_le (-kernelEvenError (z - w) ξ) (kernelEvenError (z + w) ξ)
  simp only [norm_neg] at htri
  norm_num at h₁ h₂
  linarith

theorem norm_negativeAxisVelocity_error_le {ξ z w : Plane} (hξ : ‖ξ‖ ≤ 1 / 16)
    (hm : 3 / 4 ≤ ‖z - w‖) (hp : 3 / 4 ≤ ‖z + w‖) :
    ‖negativeAxisVelocity ξ z w - negativeVelocity z w‖ ≤ 16 * ‖ξ‖ ^ 2 := by
  have hwm : 3 / 4 ≤ ‖w - z‖ := by rw [norm_sub_rev]; exact hm
  have hwp : 3 / 4 ≤ ‖w + z‖ := by rw [add_comm]; exact hp
  obtain ⟨hm0, hmp, hmm⟩ := offset_kernel_arguments hwm hξ
  obtain ⟨hp0, hpp, hpm⟩ := offset_kernel_arguments hwp hξ
  have h₁ := norm_kernelEvenError_le (by norm_num : (0 : ℝ) < 1 / 2) hm0 hmp hmm
  have h₂ := norm_kernelEvenError_le (by norm_num : (0 : ℝ) < 1 / 2) hp0 hpp hpm
  rw [negativeAxisVelocity_error]
  have htri := norm_add_le (kernelEvenError (w - z) ξ) (kernelEvenError (w + z) ξ)
  norm_num at h₁ h₂
  linarith

theorem midpointOffset_field (y : Configuration) :
    midpointOffset (field y 0) (field y 1) (field y 2) (field y 3) = 0 := by
  rw [midpointOffset, ← signedImpulse_eq, signedImpulse_field, zero_div]

/-- Signed impulse conservation is exactly constancy of the internal midpoint offset. -/
theorem hasDerivAt_midpointOffset {y : ℝ → Configuration} {t : ℝ}
    (hy : HasDerivAt y (field (y t)) t) :
    HasDerivAt (fun s => midpointOffset (y s 0) (y s 1) (y s 2) (y s 3)) 0 t := by
  have h := (ConfigurationField.hasDerivAt_signedImpulse hy).div_const (2 : ℂ)
  simpa only [signedImpulse_eq, midpointOffset, zero_div] using h

theorem hasDerivAt_centroid {y : ℝ → Configuration} {t : ℝ}
    (hy : HasDerivAt y (field (y t)) t) :
    HasDerivAt (fun s => centroid (y s 0) (y s 1) (y s 2) (y s 3))
      (centroid (field (y t) 0) (field (y t) 1) (field (y t) 2) (field (y t) 3)) t := by
  have h := ((((hasDerivAt_pi.mp hy 0).add (hasDerivAt_pi.mp hy 1)).add
    (hasDerivAt_pi.mp hy 2)).add (hasDerivAt_pi.mp hy 3)).div_const (4 : ℂ)
  simpa only [centroid, Pi.add_def] using h

theorem centroid_field_eq_positiveMean (y : Configuration) :
    centroid (field y 0) (field y 1) (field y 2) (field y 3) =
      (field y 0 + field y 1) / 2 := by
  have h := signedImpulse_field y
  rw [signedImpulse_eq] at h
  unfold centroid
  linear_combination -(1 / 4 : ℂ) * h

theorem centroidVelocity_eq (ξ z w : Plane) :
    centroidVelocity ξ z w = -((kernel (z - w + ξ) - kernel (z - w - ξ)) +
      (kernel (z + w + ξ) - kernel (z + w - ξ))) / 2 := by
  rw [centroidVelocity, centroid_field_eq_positiveMean, field_points_zero, field_points_one]
  ring

theorem centroidVelocity_zero (z w : Plane) : centroidVelocity 0 z w = 0 := by
  simp [centroidVelocity_eq]

/-- The mean centroid is allowed to move, with exactly a linear offset bound. -/
theorem norm_centroidVelocity_le {ξ z w : Plane} (hξ : ‖ξ‖ ≤ 1 / 16)
    (hm : 3 / 4 ≤ ‖z - w‖) (hp : 3 / 4 ≤ ‖z + w‖) :
    ‖centroidVelocity ξ z w‖ ≤ 8 * ‖ξ‖ := by
  obtain ⟨_hm0, hmp, hmm⟩ := offset_kernel_arguments hm hξ
  obtain ⟨_hp0, hpp, hpm⟩ := offset_kernel_arguments hp hξ
  have h₁ := norm_kernel_symmetric_difference_le (by norm_num : (0 : ℝ) < 1 / 2) hmp hmm
  have h₂ := norm_kernel_symmetric_difference_le (by norm_num : (0 : ℝ) < 1 / 2) hpp hpm
  rw [centroidVelocity_eq, norm_div, norm_neg]
  norm_num only [Complex.norm_ofNat]
  have htri := norm_add_le (kernel (z - w + ξ) - kernel (z - w - ξ))
    (kernel (z + w + ξ) - kernel (z + w - ξ))
  norm_num at h₁ h₂
  linarith

def axisVelocity (ξ z w : Plane) : AxesOffset :=
  ((positiveAxisVelocity ξ z w, negativeAxisVelocity ξ z w), 0)

def centralAxisVelocity (z w : Plane) : AxesOffset :=
  ((positiveVelocity z w, negativeVelocity z w), 0)

/-- Projection of the genuine full field, without requiring centered-space tangency. -/
theorem axesCLM_field_points (ξ z w : Plane) :
    CenteredChart.axesCLM (field (points ξ z w)) = axisVelocity ξ z w := by
  apply Prod.ext
  · rfl
  · exact midpointOffset_field _

theorem norm_axisVelocity_error_le {ξ z w : Plane} (hξ : ‖ξ‖ ≤ 1 / 16)
    (hm : 3 / 4 ≤ ‖z - w‖) (hp : 3 / 4 ≤ ‖z + w‖) :
    ‖axisVelocity ξ z w - centralAxisVelocity z w‖ ≤ 16 * ‖ξ‖ ^ 2 := by
  simp only [axisVelocity, centralAxisVelocity, Prod.mk_sub_mk, sub_zero]
  apply norm_prod_le_iff.mpr
  refine ⟨norm_prod_le_iff.mpr ⟨norm_positiveAxisVelocity_error_le hξ hm hp,
    norm_negativeAxisVelocity_error_le hξ hm hp⟩, ?_⟩
  simp only [norm_zero]
  positivity

/-- The literal isolated shape velocity, in the fixed coordinate order (A,U,V,θ,ξ). -/
def centralShapeVelocity (q : AxesOffset) : Parameters :=
  let z := q.1.1
  let w := q.1.2
  let a := coordinateRate (Intrinsic.A z w, ActualSaddle.U z w, ActualSaddle.V z w)
  ((0, a * ActualSaddle.U z w, -a * ActualSaddle.V z w),
    (-Intrinsic.A z w / Intrinsic.R z w ^ 2 -
      2 * Intrinsic.A z w * Intrinsic.B z w ^ 2 /
        (Intrinsic.R z w ^ 2 * Intrinsic.Delta z w), 0))

/-- The actual fixed chart sends the actual isolated central velocity to the source shape
equations. This is a derivative identity, proved from genuine complex velocity jets. -/
theorem fderiv_forward_centralAxisVelocity (θ₀ : ℝ) (q : AxesOffset)
    (hq : q ∈ LocalChart.physicalDomain θ₀) :
    fderiv ℝ (ForwardChart.forward θ₀) q (centralAxisVelocity q.1.1 q.1.2) =
      centralShapeVelocity q := by
  let z : ℝ → Plane := fun s => q.1.1 + s • positiveVelocity q.1.1 q.1.2
  let w : ℝ → Plane := fun s => q.1.2 + s • negativeVelocity q.1.1 q.1.2
  have hz0 : z 0 = q.1.1 := by simp [z]
  have hw0 : w 0 = q.1.2 := by simp [w]
  have hz : HasDerivAt z (positiveVelocity q.1.1 q.1.2) 0 := by
    simpa only [z, one_smul, id_eq] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (positiveVelocity q.1.1 q.1.2)).const_add q.1.1)
  have hw : HasDerivAt w (negativeVelocity q.1.1 q.1.2) 0 := by
    simpa only [w, one_smul, id_eq] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (negativeVelocity q.1.1 q.1.2)).const_add q.1.2)
  have hz' : HasDerivAt z (positiveVelocity (z 0) (w 0)) 0 := by rwa [hz0, hw0]
  have hw' : HasDerivAt w (negativeVelocity (z 0) (w 0)) 0 := by rwa [hz0, hw0]
  have hq0 : (((z 0, w 0), (0 : Plane))) ∈ LocalChart.physicalDomain θ₀ := by
    rw [hz0, hw0]
    exact hq
  obtain ⟨hA, _hE, hU, hV⟩ := actual_saddle_coordinate_equations hz' hw' hq0
  have hθ := ForwardChart.hasDerivAt_meanAngle hz' hw' hq0
  have hfull := (hA.prodMk (hU.prodMk hV)).prodMk
    (hθ.prodMk (hasDerivAt_const (0 : ℝ) q.2))
  simp only [hz0, hw0] at hfull
  let curve : ℝ → AxesOffset := fun s => ((z s, w s), q.2)
  have hc : HasDerivAt curve (centralAxisVelocity q.1.1 q.1.2) 0 :=
    (hz.prodMk hw).prodMk (hasDerivAt_const (0 : ℝ) q.2)
  have hc0 : curve 0 = q := by simp [curve, hz0, hw0]
  have hd := (ForwardChart.contDiffAt_forward θ₀ q
    (LocalChart.physical_subset_forwardDomain θ₀ hq)).differentiableAt (by simp)
  have hd0 : HasFDerivAt (ForwardChart.forward θ₀) (fderiv ℝ (ForwardChart.forward θ₀) q)
      (curve 0) := by rw [hc0]; exact hd.hasFDerivAt
  have hchain := hd0.comp_hasDerivAt 0 hc
  change HasDerivAt (fun s => ForwardChart.forward θ₀ (curve s)) (centralShapeVelocity q) 0 at hfull
  exact hchain.unique hfull

/-- The actual full point-vortex ODE induces the chart derivative through the fixed real
axes projection. No centered-subspace invariance is used. -/
theorem hasDerivAt_forward_axes {y : ℝ → Configuration} {t θ₀ : ℝ}
    (hy : HasDerivAt y (field (y t)) t)
    (hq : CenteredChart.axesCLM (y t) ∈ ForwardChart.domain θ₀) :
    HasDerivAt (fun s => ForwardChart.forward θ₀ (CenteredChart.axesCLM (y s)))
      (fderiv ℝ (ForwardChart.forward θ₀) (CenteredChart.axesCLM (y t))
        (CenteredChart.axesCLM (field (y t)))) t := by
  have ha := CenteredChart.axesCLM.hasFDerivAt.comp_hasDerivAt t hy
  have hd := ((ForwardChart.contDiffAt_forward θ₀ _ hq).differentiableAt (by simp)).hasFDerivAt
  exact hd.comp_hasDerivAt t ha

theorem source_box_separation (p : Parameters) (hp : p.1 ∈ smallSaddleBox) :
    3 / 4 ≤ ‖(inverseTuple p).1.1 - (inverseTuple p).1.2‖ ∧
      3 / 4 ≤ ‖(inverseTuple p).1.1 + (inverseTuple p).1.2‖ := by
  have hA : |p.1.1 - 1| ≤ 1 / 16 := by
    apply abs_le.mpr
    constructor <;> linarith [hp.1.1, hp.1.2]
  have hU : |p.1.2.1| ≤ 1 / 16 := abs_le.mpr ⟨by linarith [hp.2.1.1], hp.2.1.2⟩
  have hV : |p.1.2.2| ≤ 1 / 16 := abs_le.mpr ⟨by linarith [hp.2.2.1], hp.2.2.2⟩
  obtain ⟨_hz, _hw, _h2z, _h2w, hm, hplus⟩ :=
    ChartBounds.fromSaddle_pair_bounds p.1.1 p.1.2.1 p.1.2.2 p.2.1 hA hU hV
  exact ⟨hm, hplus⟩

/-- The source's actual A/U/V/θ equations differ by O(‖ξ‖²), with one absolute
constant for every orientation center on precisely the original source box. -/
theorem source_box_shape_velocity_error :
    ∃ C : ℝ, 0 < C ∧ ∀ θ₀ : ℝ, ∀ p : Parameters,
      p.1 ∈ smallSaddleBox → |p.2.1 - θ₀| ≤ Real.pi / 8 → ‖p.2.2‖ ≤ 1 / 16 →
        ‖fderiv ℝ (ForwardChart.forward θ₀) (inverseTuple p)
              (CenteredChart.axesCLM (field (inverseConfiguration p))) -
            centralShapeVelocity (inverseTuple p)‖ ≤ C * ‖p.2.2‖ ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := ForwardChart.source_box_forward_derivative_bound
  refine ⟨16 * C, mul_pos (by norm_num) hCpos, ?_⟩
  intro θ₀ p hp hθ hξ
  have hq := LocalChart.inverseTuple_mem_physicalDomain θ₀ p
    (LocalChart.source_box_mem_parameterDomain θ₀ p hp hθ)
  obtain ⟨hm, hplus⟩ := source_box_separation p hp
  have hD : ‖fderiv ℝ (ForwardChart.forward θ₀) (inverseTuple p)‖ ≤ C :=
    (le_add_of_nonneg_right (norm_nonneg
      (fderiv ℝ (fderiv ℝ (ForwardChart.forward θ₀)) (inverseTuple p)))).trans (hC θ₀ p hp hθ hξ)
  rw [← fderiv_forward_centralAxisVelocity θ₀ (inverseTuple p) hq]
  change ‖fderiv ℝ (ForwardChart.forward θ₀) (inverseTuple p)
      (CenteredChart.axesCLM (field (points p.2.2 (inverseTuple p).1.1 (inverseTuple p).1.2))) - _‖ ≤ _
  rw [axesCLM_field_points, ← map_sub]
  calc
    _ ≤ ‖fderiv ℝ (ForwardChart.forward θ₀) (inverseTuple p)‖ *
        ‖axisVelocity p.2.2 (inverseTuple p).1.1 (inverseTuple p).1.2 -
          centralAxisVelocity (inverseTuple p).1.1 (inverseTuple p).1.2‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * (16 * ‖p.2.2‖ ^ 2) :=
      mul_le_mul hD (norm_axisVelocity_error_le hξ hm hplus) (norm_nonneg _) hCpos.le
    _ = _ := by ring

theorem source_box_centroid_velocity_le (p : Parameters) (hp : p.1 ∈ smallSaddleBox)
    (hξ : ‖p.2.2‖ ≤ 1 / 16) :
    ‖centroidVelocity p.2.2 (inverseTuple p).1.1 (inverseTuple p).1.2‖ ≤ 8 * ‖p.2.2‖ :=
  norm_centroidVelocity_le hξ (source_box_separation p hp).1 (source_box_separation p hp).2

theorem field_translation (c : Plane) (y : Configuration) :
    field (fun i => c + y i) = field y := by
  funext i
  simp only [field, add_sub_add_left_eq_sub]

/-- Every full configuration is its actual mean centroid plus its internal axes/offset.
The centroid may vary in time. -/
theorem configuration_reconstruction (y : Configuration) :
    (fun i => centroid (y 0) (y 1) (y 2) (y 3) +
      points (CenteredChart.axesCLM y).2 (CenteredChart.axesCLM y).1.1
        (CenteredChart.axesCLM y).1.2 i) = y := by
  funext i
  fin_cases i <;>
    simp [CenteredChart.axesCLM, CenteredChart.axesLinear, points, centroid, midpointOffset] <;> ring

theorem field_eq_internal_field (y : Configuration) :
    field y = field (points (CenteredChart.axesCLM y).2 (CenteredChart.axesCLM y).1.1
      (CenteredChart.axesCLM y).1.2) := by
  have h := field_translation (centroid (y 0) (y 1) (y 2) (y 3))
    (points (CenteredChart.axesCLM y).2 (CenteredChart.axesCLM y).1.1 (CenteredChart.axesCLM y).1.2)
  rwa [configuration_reconstruction] at h

theorem axesCLM_field (y : Configuration) :
    CenteredChart.axesCLM (field y) =
      axisVelocity (CenteredChart.axesCLM y).2 (CenteredChart.axesCLM y).1.1
        (CenteredChart.axesCLM y).1.2 := by
  rw [field_eq_internal_field, axesCLM_field_points]

/-- The actual moving-centroid field has the same bound whenever its internal coordinates
are in the source box; its mean position is unrestricted. -/
theorem source_box_centroid_velocity_le_at_state (p : Parameters) (y : Configuration)
    (hp : p.1 ∈ smallSaddleBox) (hξ : ‖p.2.2‖ ≤ 1 / 16)
    (hy : CenteredChart.axesCLM y = inverseTuple p) :
    ‖centroid (field y 0) (field y 1) (field y 2) (field y 3)‖ ≤ 8 * ‖p.2.2‖ := by
  rw [field_eq_internal_field, hy]
  exact source_box_centroid_velocity_le p hp hξ

theorem source_box_shape_velocity_error_at_state :
    ∃ C : ℝ, 0 < C ∧ ∀ θ₀ : ℝ, ∀ p : Parameters, ∀ y : Configuration,
      p.1 ∈ smallSaddleBox → |p.2.1 - θ₀| ≤ Real.pi / 8 → ‖p.2.2‖ ≤ 1 / 16 →
      CenteredChart.axesCLM y = inverseTuple p →
        ‖fderiv ℝ (ForwardChart.forward θ₀) (CenteredChart.axesCLM y)
              (CenteredChart.axesCLM (field y)) - centralShapeVelocity (inverseTuple p)‖ ≤
          C * ‖p.2.2‖ ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := source_box_shape_velocity_error
  refine ⟨C, hCpos, ?_⟩
  intro θ₀ p y hp hθ hξ hy
  have h := hC θ₀ p hp hθ hξ
  have hpoints : CenteredChart.axesCLM (field (inverseConfiguration p)) =
      axisVelocity p.2.2 (inverseTuple p).1.1 (inverseTuple p).1.2 := axesCLM_field_points _ _ _
  rw [hpoints] at h
  rw [axesCLM_field, hy]
  exact h

/-- Actual full ODE trajectories have the source shape equations plus a genuinely proved
quadratic error, even though the full configuration's unweighted centroid can move. -/
theorem source_box_actual_shape_equations :
    ∃ C : ℝ, 0 < C ∧ ∀ θ₀ : ℝ, ∀ p : Parameters, ∀ y : ℝ → Configuration, ∀ t : ℝ,
      p.1 ∈ smallSaddleBox → |p.2.1 - θ₀| ≤ Real.pi / 8 → ‖p.2.2‖ ≤ 1 / 16 →
      HasDerivAt y (field (y t)) t → CenteredChart.axesCLM (y t) = inverseTuple p →
        ∃ v : Parameters,
          HasDerivAt (fun s => ForwardChart.forward θ₀ (CenteredChart.axesCLM (y s))) v t ∧
          ‖v - centralShapeVelocity (inverseTuple p)‖ ≤ C * ‖p.2.2‖ ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := source_box_shape_velocity_error_at_state
  refine ⟨C, hCpos, ?_⟩
  intro θ₀ p y t hp hθ hξ hy haxes
  have hq := LocalChart.physical_subset_forwardDomain θ₀
    (LocalChart.inverseTuple_mem_physicalDomain θ₀ p
      (LocalChart.source_box_mem_parameterDomain θ₀ p hp hθ))
  have hq' : CenteredChart.axesCLM (y t) ∈ ForwardChart.domain θ₀ := by rwa [haxes]
  exact ⟨_, hasDerivAt_forward_axes hy hq', hC θ₀ p (y t) hp hθ hξ haxes⟩

end EulerLean.Vortex.OffsetErrors

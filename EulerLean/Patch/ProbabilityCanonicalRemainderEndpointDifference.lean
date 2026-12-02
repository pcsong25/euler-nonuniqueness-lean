import EulerLean.Foundation.KernelSecondDifference
import EulerLean.Patch.NeutralClusterVelocityTaylor

/-!
# Endpoint-only difference of actual probability averaging remainders

Source: the donor-point contribution in the centered quadratic remainder
on printed p.49. The source probability has its actual raw centroid and
variance. Its two observation points need only their own positive gaps;
no clearance along the segment between those points is assumed.

The actual second derivative of the difference of the two kernel tests
is controlled on the convex SOURCE ball. Both chain-rule minus signs are
accounted for before the full operator bound is used. Genuine weighted
first, variance and kernel integrability precede Taylor cancellation.
The physical kernel has no factor 1/(2*pi).
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ProbabilityCanonicalRemainderEndpointDifference
open Set Filter MeasureTheory Euler CorrectedEnergyStatic
open KernelGradient KernelSecondOperator
open scoped ENNReal Topology

private theorem first_difference (x0 x1 y : Plane)
    (h0 : x0-y ≠ 0) (h1 : x1-y ≠ 0) :
    HasFDerivAt (fun z : Plane => kernel (x0-z)-kernel (x1-z))
      (-gradient (x0-y)+gradient (x1-y)) y := by
  have h := ((hasFDerivAt_kernel h0).comp y ((hasFDerivAt_id y).const_sub x0)).sub
    ((hasFDerivAt_kernel h1).comp y ((hasFDerivAt_id y).const_sub x1))
  convert! h using 1
  ext v
  simp

private theorem second_difference (x0 x1 y : Plane)
    (h0 : x0-y ≠ 0) (h1 : x1-y ≠ 0) :
    fderiv ℝ (fderiv ℝ (fun z : Plane => kernel (x0-z)-kernel (x1-z))) y =
      secondOperator (x0-y)-secondOperator (x1-y) := by
  have h := ((hasFDerivAt_gradient h0).comp y ((hasFDerivAt_id y).const_sub x0)).neg.add
    ((hasFDerivAt_gradient h1).comp y ((hasFDerivAt_id y).const_sub x1))
  have hd : HasFDerivAt (fun z : Plane => -gradient (x0-z)+gradient (x1-z))
      (secondOperator (x0-y)-secondOperator (x1-y)) y := by
    convert! h using 1
    ext v
    simp [sub_eq_add_neg]
  have he0 : ∀ᶠ z in 𝓝 y, x0-z ≠ 0 :=
    (continuousAt_const.sub continuousAt_id).eventually (eventually_ne_nhds h0)
  have he1 : ∀ᶠ z in 𝓝 y, x1-z ≠ 0 :=
    (continuousAt_const.sub continuousAt_id).eventually (eventually_ne_nhds h1)
  apply HasFDerivAt.fderiv
  apply hd.congr_of_eventuallyEq
  filter_upwards [he0, he1] with z hz0 hz1
  exact (first_difference x0 x1 z hz0 hz1).fderiv

/-- Actual centered averaging errors have a variance-weighted difference
under endpoint gaps alone. All displayed moment and kernel rows are L1. -/
theorem difference {μ : Plane → ℝ} (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ y)
    (hmass : (∫ y : Plane, μ y) = 1) {r ell : ℝ}
    (hr : 0 < r) (hell : 0 < ell) (hfar : 4*r ≤ ell)
    (hcarrier : ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (center μ) r → μ y = 0)
    (x0 x1 : Plane) (hx0 : ell ≤ ‖x0-center μ‖) (hx1 : ell ≤ ‖x1-center μ‖) :
    Integrable μ volume ∧
    Integrable (fun y : Plane => μ y • y) volume ∧
    Integrable (fun y : Plane => μ y*‖y-center μ‖^2) volume ∧
    Integrable (fun y : Plane => μ y • kernel (x0-y)) volume ∧
    Integrable (fun y : Plane => μ y • kernel (x1-y)) volume ∧
    ‖(canonicalVelocity μ x0-kernel (x0-center μ))-
      (canonicalVelocity μ x1-kernel (x1-center μ))‖ ≤
        (96/ell^4)*variance μ*‖x0-x1‖ := by
  let F : Plane → Plane := fun y => kernel (x0-y)-kernel (x1-y)
  have hgap (x : Plane) (hx : ell ≤ ‖x-center μ‖) (y : Plane)
      (hy : y ∈ Metric.closedBall (center μ) r) : ell/2 ≤ ‖x-y‖ := by
    have hy' : ‖y-center μ‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
    have ht := norm_sub_le (x-y) (center μ-y)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (center μ) y] at ht
    linarith
  have hn (x : Plane) (hx : ell ≤ ‖x-center μ‖) (y : Plane)
      (hy : y ∈ Metric.closedBall (center μ) r) : x-y ≠ 0 :=
    norm_pos_iff.mp ((half_pos hell).trans_le (hgap x hx y hy))
  have hK (x : Plane) (hx : ell ≤ ‖x-center μ‖) (y : Plane)
      (hy : y ∈ Metric.closedBall (center μ) r) :
      ContDiffAt ℝ 2 (fun z : Plane => kernel (x-z)) y := by
    have hk : ContDiffAt ℝ 2 kernel (x-y) :=
      (Vortex.kernel_contDiffAt (hn x hx y hy)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    exact hk.comp y (contDiffAt_const.sub contDiffAt_id)
  have hF (y : Plane) (hy : y ∈ Metric.closedBall (center μ) r) :
      ContDiffAt ℝ 2 F y := (hK x0 hx0 y hy).sub (hK x1 hx1 y hy)
  have hH (y : Plane) (hy : y ∈ Metric.closedBall (center μ) r) :
      ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ (96/ell^4)*‖x0-x1‖ := by
    rw [show fderiv ℝ (fderiv ℝ F) y =
      secondOperator (x0-y)-secondOperator (x1-y) from
        second_difference x0 x1 y (hn x0 hx0 y hy) (hn x1 hx1 y hy)]
    have h := KernelSecondDifference.norm_secondOperator_sub_le (half_pos hell)
      (hgap x0 hx0 y hy) (hgap x1 hx1 y hy)
    have he : 6/(ell/2)^4 = 96/ell^4 := by ring
    simpa only [sub_sub_sub_cancel_right, he] using h
  have hc : center μ ∈ Metric.closedBall (center μ) r := Metric.mem_closedBall_self hr.le
  have hAvg := NeutralClusterVelocityTaylor.average_remainder_bound
    (convex_closedBall (center μ) r) hF hH hTop hpos hmass hcarrier Subset.rfl hc
  have hμ := (PairVariance.integrable_centered_moments hTop hcarrier (center μ)).1
  have hfirst := CenteredDensityEstimate.integrable_weighted hTop hcarrier continuousOn_id
  have hI0 : Integrable (fun y : Plane => μ y • kernel (x0-y)) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hcarrier
      (fun y hy => (hK x0 hx0 y hy).continuousAt.continuousWithinAt)
  have hI1 : Integrable (fun y : Plane => μ y • kernel (x1-y)) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hcarrier
      (fun y hy => (hK x1 hx1 y hy).continuousAt.continuousWithinAt)
  refine ⟨hμ, hfirst, hAvg.2.1, hI0, hI1, ?_⟩
  have hbound := hAvg.2.2.2.2
  simp only [sub_self, map_zero, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hbound
  have hEq : (∫ y : Plane, μ y • F y)-F (center μ) =
      (canonicalVelocity μ x0-kernel (x0-center μ))-
        (canonicalVelocity μ x1-kernel (x1-center μ)) := by
    simp only [F, smul_sub]
    rw [integral_sub hI0 hI1]
    dsimp only [canonicalVelocity]
    abel
  rw [hEq] at hbound
  exact hbound.trans_eq (by ring)

end EulerLean.Patch.ProbabilityCanonicalRemainderEndpointDifference

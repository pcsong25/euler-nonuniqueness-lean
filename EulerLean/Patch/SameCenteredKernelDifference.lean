import EulerLean.Patch.RadialKernelJetDifference
import EulerLean.Patch.RadialPatchMeanContinuity

/-!
# Actual same-centered patch kernel-jet integral differences

Source PDF88, the static off-patch estimates in (3.18), orders0,1,2.
Both charts are the actual small REAL high-mode probability charts with
proved zero centered first moments. Exact reciprocal Taylor estimates
and genuine affine cancellation yield the linear chart-distance factor.
Observation distance d>=4a supplies an actual positive half-distance pole
gap on the radius2 carrier BEFORE the physical derivative formulas are
used. No quadratic remainder/velocity-difference estimate is an input.

The tested rows use the ORIGINAL physical K, its actual real fderiv, and
secondKernel, defined by the actual iterated real directional derivative.
Their true I/conjugate coefficients retain the phase and factor2. Matching
is required only on the actual radius2 support. Outside it the density is
pointwise zero, so genuine tested integrability follows by congruence
without a false global continuity/measurability assertion for a pole.
All original tested rows are proved integrable before their integrals are
identified with the already integrable rational rows and subtracted.

The constants are4224,4224,8448, with the natural direction-vector norms.
These are weighted physical K/DK/D2K integral estimates. Identification of
the order1/2 integrals with actual derivatives of the canonical PATCH
velocity still requires the separate off-source differentiation theorem.
No dynamic proportional shape bound, uniform source lifetime or complete
Lemma3.4 is claimed. There is no global PV-gradient assertion discarding
the physical origin Dirac term; every derivative match is off the pole.
-/

noncomputable section
namespace EulerLean.Patch.SameCenteredKernelDifference
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerAreaChart
open scoped Topology
local notation "E" => Space ℤ

theorem sub_ne_zero {a : ℝ} (ha : 0 < a) {x : Plane} (hfar : 4*a ≤ ‖x‖)
    {y : Plane} (hy : y ∈ Metric.closedBall (0 : Plane) 2) : x-a • y ≠ 0 := by
  have hD : 0 < ‖x‖ := (by positivity : 0 < 4*a).trans_le hfar
  have hy2 : ‖y‖ ≤ 2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
  have hdisp : ‖a • y‖ ≤ ‖x‖/2 := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    nlinarith
  exact (KernelReciprocalTaylor.half_distance_lower hD rfl hdisp).2.1

section Charts
variable {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a) {x : Plane} (hfar : 4*a ≤ ‖x‖)
    (g h : E) (hg : ‖g‖ ≤ 1/64) (hh : ‖h‖ ≤ 1/64)
    (hgHigh : WienerProjections.low g=0) (hgReal : WienerReality.reality g=g)
    (hhHigh : WienerProjections.low h=0) (hhReal : WienerReality.reality h=h)

include hρ ha hfar hg hh hgHigh hgReal hhHigh hhReal

theorem difference_of_eqOn (n : ℕ) (hn : n ≤ 2) (c : Plane) (F : Plane → Plane)
    (hEq : ∀ y ∈ Metric.closedBall (0 : Plane) 2,
      F y=c*RadialKernelJetDifference.inversePower n (x-a • y)) :
    let R := WienerRadialChart.radius hρ (coordinate hρ g)
    let S := WienerRadialChart.radius hρ (coordinate hρ h)
    Integrable (fun y : Plane => RadialAreaCentroid.density R y • F y) volume ∧
    Integrable (fun y : Plane => RadialAreaCentroid.density S y • F y) volume ∧
    ‖(∫ y : Plane, RadialAreaCentroid.density R y • F y)-
      ∫ y : Plane, RadialAreaCentroid.density S y • F y‖ ≤
        ‖c‖*(4224*a^2/‖x‖^(n+3))*‖g-h‖ := by
  let R := WienerRadialChart.radius hρ (coordinate hρ g)
  let S := WienerRadialChart.radius hρ (coordinate hρ h)
  have hb := RadialKernelJetDifference.coefficient_difference hρ ha hfar n hn g h
    hg hh hgHigh hgReal hhHigh hhReal c
  have heG : (fun y : Plane => RadialAreaCentroid.density R y • F y) =ᵐ[volume]
      fun y => RadialAreaCentroid.density R y • (c*RadialKernelJetDifference.inversePower n (x-a • y)) := by
    exact Eventually.of_forall (fun y => by
      dsimp only
      by_cases hy : y ∈ Metric.closedBall (0 : Plane) 2
      · rw [hEq y hy]
      · have hz := RadialPatchMeanContinuity.density_zero_outside
          (fun θ => (WienerRadiusGeometry.radius_bounds hρ g hg θ).2) hy
        simp only [R,hz,zero_smul])
  have heH : (fun y : Plane => RadialAreaCentroid.density S y • F y) =ᵐ[volume]
      fun y => RadialAreaCentroid.density S y • (c*RadialKernelJetDifference.inversePower n (x-a • y)) := by
    exact Eventually.of_forall (fun y => by
      dsimp only
      by_cases hy : y ∈ Metric.closedBall (0 : Plane) 2
      · rw [hEq y hy]
      · have hz := RadialPatchMeanContinuity.density_zero_outside
          (fun θ => (WienerRadiusGeometry.radius_bounds hρ h hh θ).2) hy
        simp only [S,hz,zero_smul])
  refine ⟨hb.1.congr heG.symm,hb.2.1.congr heH.symm,?_⟩
  rw [integral_congr_ae heG,integral_congr_ae heH]
  exact hb.2.2

theorem kernel_difference :
    let R := WienerRadialChart.radius hρ (coordinate hρ g)
    let S := WienerRadialChart.radius hρ (coordinate hρ h)
    Integrable (fun y : Plane => RadialAreaCentroid.density R y • kernel (x-a • y)) volume ∧
    Integrable (fun y : Plane => RadialAreaCentroid.density S y • kernel (x-a • y)) volume ∧
    ‖(∫ y : Plane, RadialAreaCentroid.density R y • kernel (x-a • y))-
      ∫ y : Plane, RadialAreaCentroid.density S y • kernel (x-a • y)‖ ≤
        (4224*a^2/‖x‖^3)*‖g-h‖ := by
  have hb := difference_of_eqOn hρ ha hfar g h hg hh hgHigh hgReal hhHigh hhReal
    0 (by norm_num) Complex.I (fun y => kernel (x-a • y)) (by
      intro y hy
      simp only [kernel_eq_I_div_conj,RadialKernelJetDifference.inversePower,zero_add,pow_one,
        div_eq_mul_inv,one_mul])
  refine ⟨hb.1,hb.2.1,?_⟩
  simpa only [Complex.norm_I,one_mul,zero_add] using hb.2.2

theorem gradient_apply_difference (v : Plane) :
    let R := WienerRadialChart.radius hρ (coordinate hρ g)
    let S := WienerRadialChart.radius hρ (coordinate hρ h)
    Integrable (fun y : Plane => RadialAreaCentroid.density R y • fderiv ℝ kernel (x-a • y) v) volume ∧
    Integrable (fun y : Plane => RadialAreaCentroid.density S y • fderiv ℝ kernel (x-a • y) v) volume ∧
    ‖(∫ y : Plane, RadialAreaCentroid.density R y • fderiv ℝ kernel (x-a • y) v)-
      ∫ y : Plane, RadialAreaCentroid.density S y • fderiv ℝ kernel (x-a • y) v‖ ≤
        (4224*a^2/‖x‖^4)*‖v‖*‖g-h‖ := by
  have hb := difference_of_eqOn hρ ha hfar g h hg hh hgHigh hgReal hhHigh hhReal
    1 (by norm_num) (-Complex.I*star v) (fun y => fderiv ℝ kernel (x-a • y) v) (by
      intro y hy
      rw [KernelGradient.fderiv_kernel (sub_ne_zero ha hfar hy)]
      change (-Complex.I/(star (x-a • y))^2)*star v =
        (-Complex.I*star v)*(1/(star (x-a • y))^2)
      ring)
  refine ⟨hb.1,hb.2.1,?_⟩
  have hn : ‖-Complex.I*star v‖=‖v‖ := by simp only [norm_mul,norm_neg,Complex.norm_I,norm_star,one_mul]
  exact hb.2.2.trans_eq (by rw [hn]; ring)

theorem secondKernel_difference (v w : Plane) :
    let R := WienerRadialChart.radius hρ (coordinate hρ g)
    let S := WienerRadialChart.radius hρ (coordinate hρ h)
    Integrable (fun y : Plane => RadialAreaCentroid.density R y • KernelGradient.secondKernel (x-a • y) v w) volume ∧
    Integrable (fun y : Plane => RadialAreaCentroid.density S y • KernelGradient.secondKernel (x-a • y) v w) volume ∧
    ‖(∫ y : Plane, RadialAreaCentroid.density R y • KernelGradient.secondKernel (x-a • y) v w)-
      ∫ y : Plane, RadialAreaCentroid.density S y • KernelGradient.secondKernel (x-a • y) v w‖ ≤
        (8448*a^2/‖x‖^5)*‖v‖*‖w‖*‖g-h‖ := by
  have hb := difference_of_eqOn hρ ha hfar g h hg hh hgHigh hgReal hhHigh hhReal
    2 (by norm_num) (2*Complex.I*star v*star w)
    (fun y => KernelGradient.secondKernel (x-a • y) v w) (by
      intro y hy
      rw [KernelGradient.secondKernel_eq (sub_ne_zero ha hfar hy)]
      change 2*Complex.I*star v*star w/(star (x-a • y))^3 =
        (2*Complex.I*star v*star w)*(1/(star (x-a • y))^3)
      ring)
  refine ⟨hb.1,hb.2.1,?_⟩
  have hn : ‖2*Complex.I*star v*star w‖=2*‖v‖*‖w‖ := by
    norm_num [norm_mul,norm_star]
  exact hb.2.2.trans_eq (by rw [hn]; ring)

end Charts
end EulerLean.Patch.SameCenteredKernelDifference

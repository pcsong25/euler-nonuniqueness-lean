import EulerLean.Patch.RadialAffineCancellation
import EulerLean.Foundation.KernelReciprocalTaylor
import EulerLean.Foundation.KernelThirdDerivative

/-!
# Genuine weighted inverse-power differences for centered patch charts

Source PDF88, the static core of (3.18). On the actual radius2 carrier and
at observation distance at least4a, reciprocal Taylor estimates derive a
quadratic remainder bound352*a^2/d^(n+3) for n<=2. No remainder or Hessian
estimate is assumed. The actual real high-mode chart mass/first moment
cancel the constant and linear terms only after weighted integrabilities
are proved. The absolute density-difference estimate then supplies the
LINEAR chart difference factor, with genuine bound4224*a^2/d^(n+3).

Global measurability of the actual rational functions includes their
totalized pole value, while every physical patch evaluation is separated
from that pole by the half-distance bound. No false global continuity is
used. Complex coefficient multiplication is a genuine bounded REAL
linear map; its tested rows are integrable before it commutes with the
Bochner integral, preserving all phase factors in later K/DK/D2K use.

These statements concern actual weighted conjugate inverse-power
integrals. Matching them to the physical kernel jets and identifying
spatial derivatives of the canonical patch velocity remain separate
proof steps. No dynamic proportional graph estimate, global PV identity,
source-uniform lifetime or full Lemma3.4 is claimed.
-/

noncomputable section
namespace EulerLean.Patch.RadialKernelJetDifference
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerAreaChart
open scoped Topology
local notation "E" => Space ℤ

def inversePower (n : ℕ) (x : Plane) : Plane := 1/(star x)^(n+1)

theorem measurable_inversePower (n : ℕ) : Measurable (inversePower n) :=
  measurable_const.div (Complex.continuous_conj.measurable.pow_const (n+1))

theorem remainder_bound {a : ℝ} (ha : 0 < a) {x : Plane} (hfar : 4*a ≤ ‖x‖)
    (n : ℕ) (hn : n ≤ 2) {y : Plane} (hy : y ∈ Metric.closedBall (0 : Plane) 2) :
    ‖inversePower n (x-a • y)-inversePower n x-
      KernelGradient.antiLinear ((n+1 : ℂ)*(a : ℂ)/(star x)^(n+2)) y‖ ≤
        352*a^2/‖x‖^(n+3) := by
  have hD : 0 < ‖x‖ := (by positivity : 0 < 4*a).trans_le hfar
  have hy2 : ‖y‖ ≤ 2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
  have hnorm : ‖star (a • y)‖ ≤ 2*a := by
    rw [norm_star,norm_smul,Real.norm_of_nonneg ha.le]
    nlinarith
  have hdisp : ‖star (a • y)‖ ≤ ‖x‖/2 := by linarith
  have hb := KernelReciprocalTaylor.norm_inv_pow_remainder_le n hn hD (norm_star x) hdisp
  have hstar : star (a • y)=a • star y := Complex.conjCLE.map_smul a y
  have he : inversePower n (x-a • y)-inversePower n x-
      KernelGradient.antiLinear ((n+1 : ℂ)*(a : ℂ)/(star x)^(n+2)) y =
      1/(star x-star (a • y))^(n+1)-1/(star x)^(n+1)-
        (n+1 : ℂ)*star (a • y)/(star x)^(n+2) := by
    simp only [inversePower,KernelGradient.antiLinear_apply,star_sub]
    rw [hstar]
    simp only [Complex.real_smul]
    ring
  rw [he]
  calc
    _ ≤ 88*‖star (a • y)‖^2/‖x‖^(n+3) := hb
    _ ≤ 88*(4*a^2)/‖x‖^(n+3) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by
        nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hnorm 2]) (by norm_num)) (by positivity)
    _ = _ := by ring

theorem inversePower_difference {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a)
    {x : Plane} (hfar : 4*a ≤ ‖x‖) (n : ℕ) (hn : n ≤ 2) (g h : E)
    (hg : ‖g‖ ≤ 1/64) (hh : ‖h‖ ≤ 1/64)
    (hgHigh : WienerProjections.low g=0) (hgReal : WienerReality.reality g=g)
    (hhHigh : WienerProjections.low h=0) (hhReal : WienerReality.reality h=h) :
    let R := WienerRadialChart.radius hρ (coordinate hρ g)
    let S := WienerRadialChart.radius hρ (coordinate hρ h)
    Integrable (fun y : Plane => RadialAreaCentroid.density R y • inversePower n (x-a • y)) volume ∧
    Integrable (fun y : Plane => RadialAreaCentroid.density S y • inversePower n (x-a • y)) volume ∧
    ‖(∫ y : Plane, RadialAreaCentroid.density R y • inversePower n (x-a • y))-
      ∫ y : Plane, RadialAreaCentroid.density S y • inversePower n (x-a • y)‖ ≤
        (4224*a^2/‖x‖^(n+3))*‖g-h‖ := by
  have hF : AEStronglyMeasurable (fun y : Plane => inversePower n (x-a • y)) volume :=
    ((measurable_inversePower n).comp
      (continuous_const.sub (continuous_id.const_smul a)).measurable).aestronglyMeasurable
  have hb := RadialAffineCancellation.difference_bound hρ g h hg hh hgHigh hgReal hhHigh hhReal
    hF (inversePower n x) (KernelGradient.antiLinear ((n+1 : ℂ)*(a : ℂ)/(star x)^(n+2)))
    (by positivity : 0 ≤ 352*a^2/‖x‖^(n+3)) (fun y hy => remainder_bound ha hfar n hn hy)
  refine ⟨hb.1,hb.2.1,?_⟩
  exact hb.2.2.trans_eq (by ring)

theorem coefficient_difference {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a)
    {x : Plane} (hfar : 4*a ≤ ‖x‖) (n : ℕ) (hn : n ≤ 2) (g h : E)
    (hg : ‖g‖ ≤ 1/64) (hh : ‖h‖ ≤ 1/64)
    (hgHigh : WienerProjections.low g=0) (hgReal : WienerReality.reality g=g)
    (hhHigh : WienerProjections.low h=0) (hhReal : WienerReality.reality h=h) (c : Plane) :
    let R := WienerRadialChart.radius hρ (coordinate hρ g)
    let S := WienerRadialChart.radius hρ (coordinate hρ h)
    Integrable (fun y : Plane => RadialAreaCentroid.density R y • (c*inversePower n (x-a • y))) volume ∧
    Integrable (fun y : Plane => RadialAreaCentroid.density S y • (c*inversePower n (x-a • y))) volume ∧
    ‖(∫ y : Plane, RadialAreaCentroid.density R y • (c*inversePower n (x-a • y)))-
      ∫ y : Plane, RadialAreaCentroid.density S y • (c*inversePower n (x-a • y))‖ ≤
        ‖c‖*(4224*a^2/‖x‖^(n+3))*‖g-h‖ := by
  let R := WienerRadialChart.radius hρ (coordinate hρ g)
  let S := WienerRadialChart.radius hρ (coordinate hρ h)
  let M : Plane →L[ℝ] Plane := ContinuousLinearMap.lsmul ℝ ℂ c
  have hb := inversePower_difference hρ ha hfar n hn g h hg hh hgHigh hgReal hhHigh hhReal
  have hIG : Integrable (fun y : Plane => RadialAreaCentroid.density R y • (c*inversePower n (x-a • y))) volume := by
    simpa only [M,map_smul,ContinuousLinearMap.lsmul_apply,smul_eq_mul] using M.integrable_comp hb.1
  have hIH : Integrable (fun y : Plane => RadialAreaCentroid.density S y • (c*inversePower n (x-a • y))) volume := by
    simpa only [M,map_smul,ContinuousLinearMap.lsmul_apply,smul_eq_mul] using M.integrable_comp hb.2.1
  have hEqG : (∫ y : Plane, RadialAreaCentroid.density R y • (c*inversePower n (x-a • y))) =
      c*(∫ y : Plane, RadialAreaCentroid.density R y • inversePower n (x-a • y)) := by
    simpa only [M,map_smul,ContinuousLinearMap.lsmul_apply,smul_eq_mul] using M.integral_comp_comm hb.1
  have hEqH : (∫ y : Plane, RadialAreaCentroid.density S y • (c*inversePower n (x-a • y))) =
      c*(∫ y : Plane, RadialAreaCentroid.density S y • inversePower n (x-a • y)) := by
    simpa only [M,map_smul,ContinuousLinearMap.lsmul_apply,smul_eq_mul] using M.integral_comp_comm hb.2.1
  refine ⟨hIG,hIH,?_⟩
  rw [hEqG,hEqH,←mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_left hb.2.2 (norm_nonneg c)).trans_eq (by ring)

end EulerLean.Patch.RadialKernelJetDifference

/-
Actual quadratic kernel cancellation already outside distance3a,
source3.18. The true chart radius<=9/8, rather than a loose radius2,
leaves room for a Cauchy observation circle when the original distance
is exactly4a. The actual reciprocal remainder is bounded inside3/2;
outside that ball the tested function is replaced by its affine Taylor
part, where BOTH actual patch densities are zero. Genuine weighted
integrability and exact affine cancellation precede the true kernel
integral bound. No improved velocity or all-order estimate is input.
-/
import EulerLean.Patch.SharpRadialCarrier
import EulerLean.Patch.RadialKernelJetDifference

noncomputable section
namespace EulerLean.Patch.RadialKernelInnerCarrier
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerAreaChart
open RadialKernelJetDifference
open scoped Topology
local notation "E"=>Space ℤ

theorem inverse_remainder {a:ℝ} (ha:0<a) {x:Plane} (hfar:3*a≤‖x‖)
    {y:Plane} (hy:y∈Metric.closedBall (0:Plane) (3/2:ℝ)):
    ‖inversePower 0 (x-a • y)-inversePower 0 x-
      KernelGradient.antiLinear ((a:ℂ)/(star x)^2) y‖≤8*a^2/‖x‖^3:=by
  have hD:0<‖x‖:=(by positivity : 0<3*a).trans_le hfar
  have hyN:‖y‖≤3/2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
  have hDisp:‖star (a • y)‖≤‖x‖/2:=by
    rw [norm_star,norm_smul,Real.norm_of_nonneg ha.le]
    nlinarith only [mul_le_mul_of_nonneg_left hyN ha.le,hfar]
  have hb:=KernelReciprocalTaylor.norm_inv_remainder_le hD (norm_star x) hDisp
  have hstar:star (a • y)=a • star y:=Complex.conjCLE.map_smul a y
  have he:inversePower 0 (x-a • y)-inversePower 0 x-
      KernelGradient.antiLinear ((a:ℂ)/(star x)^2) y=
      1/(star x-star (a • y))-1/(star x)-star (a • y)/(star x)^2:=by
    simp only [inversePower,zero_add,pow_one,star_sub,KernelGradient.antiLinear_apply]
    rw [hstar]
    simp only [Complex.real_smul]
    ring
  rw [he]
  apply hb.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh:‖star (a • y)‖≤(3/2)*a:=by
    rw [norm_star,norm_smul,Real.norm_of_nonneg ha.le]
    nlinarith only [mul_le_mul_of_nonneg_left hyN ha.le]
  nlinarith only [sq_nonneg ‖star (a • y)‖,pow_le_pow_left₀ (norm_nonneg _) hh 2]

theorem inverse_difference {ρ a:ℝ} (hρ:0≤ρ) (ha:0<a) {x:Plane} (hfar:3*a≤‖x‖)
    (g h:E) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:WienerProjections.low g=0) (hgr:WienerReality.reality g=g)
    (hhl:WienerProjections.low h=0) (hhr:WienerReality.reality h=h):
    let R:=WienerRadialChart.radius hρ (coordinate hρ g)
    let S:=WienerRadialChart.radius hρ (coordinate hρ h)
    Integrable (fun y:Plane=>RadialAreaCentroid.density R y • inversePower 0 (x-a • y)) volume ∧
    Integrable (fun y:Plane=>RadialAreaCentroid.density S y • inversePower 0 (x-a • y)) volume ∧
    ‖(∫y:Plane,RadialAreaCentroid.density R y • inversePower 0 (x-a • y))-
      ∫y:Plane,RadialAreaCentroid.density S y • inversePower 0 (x-a • y)‖≤
        (96*a^2/‖x‖^3)*‖g-h‖:=by
  classical
  let L:=KernelGradient.antiLinear ((a:ℂ)/(star x)^2)
  let F:Plane→Plane:=fun y=>if y∈Metric.closedBall (0:Plane) (3/2:ℝ) then inversePower 0 (x-a • y)
    else inversePower 0 x+L y
  have hFm:Measurable F:=by
    apply Measurable.ite Metric.isClosed_closedBall.measurableSet
    · exact (measurable_inversePower 0).comp (continuous_const.sub (continuous_id.const_smul a)).measurable
    · exact (continuous_const.add L.continuous).measurable
  have hD:0<‖x‖:=(by positivity : 0<3*a).trans_le hfar
  have hU:0≤8*a^2/‖x‖^3:=by positivity
  have hBound (y:Plane) (_:y∈Metric.closedBall (0:Plane) 2):‖F y-inversePower 0 x-L y‖≤8*a^2/‖x‖^3:=by
    by_cases hy:y∈Metric.closedBall (0:Plane) (3/2:ℝ)
    · simpa only [F,if_pos hy] using inverse_remainder ha hfar hy
    · simp only [F,if_neg hy,add_sub_cancel_left,sub_self,norm_zero]
      exact hU
  have hb:=RadialAffineCancellation.difference_bound hρ g h hg hh hgl hgr hhl hhr
    hFm.aestronglyMeasurable (inversePower 0 x) L hU hBound
  have hAgree (f:E) (hf:‖f‖≤1/64):
      (fun y:Plane=>RadialAreaCentroid.density (WienerRadialChart.radius hρ (coordinate hρ f)) y • F y)=ᵐ[volume]
      fun y=>RadialAreaCentroid.density (WienerRadialChart.radius hρ (coordinate hρ f)) y • inversePower 0 (x-a • y):=by
    filter_upwards [] with y
    by_cases hy:y∈Metric.closedBall (0:Plane) (3/2:ℝ)
    · simp only [F,if_pos hy]
    · have hz:RadialAreaCentroid.density (WienerRadialChart.radius hρ (coordinate hρ f)) y=0:=
        SharpRadialCarrier.density_zero_outside hρ f hf y (fun hh=>hy
          (Metric.closedBall_subset_closedBall (by norm_num : (9/8:ℝ)≤3/2) hh))
      rw [hz,zero_smul,zero_smul]
  refine ⟨hb.1.congr (hAgree g hg),hb.2.1.congr (hAgree h hh),?_⟩
  rw [←integral_congr_ae (hAgree g hg),←integral_congr_ae (hAgree h hh)]
  exact hb.2.2.trans_eq (by ring)

theorem kernel_difference {ρ a:ℝ} (hρ:0≤ρ) (ha:0<a) {x:Plane} (hfar:3*a≤‖x‖)
    (g h:E) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:WienerProjections.low g=0) (hgr:WienerReality.reality g=g)
    (hhl:WienerProjections.low h=0) (hhr:WienerReality.reality h=h):
    let R:=WienerRadialChart.radius hρ (coordinate hρ g)
    let S:=WienerRadialChart.radius hρ (coordinate hρ h)
    Integrable (fun y:Plane=>RadialAreaCentroid.density R y • kernel (x-a • y)) volume ∧
    Integrable (fun y:Plane=>RadialAreaCentroid.density S y • kernel (x-a • y)) volume ∧
    ‖(∫y:Plane,RadialAreaCentroid.density R y • kernel (x-a • y))-
      ∫y:Plane,RadialAreaCentroid.density S y • kernel (x-a • y)‖≤(96*a^2/‖x‖^3)*‖g-h‖:=by
  have hb:=inverse_difference hρ ha hfar g h hg hh hgl hgr hhl hhr
  let L:Plane→L[ℝ]Plane:=ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  have hK (z:Plane):kernel z=L (inversePower 0 z):=by
    change kernel z=Complex.I*(1/(star z)^(0+1))
    simp only [kernel_eq_I_div_conj,zero_add,pow_one,div_eq_mul_inv,one_mul]
  have hRows (f:E):
      (fun y:Plane=>L (RadialAreaCentroid.density (WienerRadialChart.radius hρ (coordinate hρ f)) y •
        inversePower 0 (x-a • y)))=
      fun y:Plane=>RadialAreaCentroid.density (WienerRadialChart.radius hρ (coordinate hρ f)) y • kernel (x-a • y):=by
    funext y
    rw [map_smul,←hK]
  have hGI:Integrable (fun y:Plane=>RadialAreaCentroid.density
      (WienerRadialChart.radius hρ (coordinate hρ g)) y • kernel (x-a • y)) volume:=by
    rw [←hRows g]
    exact L.integrable_comp hb.1
  have hHI:Integrable (fun y:Plane=>RadialAreaCentroid.density
      (WienerRadialChart.radius hρ (coordinate hρ h)) y • kernel (x-a • y)) volume:=by
    rw [←hRows h]
    exact L.integrable_comp hb.2.1
  refine ⟨hGI,hHI,?_⟩
  rw [←hRows g,←hRows h,L.integral_comp_comm hb.1,L.integral_comp_comm hb.2.1,←map_sub]
  change ‖Complex.I*((∫y:Plane,RadialAreaCentroid.density
      (WienerRadialChart.radius hρ (coordinate hρ g)) y • inversePower 0 (x-a • y))-
    ∫y:Plane,RadialAreaCentroid.density
      (WienerRadialChart.radius hρ (coordinate hρ h)) y • inversePower 0 (x-a • y))‖≤_
  simpa only [norm_mul,Complex.norm_I,one_mul] using hb.2.2

end EulerLean.Patch.RadialKernelInnerCarrier

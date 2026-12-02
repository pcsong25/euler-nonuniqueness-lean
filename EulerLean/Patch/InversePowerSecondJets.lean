import EulerLean.Patch.RadialKernelJetDifference
import EulerLean.Foundation.KernelSecondOperator

/-!
# True full derivatives of the higher reciprocal kernel coefficients

Source printed48, the spatial orders in (5.14). These are genuine real
first and full second derivatives of the literal conjugate reciprocal
powers. A neighborhood identity of the actual first derivative precedes
the second jet. No canonical field derivative or transported estimate is
assumed or asserted here.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.InversePowerSecondJets
open Filter KernelGradient KernelSecondOperator RadialKernelJetDifference
open scoped Topology

private theorem const_div_four (c : Plane) {z : Plane} (hz : z≠0) :
    HasDerivAt (fun w : Plane=>c/w^4) (-4*c/z^5) z := by
  have h:=(((hasDerivAt_id z).pow 4).inv (pow_ne_zero 4 hz)).const_mul c
  convert! h using 1
  norm_num only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one]
  field_simp

theorem first_one {x : Plane} (hx : x≠0) :
    HasFDerivAt (inversePower 1) (antiLinear (-2/(star x)^3)) x := by
  convert! hasFDerivAt_conj_comp (hasDerivAt_const_div_sq 1 (star_ne_zero.mpr hx)) using 1
  norm_num

theorem first_two {x : Plane} (hx : x≠0) :
    HasFDerivAt (inversePower 2) (antiLinear (-3/(star x)^4)) x := by
  convert! hasFDerivAt_conj_comp (hasDerivAt_const_div_cube 1 (star_ne_zero.mpr hx)) using 1
  norm_num

theorem second_one {x : Plane} (hx : x≠0) :
    HasFDerivAt (fderiv ℝ (inversePower 1))
      (antiLinearMap.comp (antiLinear (6/(star x)^4))) x := by
  have hc : HasFDerivAt (fun z : Plane=>-2/(star z)^3)
      (antiLinear (6/(star x)^4)) x := by
    convert! hasFDerivAt_conj_comp (hasDerivAt_const_div_cube (-2) (star_ne_zero.mpr hx)) using 1
    norm_num
  have hh:=antiLinearMap.hasFDerivAt.comp x hc
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with z hz
  exact (first_one hz).fderiv

theorem second_two {x : Plane} (hx : x≠0) :
    HasFDerivAt (fderiv ℝ (inversePower 2))
      (antiLinearMap.comp (antiLinear (12/(star x)^5))) x := by
  have hc : HasFDerivAt (fun z : Plane=>-3/(star z)^4)
      (antiLinear (12/(star x)^5)) x := by
    convert! hasFDerivAt_conj_comp (const_div_four (-3) (star_ne_zero.mpr hx)) using 1
    norm_num
  have hh:=antiLinearMap.hasFDerivAt.comp x hc
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with z hz
  exact (first_two hz).fderiv

theorem norm_first_one {x : Plane} (hx : x≠0) :
    ‖fderiv ℝ (inversePower 1) x‖=2/‖x‖^3 := by
  rw [(first_one hx).fderiv,norm_antiLinear]
  norm_num [norm_div,norm_pow,norm_star]

theorem norm_first_two {x : Plane} (hx : x≠0) :
    ‖fderiv ℝ (inversePower 2) x‖=3/‖x‖^4 := by
  rw [(first_two hx).fderiv,norm_antiLinear]
  norm_num [norm_div,norm_pow,norm_star]

theorem norm_second_one {x : Plane} (hx : x≠0) :
    ‖fderiv ℝ (fderiv ℝ (inversePower 1)) x‖≤6/‖x‖^4 := by
  rw [(second_one hx).fderiv]
  calc
    _≤‖antiLinearMap‖*‖antiLinear (6/(star x)^4)‖:=ContinuousLinearMap.opNorm_comp_le _ _
    _≤1*‖antiLinear (6/(star x)^4)‖:=
      mul_le_mul_of_nonneg_right norm_antiLinearMap_le_one (norm_nonneg _)
    _=_:=by norm_num [norm_antiLinear,norm_div,norm_pow,norm_star]

theorem norm_second_two {x : Plane} (hx : x≠0) :
    ‖fderiv ℝ (fderiv ℝ (inversePower 2)) x‖≤12/‖x‖^5 := by
  rw [(second_two hx).fderiv]
  calc
    _≤‖antiLinearMap‖*‖antiLinear (12/(star x)^5)‖:=ContinuousLinearMap.opNorm_comp_le _ _
    _≤1*‖antiLinear (12/(star x)^5)‖:=
      mul_le_mul_of_nonneg_right norm_antiLinearMap_le_one (norm_nonneg _)
    _=_:=by norm_num [norm_antiLinear,norm_div,norm_pow,norm_star]

end EulerLean.Patch.InversePowerSecondJets

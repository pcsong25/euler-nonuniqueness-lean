import EulerLean.Vortex.OffsetErrors
import EulerLean.Vortex.NeighborComparison

/-!
# Relative internal point mean with the quiet offset factor

Source printed50, the internal point mean in (5.16). Change the offset
first at the triggered axes, then change the axes with the quiet offset
fixed. Exact reciprocal endpoint algebra retains that offset factor;
neither a receiver segment clearance nor a mean equation is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceCentroidVelocityDifference
open OffsetErrors

private theorem norm_symmetric_axis_change (x y ξ : Plane)
    (hxp : 1/2≤‖x+ξ‖) (hxm : 1/2≤‖x-ξ‖)
    (hyp : 1/2≤‖y+ξ‖) (hym : 1/2≤‖y-ξ‖) :
    ‖(kernel (x+ξ)-kernel (x-ξ))-(kernel (y+ξ)-kernel (y-ξ))‖≤
      32*‖ξ‖*‖x-y‖ := by
  have hn (z : Plane) (hz : 1/2≤‖z‖) : z≠0:=
    norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le hz)
  have hProd:=NeighborComparison.kernel_product_two_difference
    (by norm_num : (0:ℝ)<1/2) hxp hxm hyp hym
  have hP:‖kernel (x+ξ)*kernel (x-ξ)-kernel (y+ξ)*kernel (y-ξ)‖≤16*‖x-y‖:=
    hProd.trans_eq (by simp only [sub_self,norm_zero,mul_zero,add_zero];ring)
  change ‖NeighborComparison.symmetricDifference x ξ-NeighborComparison.symmetricDifference y ξ‖≤_
  rw [NeighborComparison.symmetricDifference_product (hn _ hxp) (hn _ hxm),
    NeighborComparison.symmetricDifference_product (hn _ hyp) (hn _ hym),←mul_sub,norm_mul]
  have hc:‖2*Complex.I*star ξ‖=2*‖ξ‖:=by norm_num [norm_mul]
  rw [hc]
  exact (mul_le_mul_of_nonneg_left hP (by positivity)).trans_eq (by ring)

private theorem norm_symmetric_offset_change (v ξ ζ : Plane)
    (hξp : 1/2≤‖v+ξ‖) (hξm : 1/2≤‖v-ξ‖)
    (hζp : 1/2≤‖v+ζ‖) (hζm : 1/2≤‖v-ζ‖) :
    ‖(kernel (v+ξ)-kernel (v-ξ))-(kernel (v+ζ)-kernel (v-ζ))‖≤8*‖ξ-ζ‖ := by
  have hp:=norm_kernel_sub_le (by norm_num : (0:ℝ)<1/2) hξp hζp
  have hm:=norm_kernel_sub_le (by norm_num : (0:ℝ)<1/2) hξm hζm
  norm_num at hp hm
  have hpn:‖kernel (v+ξ)-kernel (v+ζ)‖≤4*‖ξ-ζ‖:=by
    simpa only [add_sub_add_left_eq_sub,show (1/2:ℝ)^2=1/4 by norm_num,
      div_eq_mul_inv,one_div,inv_inv,one_mul,div_div,div_one,mul_comm] using hp
  have hmn:‖kernel (v-ξ)-kernel (v-ζ)‖≤4*‖ξ-ζ‖:=by
    simpa only [sub_sub_sub_cancel_left,norm_sub_rev ζ ξ,show (1/2:ℝ)^2=1/4 by norm_num,
      div_eq_mul_inv,one_div,inv_inv,one_mul,div_div,div_one,mul_comm] using hm
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hpn hmn).trans_eq (by ring))

/-- The actual signed point-field mean changes linearly in the offset
discrepancy; its axis discrepancy is multiplied by the QUIET offset. -/
theorem bound {ξ ζ z0 w0 z1 w1 : Plane}
    (hξ : ‖ξ‖≤1/16) (hζ : ‖ζ‖≤1/16)
    (hm0 : 3/4≤‖z0-w0‖) (hp0 : 3/4≤‖z0+w0‖)
    (hm1 : 3/4≤‖z1-w1‖) (hp1 : 3/4≤‖z1+w1‖) :
    ‖centroidVelocity ξ z0 w0-centroidVelocity ζ z1 w1‖≤
      8*‖ξ-ζ‖+32*‖ζ‖*(‖z0-z1‖+‖w0-w1‖) := by
  have hmξ:=offset_kernel_arguments hm0 hξ
  have hpξ:=offset_kernel_arguments hp0 hξ
  have hmζ:=offset_kernel_arguments hm0 hζ
  have hpζ:=offset_kernel_arguments hp0 hζ
  have hmζ1:=offset_kernel_arguments hm1 hζ
  have hpζ1:=offset_kernel_arguments hp1 hζ
  have hOffset:‖centroidVelocity ξ z0 w0-centroidVelocity ζ z0 w0‖≤8*‖ξ-ζ‖:=by
    have hM:=norm_symmetric_offset_change (z0-w0) ξ ζ hmξ.2.1 hmξ.2.2 hmζ.2.1 hmζ.2.2
    have hP:=norm_symmetric_offset_change (z0+w0) ξ ζ hpξ.2.1 hpξ.2.2 hpζ.2.1 hpζ.2.2
    rw [centroidVelocity_eq,centroidVelocity_eq,←sub_div,norm_div]
    norm_num only [Complex.norm_ofNat]
    have he (a b c d:Plane):-(a+b)-(-(c+d))=-((a-c)+(b-d)):=by module
    rw [he,norm_neg]
    have hh:=(norm_add_le _ _).trans (add_le_add hM hP)
    exact (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  have hAxes:‖centroidVelocity ζ z0 w0-centroidVelocity ζ z1 w1‖≤
      32*‖ζ‖*(‖z0-z1‖+‖w0-w1‖):=by
    have hM:=norm_symmetric_axis_change (z0-w0) (z1-w1) ζ hmζ.2.1 hmζ.2.2 hmζ1.2.1 hmζ1.2.2
    have hP:=norm_symmetric_axis_change (z0+w0) (z1+w1) ζ hpζ.2.1 hpζ.2.2 hpζ1.2.1 hpζ1.2.2
    have hMD:‖(z0-w0)-(z1-w1)‖≤‖z0-z1‖+‖w0-w1‖:=by
      rw [sub_sub_sub_comm]
      exact norm_sub_le _ _
    have hPD:‖(z0+w0)-(z1+w1)‖≤‖z0-z1‖+‖w0-w1‖:=by
      rw [add_sub_add_comm]
      exact norm_add_le _ _
    rw [centroidVelocity_eq,centroidVelocity_eq,←sub_div,norm_div]
    norm_num only [Complex.norm_ofNat]
    have he (a b c d:Plane):-(a+b)-(-(c+d))=-((a-c)+(b-d)):=by module
    rw [he,norm_neg]
    have hh:=(norm_add_le _ _).trans (add_le_add hM hP)
    have hM' :=mul_le_mul_of_nonneg_left hMD (by positivity : 0≤32*‖ζ‖)
    have hP' :=mul_le_mul_of_nonneg_left hPD (by positivity : 0≤32*‖ζ‖)
    exact (div_le_div_of_nonneg_right (hh.trans (add_le_add hM' hP'))
      (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  have hTri:=norm_sub_le_norm_sub_add_norm_sub (centroidVelocity ξ z0 w0)
    (centroidVelocity ζ z0 w0) (centroidVelocity ζ z1 w1)
  exact hTri.trans (add_le_add hOffset hAxes)

end EulerLean.Vortex.SourceCentroidVelocityDifference

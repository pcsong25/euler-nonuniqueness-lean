import EulerLean.Vortex.SourceSectionRadius

/-!
# Actual value bounds for the literal outgoing section radius

Source PDF pp.35--36,60--61: the section uses the actual product
R=2*norm(z)*norm(w) of the two labeled half separations. Differences of
those half separations are bounded by the finite configuration maximum
norm. A genuine product telescoping and the reverse triangle inequality
then bound the literal radius difference, including zero half axes.
Only the two half-axis bounds actually used in that orientation are
needed for the uniform 4*B estimate. No convex collision-free segment,
section derivative margin, evolved jet, phase or crossing is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceSectionRadiusBounds
open ConfigurationField SourceSectionRadius

theorem half_separation_difference_le (y z : Configuration) (i j : Fin 4) :
    ‖(y i-y j)/2-(z i-z j)/2‖≤‖y-z‖ := by
  have heq : (y i-y j)/2-(z i-z j)/2=((y i-z i)-(y j-z j))/2 := by ring
  rw [heq,norm_div]
  norm_num only [Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have hi : ‖y i-z i‖≤‖y-z‖:=norm_le_pi_norm (y-z) i
  have hj : ‖y j-z j‖≤‖y-z‖:=norm_le_pi_norm (y-z) j
  exact (norm_sub_le _ _).trans (by linarith only [hi,hj])

theorem radius_difference_le (y z : Configuration) :
    |radius y-radius z|≤
      2*(‖(y 0-y 1)/2‖+‖(z 2-z 3)/2‖)*‖y-z‖ := by
  have hp : |‖(y 0-y 1)/2‖-‖(z 0-z 1)/2‖|≤‖y-z‖:=
    (abs_norm_sub_norm_le _ _).trans (half_separation_difference_le y z 0 1)
  have hw : |‖(y 2-y 3)/2‖-‖(z 2-z 3)/2‖|≤‖y-z‖:=
    (abs_norm_sub_norm_le _ _).trans (half_separation_difference_le y z 2 3)
  calc
    _=2*|‖(y 0-y 1)/2‖*(‖(y 2-y 3)/2‖-‖(z 2-z 3)/2‖)+
        ‖(z 2-z 3)/2‖*(‖(y 0-y 1)/2‖-‖(z 0-z 1)/2‖)| := by
      rw [show radius y-radius z=
        2*(‖(y 0-y 1)/2‖*(‖(y 2-y 3)/2‖-‖(z 2-z 3)/2‖)+
          ‖(z 2-z 3)/2‖*(‖(y 0-y 1)/2‖-‖(z 0-z 1)/2‖)) by
            unfold radius Intrinsic.R;ring,abs_mul]
      norm_num
    _≤2*(‖(y 0-y 1)/2‖*|‖(y 2-y 3)/2‖-‖(z 2-z 3)/2‖|+
        ‖(z 2-z 3)/2‖*|‖(y 0-y 1)/2‖-‖(z 0-z 1)/2‖|) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
      simpa only [abs_mul,abs_norm] using abs_add_le
        (‖(y 0-y 1)/2‖*(‖(y 2-y 3)/2‖-‖(z 2-z 3)/2‖))
        (‖(z 2-z 3)/2‖*(‖(y 0-y 1)/2‖-‖(z 0-z 1)/2‖))
    _≤2*(‖(y 0-y 1)/2‖*‖y-z‖+‖(z 2-z 3)/2‖*‖y-z‖) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hp (norm_nonneg _))) (by norm_num)
    _=2*(‖(y 0-y 1)/2‖+‖(z 2-z 3)/2‖)*‖y-z‖ := by ring

theorem radius_difference_le_of_axis_bounds {B : ℝ} (y z : Configuration)
    (hp : ‖(y 0-y 1)/2‖≤B) (hw : ‖(z 2-z 3)/2‖≤B) :
    |radius y-radius z|≤4*B*‖y-z‖ := by
  exact (radius_difference_le y z).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hp,hw]) (norm_nonneg _))

end EulerLean.Vortex.SourceSectionRadiusBounds

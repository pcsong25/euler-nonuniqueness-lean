import EulerLean.Vortex.RefinedRemoteGradient

/-! Neutral-pair expansion with the actual current impulse.
Printed17--18,(2.18)--(2.19);41--44,(5.4)--(5.5).
The signed dipole is retained rather than set to zero. Both true pair
remainders use the same half-distance configuration and coefficient192.
This finite configuration statement supplies no patch or stage estimate.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.NonzeroImpulsePairExpansionHelper
open ConfigurationField SignedMoment KernelGradient GeneralPairs RemoteGradient

private theorem quadratic_with_current_impulse (x:Plane) (y:Configuration):
    quadratic x (y 0)+quadratic x (y 1)-quadratic x (y 2)-quadratic x (y 3)=
      antiLinear (-2*Complex.I*star (signedImpulse y)/(star x)^3)+
        leading x (secondMoment y):=by
  ext v
  simp only [quadratic,leading,momentCoefficient_secondMoment,antiLinear_apply,
    add_apply,sub_apply,signedImpulse_eq,
    star_add,star_sub,div_eq_mul_inv]
  ring

theorem current_impulse_pair_expansion {x:Plane}{D:ℝ}
    (hD:0<D) (hx:‖x‖=D) (y:Configuration) (hsize:∀i,‖y i‖≤D/2):
    let P:=antiLinear (-2*Complex.I*star (signedImpulse y)/(star x)^3)
    let Q:=thirdContraction x (secondMoment y)
    let G:=fderiv ℝ kernel (x-y 0)+fderiv ℝ kernel (x-y 1)-
      fderiv ℝ kernel (x-y 2)-fderiv ℝ kernel (x-y 3)
    let E:=192/D^5*(‖d₁ y‖*(‖m₁ y‖+‖d₁ y‖)^2+
      ‖d₂ y‖*(‖m₂ y‖+‖d₂ y‖)^2)
    quadratic x (y 0)+quadratic x (y 1)-quadratic x (y 2)-quadratic x (y 3)=P+Q ∧
    ‖G-(P+Q)‖≤E ∧ ‖P‖=2*‖signedImpulse y‖/D^3 ∧
    ‖G-Q‖≤2*‖signedImpulse y‖/D^3+E:=by
  dsimp only
  have hx0:x≠0:=norm_pos_iff.mp (hx ▸ hD)
  have hQuad:=quadratic_with_current_impulse x y
  rw [←thirdContraction_secondMoment hx0 y] at hQuad
  have h₁p:m₁ y+d₁ y/2=y 0:=by unfold m₁ d₁;ring
  have h₁m:m₁ y-d₁ y/2=y 2:=by unfold m₁ d₁;ring
  have h₂p:m₂ y+d₂ y/2=y 1:=by unfold m₂ d₂;ring
  have h₂m:m₂ y-d₂ y/2=y 3:=by unfold m₂ d₂;ring
  have hPair₁:=norm_gradient_remainder_pair_le hD hx
    (by rw [h₁p];exact hsize 0) (by rw [h₁m];exact hsize 2)
  have hPair₂:=norm_gradient_remainder_pair_le hD hx
    (by rw [h₂p];exact hsize 1) (by rw [h₂m];exact hsize 3)
  rw [h₁p,h₁m] at hPair₁
  rw [h₂p,h₂m] at hPair₂
  let R:Fin 4→Plane→L[ℝ]Plane:=fun i=>fderiv ℝ kernel (x-y i)-quadratic x (y i)
  have hExact:(fderiv ℝ kernel (x-y 0)+fderiv ℝ kernel (x-y 1)-
      fderiv ℝ kernel (x-y 2)-fderiv ℝ kernel (x-y 3))-
      (antiLinear (-2*Complex.I*star (signedImpulse y)/(star x)^3)+
        thirdContraction x (secondMoment y))=(R 0-R 2)+(R 1-R 3):=by
    rw [←hQuad]
    ext v
    simp only [R,add_apply,sub_apply]
    ring
  have hR:‖(fderiv ℝ kernel (x-y 0)+fderiv ℝ kernel (x-y 1)-
      fderiv ℝ kernel (x-y 2)-fderiv ℝ kernel (x-y 3))-
      (antiLinear (-2*Complex.I*star (signedImpulse y)/(star x)^3)+
        thirdContraction x (secondMoment y))‖≤
      192/D^5*(‖d₁ y‖*(‖m₁ y‖+‖d₁ y‖)^2+
        ‖d₂ y‖*(‖m₂ y‖+‖d₂ y‖)^2):=by
    rw [hExact]
    calc
      _≤‖R 0-R 2‖+‖R 1-R 3‖:=norm_add_le _ _
      _≤192*‖d₁ y‖*(‖m₁ y‖+‖d₁ y‖)^2/D^5+
          192*‖d₂ y‖*(‖m₂ y‖+‖d₂ y‖)^2/D^5:=add_le_add hPair₁ hPair₂
      _=_:=by ring
  have hP:‖antiLinear (-2*Complex.I*star (signedImpulse y)/(star x)^3)‖=
      2*‖signedImpulse y‖/D^3:=by
    norm_num [norm_antiLinear,norm_div,norm_mul,norm_pow,norm_star,hx]
  refine ⟨hQuad,hR,hP,?_⟩
  have hSplit:(fderiv ℝ kernel (x-y 0)+fderiv ℝ kernel (x-y 1)-
      fderiv ℝ kernel (x-y 2)-fderiv ℝ kernel (x-y 3))-
      thirdContraction x (secondMoment y)=
      antiLinear (-2*Complex.I*star (signedImpulse y)/(star x)^3)+
      ((fderiv ℝ kernel (x-y 0)+fderiv ℝ kernel (x-y 1)-
        fderiv ℝ kernel (x-y 2)-fderiv ℝ kernel (x-y 3))-
        (antiLinear (-2*Complex.I*star (signedImpulse y)/(star x)^3)+
          thirdContraction x (secondMoment y))):=by
    ext v
    simp only [add_apply,sub_apply]
    ring
  rw [hSplit]
  exact (norm_add_le _ _).trans (by rw [hP];exact add_le_add (le_refl _) hR)

end EulerLean.Vortex.NonzeroImpulsePairExpansionHelper

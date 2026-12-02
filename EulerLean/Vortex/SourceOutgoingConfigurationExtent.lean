import EulerLean.Vortex.SourceRigidResidual
import EulerLean.Vortex.GeneralPairs

/-!
# Actual outgoing configuration extent about its exterior reference

Source PDF41--42. Only the fixed reference has zero arithmetic mean.
Its pair separation bounds its two midpoint norms. Genuine summed
midpoint errors, with ONE common actual translation, then bound all
four actual labeled coordinates using their own pair lengths. No actual
zero impulse/mean, orbit, point ODE, phase or desired carrier is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceOutgoingConfigurationExtent
open ConfigurationField GeneralPairs

theorem bound {y z:Configuration} {a:Plane} {ε κ:ℝ}
    (hMean:SourceRigidResidual.mean z=0) (hQ:‖q z‖≤6*κ)
    (hD₁:‖d₁ y‖≤2) (hD₂:‖d₂ y‖≤2)
    (hMidpoint:‖m₁ y-a-m₁ z‖+‖m₂ y-a-m₂ z‖≤ε*κ) :
    ∀i:Fin 4,‖y i-a‖≤(3+ε)*κ+1 := by
  have hSum:z 0+z 1+z 2+z 3=0:=by
    have hh: (z 0+z 1+z 2+z 3)=(0:Plane)*4:=
      (div_eq_iff (by norm_num : (4:Plane)≠0)).mp hMean
    simpa only [zero_mul] using hh
  have hM: m₁ z+m₂ z=0:=by
    calc
      _=(z 0+z 1+z 2+z 3)/2:=by dsimp only [m₁,m₂];ring
      _=0:=by rw [hSum,zero_div]
  have h₁:m₁ z=q z/2:=by
    calc
      _=q z/2+(m₁ z+m₂ z)/2:=by dsimp only [q];ring
      _=q z/2:=by rw [hM,zero_div,add_zero]
  have h₂:m₂ z=-(q z/2):=by
    calc
      _=-(q z/2)+(m₁ z+m₂ z)/2:=by dsimp only [q];ring
      _=-(q z/2):=by rw [hM,zero_div,add_zero]
  have hz₁:‖m₁ z‖≤3*κ:=by rw [h₁,norm_div];norm_num;linarith only [hQ]
  have hz₂:‖m₂ z‖≤3*κ:=by rw [h₂,norm_neg,norm_div];norm_num;linarith only [hQ]
  have hErr₁:‖m₁ y-a-m₁ z‖≤ε*κ:=by linarith only [hMidpoint,norm_nonneg (m₂ y-a-m₂ z)]
  have hErr₂:‖m₂ y-a-m₂ z‖≤ε*κ:=by linarith only [hMidpoint,norm_nonneg (m₁ y-a-m₁ z)]
  have hm₁:‖m₁ y-a‖≤(3+ε)*κ:=by
    have hh:=norm_add_le (m₁ y-a-m₁ z) (m₁ z)
    rw [sub_add_cancel] at hh
    nlinarith only [hh,hErr₁,hz₁]
  have hm₂:‖m₂ y-a‖≤(3+ε)*κ:=by
    have hh:=norm_add_le (m₂ y-a-m₂ z) (m₂ z)
    rw [sub_add_cancel] at hh
    nlinarith only [hh,hErr₂,hz₂]
  have hd₁:‖d₁ y/2‖≤1:=by rw [norm_div];norm_num;linarith only [hD₁]
  have hd₂:‖d₂ y/2‖≤1:=by rw [norm_div];norm_num;linarith only [hD₂]
  have h0:y 0-a=(m₁ y-a)+d₁ y/2:=by dsimp only [m₁,d₁];ring
  have h2:y 2-a=(m₁ y-a)-d₁ y/2:=by dsimp only [m₁,d₁];ring
  have h1:y 1-a=(m₂ y-a)+d₂ y/2:=by dsimp only [m₂,d₂];ring
  have h3:y 3-a=(m₂ y-a)-d₂ y/2:=by dsimp only [m₂,d₂];ring
  intro i
  fin_cases i
  · change ‖y 0-a‖≤_
    rw [h0];exact (norm_add_le _ _).trans (add_le_add hm₁ hd₁)
  · change ‖y 1-a‖≤_
    rw [h1];exact (norm_add_le _ _).trans (add_le_add hm₂ hd₂)
  · change ‖y 2-a‖≤_
    rw [h2];exact (norm_sub_le _ _).trans (add_le_add hm₁ hd₁)
  · change ‖y 3-a‖≤_
    rw [h3];exact (norm_sub_le _ _).trans (add_le_add hm₂ hd₂)

end EulerLean.Vortex.SourceOutgoingConfigurationExtent

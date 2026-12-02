import EulerLean.Foundation.KernelReciprocalTaylor

/-! Inverse-four displacement on a genuine half-distance ball.
Source43--44: a finite coefficient estimate only. No covariance, field,
stage or later numerical payment is asserted here. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.PostQuadraticInverseFourDifference

theorem inverse_four_difference {a c:ℂ} {D:ℝ}
    (hD:0<D) (ha:‖a‖=D) (hc:‖c‖≤D/2):
    ‖1/(a-c)^4-1/a^4‖≤240*‖c‖/D^5:=by
  obtain ⟨ha0,hac,hLower⟩:=KernelReciprocalTaylor.half_distance_lower hD ha hc
  have hUpper:‖a-c‖≤2*D:=by
    have h:=norm_sub_le a c
    rw [ha] at h
    linarith
  have hPoly:‖a^3+a^2*(a-c)+a*(a-c)^2+(a-c)^3‖≤15*D^3:=by
    calc
      _≤(‖a^3‖+‖a^2*(a-c)‖)+‖a*(a-c)^2‖+‖(a-c)^3‖:=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _=D^3+D^2*‖a-c‖+D*‖a-c‖^2+‖a-c‖^3:=by
        simp only [norm_mul,norm_pow,ha]
      _≤D^3+D^2*(2*D)+D*(2*D)^2+(2*D)^3:=by
        gcongr
      _=15*D^3:=by ring
  have hExact:1/(a-c)^4-1/a^4=
      c*(a^3+a^2*(a-c)+a*(a-c)^2+(a-c)^3)/(a^4*(a-c)^4):=by
    field_simp [ha0,hac]
    ring
  rw [hExact]
  simp only [norm_div,norm_mul,norm_pow,ha]
  have hDen:D^4*(D/2)^4≤D^4*‖a-c‖^4:=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hD).le hLower 4) (by positivity)
  calc
    _≤(‖c‖*(15*D^3))/(D^4*(D/2)^4):=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hPoly (norm_nonneg c))
        (by positivity) hDen
    _=240*‖c‖/D^5:=by
      field_simp
      ring

end EulerLean.PostQuadraticInverseFourDifference

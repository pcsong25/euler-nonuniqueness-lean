import EulerLean.Foundation.KernelReciprocalTaylor

/-! Source44: finite cubic remainder needed AFTER the density quadrupole.
Only scalar rational algebra is proved here, not a covariance/field bound. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.KernelGradient.PostQuadraticCovarianceCubic

theorem inv_sq_cubic_remainder {a b:ℂ} (ha:a≠0) (hab:a-b≠0):
    1/(a-b)^2-1/a^2-2*b/a^3-3*b^2/a^4=
      b^3*(4*a-3*b)/(a^4*(a-b)^2):=by
  field_simp
  ring

theorem norm_inv_sq_cubic_remainder_le {a b:ℂ} {D:ℝ}
    (hD:0<D) (ha:‖a‖=D) (hb:‖b‖≤D/2):
    ‖1/(a-b)^2-1/a^2-2*b/a^3-3*b^2/a^4‖≤24*‖b‖^3/D^5:=by
  obtain ⟨ha0,hab,hLower⟩:=KernelReciprocalTaylor.half_distance_lower hD ha hb
  have hPoly:‖4*a-3*b‖≤6*D:=by
    have h:=norm_sub_le (4*a) (3*b)
    norm_num [norm_mul,ha] at h
    linarith
  rw [inv_sq_cubic_remainder ha0 hab]
  simp only [norm_div,norm_mul,norm_pow,ha]
  have hDen:D^4*(D/2)^2≤D^4*‖a-b‖^2:=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (half_pos hD).le hLower 2) (by positivity)
  calc
    _≤(‖b‖^3*(6*D))/(D^4*(D/2)^2):=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hPoly (by positivity)) (by positivity) hDen
    _=_:=by field_simp;ring

end EulerLean.KernelGradient.PostQuadraticCovarianceCubic

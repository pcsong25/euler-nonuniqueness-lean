import EulerLean.Scales.ExteriorClockCosts

/-!
# Exact physical clock for distance-weighted companion material costs

Source PDF p.32, the material companion factor in (4.5).
The c*d/2 source gap and c*d/8 Cauchy radius retain both the core-speed
cost and the exterior shear distance. The ORIGINAL identity tau*Gamma=d^2
and the proved hierarchy tau*h^beta<=1 give a bound
(16384/c^4)*(8/c)^m*m!/(tau^2*d^m), with no density peak or time input.
-/

noncomputable section
namespace EulerLean.Patch.SameIndexMaterialArithmetic

theorem scaled_companion_bound {Γ d c A τ:ℝ} (hd:0<d) (hc:0<c) (hc1:c≤1)
    (hτ:0<τ) (hClock:τ*A≤1) (hScale:τ*Γ=d^2) (m:ℕ):
    (m.factorial:ℝ)*(16*(8*Γ/(c*d))*Γ/(c*d/2)^3+
      16*(128*A)*Γ/(c*d/2)^2+48*Γ^2/(c*d/2)^4)/((c*d/2)/4)^m≤
      (16384/c^4)*(8/c)^m*(m.factorial:ℝ)/(τ^2*d^m):=by
  have hΓ:Γ=d^2/τ:=(eq_div_iff hτ.ne').mpr (by simpa only [mul_comm] using hScale)
  have hC2:c^2≤1:=pow_le_one₀ hc.le hc1
  have hAc:A*τ*c^2≤1:=mul_le_one₀ (by simpa only [mul_comm] using hClock) (sq_nonneg c) hC2
  have hExpr:16*(8*Γ/(c*d))*Γ/(c*d/2)^3+
      16*(128*A)*Γ/(c*d/2)^2+48*Γ^2/(c*d/2)^4=
      (1792+8192*(A*τ*c^2))/(c^4*τ^2):=by
    rw [hΓ]
    field_simp
    ring
  have hM:16*(8*Γ/(c*d))*Γ/(c*d/2)^3+
      16*(128*A)*Γ/(c*d/2)^2+48*Γ^2/(c*d/2)^4≤16384/(c^4*τ^2):=by
    rw [hExpr]
    exact div_le_div_of_nonneg_right (by linarith only [hAc]) (by positivity)
  calc
    _≤(m.factorial:ℝ)*(16384/(c^4*τ^2))/((c*d/2)/4)^m:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity)) (by positivity)
    _=_:=by
      rw [show (c*d/2)/4=c*d/8 by ring,div_pow,mul_pow,div_pow]
      field_simp

theorem hierarchy_companion_bound {q L c:ℝ} (hq:3≤q) (hL:0≤L) (hc:0<c) (hc1:c≤1)
    (n m:ℕ):
    (m.factorial:ℝ)*
      (16*(8*Scales.Gamma q L n/(c*Scales.d q L n))*Scales.Gamma q L n/(c*Scales.d q L n/2)^3+
      16*(128*Scales.h L^Scales.beta q)*Scales.Gamma q L n/(c*Scales.d q L n/2)^2+
      48*Scales.Gamma q L n^2/(c*Scales.d q L n/2)^4)/((c*Scales.d q L n/2)/4)^m≤
      (16384/c^4)*(8/c)^m*(m.factorial:ℝ)/((Scales.tau q L n)^2*(Scales.d q L n)^m):=by
  have hClock:Scales.tau q L n*Scales.h L^Scales.beta q≤1:=by
    rw [Scales.ExteriorClockCosts.gradient_instantaneous_clock_eq]
    have hh:Scales.h L^(2:ℝ)≤1:=by
      rw [Scales.h,←Real.exp_mul,Real.exp_le_one_iff]
      linarith only [hL]
    have hR:=Scales.ExteriorHierarchySums.radius_power_le_one hL (Scales.alpha_pos hq).le n
    exact mul_le_one₀ hh (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le hR
  exact scaled_companion_bound (Scales.d_pos q L n) hc hc1 (Scales.tau_pos q L n)
    hClock
    (by rw [Scales.tau];field_simp [(Scales.Gamma_pos q L n).ne']) m

end EulerLean.Patch.SameIndexMaterialArithmetic

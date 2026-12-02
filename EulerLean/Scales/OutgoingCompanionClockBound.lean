import EulerLean.Scales.ExteriorClockCosts

/-!
# Uniform original-clock bound for the outgoing companion coefficient

Source PDF23,25,31--32. The ORIGINAL hierarchy identity
tau_n*h^beta=h^2*R_n^alpha gives a positive coefficient at most ONE for
every index at the SAME fixed q>=3,L>=0. No cutoff, flow, time, variance
constant or additional large-L choice enters. The scalar corollary
replaces only that coefficient in the literal outgoing material cap;
it supplies no actual field cap, integrability or concentration claim.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.OutgoingCompanionClockBound

theorem bound {q L:ℝ} (hq:3≤q) (hL:0≤L) (n:ℕ) :
    0<tau q L n*h L^beta q ∧ tau q L n*h L^beta q≤1 := by
  refine ⟨mul_pos (tau_pos q L n) (Real.rpow_pos_of_pos (h_pos L) _),?_⟩
  rw [ExteriorClockCosts.gradient_instantaneous_clock_eq]
  have hh:h L^(2:ℝ)≤1:=by
    rw [h,←Real.exp_mul,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (by norm_num)
  exact mul_le_one₀ hh (Real.rpow_pos_of_pos (R_pos L n) _).le
    (ExteriorHierarchySums.radius_power_le_one hL (alpha_pos hq).le n)

/-- Only the middle coefficient changes; reciprocal squares are nonnegative
even at D=0. No sign assumption on the identical ap-dependent terms is needed. -/
theorem material_coefficient_le {q L:ℝ} (hq:3≤q) (hL:0≤L) (n:ℕ) (ap D:ℝ) :
    6144/ap*((D^3)⁻¹)+16384*(tau q L n*h L^beta q)*((D^2)⁻¹)+1536*((D^4)⁻¹)≤
      6144/ap*((D^3)⁻¹)+16384*((D^2)⁻¹)+1536*((D^4)⁻¹) := by
  have hTerm:16384*(tau q L n*h L^beta q)*((D^2)⁻¹)≤16384*((D^2)⁻¹):=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bound hq hL n).2 (by norm_num:0≤(16384:ℝ)))
      (inv_nonneg.mpr (sq_nonneg D))
  exact add_le_add (add_le_add le_rfl hTerm) le_rfl

end EulerLean.Scales.OutgoingCompanionClockBound

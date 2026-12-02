import EulerLean.Patch.HierarchyMaterialArithmetic

/-!
# Half-gap Cauchy arithmetic for actual material integrals

Source PDF p.32, the remote material-integral prerequisite of (4.5).
The already proved self/nonself cancellation bound, evaluated on the
half-gap receiving ball, is bounded by the SAME three source summands.
The true Cauchy radius ell/8 gives 8^m*m!/d^m when d<=ell.
No velocity, analytic or material-derivative estimate is assumed here.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyMaterialAllOrderArithmetic

theorem half_gap_bound {Γ vn vk A ell c:ℝ} (hell:0<ell)
    (hc:0<c) (hc1:c≤1):
    16*((128/c)*(vn+vk+A*ell))*Γ/(ell/2)^3+48*Γ^2/(ell/2)^4≤
      (16384/c)*(Γ^2/ell^4+Γ*(vn+vk)/ell^3+A*Γ/ell^2):=by
  have h768:(768:ℝ)≤16384/c:=by
    apply (le_div_iff₀ hc).mpr
    nlinarith only [hc1]
  have hSelf:768*(Γ^2/ell^4)≤(16384/c)*(Γ^2/ell^4):=
    mul_le_mul_of_nonneg_right h768 (div_nonneg (sq_nonneg Γ) (pow_nonneg hell.le 4))
  calc
    _=(16384/c)*(Γ*(vn+vk)/ell^3+A*Γ/ell^2)+768*(Γ^2/ell^4):=by
      field_simp
      ring
    _≤(16384/c)*(Γ*(vn+vk)/ell^3+A*Γ/ell^2)+(16384/c)*(Γ^2/ell^4):=
      add_le_add le_rfl hSelf
    _=_:=by ring

theorem cauchy_gap_bound {Γ vn vk A ell c d:ℝ} (hc:0<c) (hc1:c≤1)
    (hd:0<d) (hde:d≤ell) (hΓ:0≤Γ) (hvn:0≤vn) (hvk:0≤vk) (hA:0≤A) (m:ℕ):
    (m.factorial:ℝ)*(16*((128/c)*(vn+vk+A*ell))*Γ/(ell/2)^3+
      48*Γ^2/(ell/2)^4)/((ell/2)/4)^m≤
      ((16384/c)*8^m*(m.factorial:ℝ)/d^m)*
        (Γ^2/ell^4+Γ*(vn+vk)/ell^3+A*Γ/ell^2):=by
  have hell:0<ell:=hd.trans_le hde
  let F:=Γ^2/ell^4+Γ*(vn+vk)/ell^3+A*Γ/ell^2
  have hF:0≤F:=by dsimp only [F];positivity
  have hb:=half_gap_bound (Γ:=Γ) (vn:=vn) (vk:=vk) (A:=A) hell hc hc1
  calc
    _≤(m.factorial:ℝ)*((16384/c)*F)/((ell/2)/4)^m:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
    _=((16384/c)*8^m*(m.factorial:ℝ)*F)/ell^m:=by
      rw [show (ell/2)/4=ell/8 by ring,div_pow]
      field_simp
    _≤((16384/c)*8^m*(m.factorial:ℝ)*F)/d^m:=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hd.le hde m)
    _=_:=by dsimp only [F];ring

end EulerLean.Patch.HierarchyMaterialAllOrderArithmetic

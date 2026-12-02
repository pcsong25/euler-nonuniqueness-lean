import EulerLean.Patch.MaterialExteriorHierarchySums

/-!
# Half-gap material estimate with the fixed stage-separation factor

Source: PDF pages 31--32, the first inequality of (4.3). Cross-index
separation is ell/2; same-index pole gaps may be only c times the core
radius, for a fixed 0<c<=1. The true self-cancellation cost and nonself
cost then fit the ORIGINAL three summands with one factor 2048/c.
The factor is independent of index and cutoff. No relative velocity,
material derivative or PDE estimate is supplied by this scalar lemma.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyMaterialArithmetic

theorem half_gap_bound {Γ vn vk A ell c:ℝ} (hell:0<ell)
    (hc:0<c) (hc1:c≤1):
    2*((128/c)*(vn+vk+A*ell))*Γ/(ell/2)^3+3*Γ^2/(ell/2)^4≤
      (2048/c)*(Γ^2/ell^4+Γ*(vn+vk)/ell^3+A*Γ/ell^2):=by
  have h48:(48:ℝ)≤2048/c:=by
    apply (le_div_iff₀ hc).mpr
    nlinarith only [hc1]
  have hSelf:48*(Γ^2/ell^4)≤(2048/c)*(Γ^2/ell^4):=
    mul_le_mul_of_nonneg_right h48 (div_nonneg (sq_nonneg Γ) (pow_nonneg hell.le 4))
  calc
    _=(2048/c)*(Γ*(vn+vk)/ell^3+A*Γ/ell^2)+48*(Γ^2/ell^4):=by
      field_simp
      ring
    _≤(2048/c)*(Γ*(vn+vk)/ell^3+A*Γ/ell^2)+(2048/c)*(Γ^2/ell^4):=
      add_le_add le_rfl hSelf
    _=_:=by ring

end EulerLean.Patch.HierarchyMaterialArithmetic

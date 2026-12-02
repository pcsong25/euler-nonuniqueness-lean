import EulerLean.Patch.DistanceWeightedMaterialRate

/-!
# Actual signed material row with the observer-centroid distance retained

Source PDF31--32,41--42. The ordinary geometric relative-speed inputs
retain the source distance until genuine D2K decay. Existing dominated
integration gives the exterior row L1; genuine self antisymmetry gives
the self row L1 and3*TV^2/ell^4 without Gamma/core speed. These precede
the actual material row L1 and literal exterior-minus-self identity.

This is static signed-kernel calculus, not an actual time derivative,
companion geometry producer or stopped material-budget theorem.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ObserverWeightedMaterialRate
open MeasureTheory Euler ExteriorMaterialRate
open scoped ENNReal

theorem bound {ω:Plane→ℝ} {x b v:Plane} {u w:Plane→Plane} {ell B A:ℝ}
    (h1:MemLp ω 1 volume) (hTop:MemLp ω ⊤ volume)
    (hw:AEStronglyMeasurable w volume) (hell:0<ell) (hB:0≤B) (hA:0≤A)
    (hgap:∀ᵐy∂(volume:Measure Plane),ω y≠0→ell≤‖x-y‖)
    (hrel:∀ᵐy∂(volume:Measure Plane),ω y≠0→‖v-w y‖≤B+A*‖b-y‖)
    (hDistance:∀ᵐy∂(volume:Measure Plane),ω y≠0→‖b-y‖≤4*‖x-y‖)
    (hfield:∀ᵐy∂(volume:Measure Plane),ω y≠0→u y=canonicalVelocity ω y+w y) :
    Integrable (exteriorDensity ω x v w) volume ∧
      Integrable (ExteriorGradientSelfInteraction.selfDensity ω x) volume ∧
      Integrable (materialDensity ω x v u) volume ∧
      (∫y,materialDensity ω x v u y)=(∫y,exteriorDensity ω x v w y)-
        ∫y,ExteriorGradientSelfInteraction.selfDensity ω x y ∧
      ‖∫y,materialDensity ω x v u y‖≤
        2*B*(∫y,‖ω y‖)/ell^3+8*A*(∫y,‖ω y‖)/ell^2+3*(∫y,‖ω y‖)^2/ell^4 := by
  have hWeighted:∀ᵐy∂(volume:Measure Plane),ω y≠0→‖v-w y‖≤B+(4*A)*‖x-y‖:=by
    filter_upwards [hrel,hDistance] with y hy hd hn
    exact (hy hn).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (hd hn) hA)).trans_eq
      (by rw [←mul_assoc,mul_comm A 4]))
  have hFour:0≤4*A:=mul_nonneg (by norm_num) hA
  have hExterior:=DistanceWeightedMaterialRate.exterior_bound h1 hw hell hB hFour hgap hWeighted
  have hSelf:=ExteriorGradientSelfInteraction.norm_integral_self_le h1 hTop hell hgap
  have hMaterial:=DistanceWeightedMaterialRate.material_split_bound h1 hTop hw hell hB hFour hgap hWeighted hfield
  refine ⟨hExterior.1,hSelf.1,hMaterial.1,hMaterial.2.1,?_⟩
  exact hMaterial.2.2.trans_eq (by
    rw [←mul_assoc (2:ℝ) 4 A]
    norm_num only [show (2:ℝ)*4=8 by norm_num])

end EulerLean.Patch.ObserverWeightedMaterialRate

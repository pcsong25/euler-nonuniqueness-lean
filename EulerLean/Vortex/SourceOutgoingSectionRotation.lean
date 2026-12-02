import EulerLean.Vortex.RotationNormalization

/-!
# The fixed labeled rotation between two states on the same outgoing section

Source PDF18,60--61. Two genuine states on A=1,V=0 with positive C
and the same R have the same axis norm squares and signed complex
cross-product. Their positive-axis ratio is therefore one unit circle
element rotating BOTH original labeled axes exactly. Positive C fixes
the oriented branch; no reflected state or label permutation is chosen.

This is static. Both states are already supplied, including the fixed
outgoing state from the retained full Proposition2.4 witness. No orbit
is selected, no deformed patch state is assigned those invariants, and
no time shift, ODE, physical phase change or entry-error bound is claimed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceOutgoingSectionRotation
open Intrinsic RotationNormalization

theorem exists_rotation {x v : VortexState}
    (hx : x∈collisionFree) (hv : v∈collisionFree)
    (hAx : A x.1 x.2=1) (hAv : A v.1 v.2=1)
    (hVx : ActualSaddle.V x.1 x.2=0) (hVv : ActualSaddle.V v.1 v.2=0)
    (hCx : 0<C x.1 x.2) (hCv : 0<C v.1 v.2)
    (hR : R x.1 x.2=R v.1 v.2) :
    ∃ q : Circle, (q : Plane)=x.1/v.1 ∧ rotateState q v=x ∧
      ∀ p : Circle, rotateState p v=x → p=q := by
  have hS : S x.1 x.2=S v.1 v.2 := by
    rw [Outgoing.S_eq_sqrt hAx,Outgoing.S_eq_sqrt hAv,hR]
  have hSq : Complex.normSq x.1=Complex.normSq v.1 ∧
      Complex.normSq x.2=Complex.normSq v.2 := by
    have hAeq := hAx.trans hAv.symm
    change Complex.normSq x.1-Complex.normSq x.2=
      Complex.normSq v.1-Complex.normSq v.2 at hAeq
    change Complex.normSq x.1+Complex.normSq x.2=
      Complex.normSq v.1+Complex.normSq v.2 at hS
    constructor <;>linarith only [hAeq,hS]
  have hNorm : ‖x.1‖=‖v.1‖ :=
    (sq_eq_sq₀ (norm_nonneg x.1) (norm_nonneg v.1)).mp
      (by simpa only [Complex.normSq_eq_norm_sq] using hSq.1)
  have hB : B x.1 x.2=B v.1 v.2 := by
    rw [Outgoing.B_eq_R_sub_one hx.1 hx.2.1 hAx hVx,
      Outgoing.B_eq_R_sub_one hv.1 hv.2.1 hAv hVv,hR]
  have hC : C x.1 x.2=C v.1 v.2 := by
    rw [Outgoing.C_eq_sqrt hx.1 hx.2.1 hAx hVx hCx,
      Outgoing.C_eq_sqrt hv.1 hv.2.1 hAv hVv hCv,hR]
  have hCross : x.1*star x.2=v.1*star v.2 := by
    apply Complex.ext
    · exact mul_left_cancel₀ (two_ne_zero : (2:ℝ)≠0) hB
    · exact mul_left_cancel₀ (two_ne_zero : (2:ℝ)≠0) hC
  have hRatio : ‖x.1/v.1‖=1 := by
    rw [norm_div,hNorm,div_self (norm_ne_zero_iff.mpr hv.1)]
  let q : Circle := ⟨x.1/v.1,mem_sphere_zero_iff_norm.mpr hRatio⟩
  have hqz : rotation q v.1=x.1 := by
    change (x.1/v.1)*v.1=x.1
    exact div_mul_cancel₀ _ hv.1
  have hqw : rotation q v.2=x.2 := by
    have hh := (cross_rotation q v.1 v.2).trans hCross.symm
    rw [hqz] at hh
    exact star_injective (mul_left_cancel₀ hx.1 hh)
  refine ⟨q,rfl,Prod.ext hqz hqw,?_⟩
  intro p hp
  apply Circle.ext
  apply mul_right_cancel₀ hv.1
  have hpz := congrArg Prod.fst hp
  change (p:Plane)*v.1=x.1 at hpz
  change (p:Plane)*v.1=(q:Plane)*v.1
  exact hpz.trans hqz.symm

end EulerLean.Vortex.SourceOutgoingSectionRotation

import EulerLean.Patch.SourceExteriorNormRegularity
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Actual spatial and material core scaling

Source PDF p.85, (7.12) and (7.17). The literal velocity is
U(zeta,z)=eta V(eta^2 zeta,b(eta^2 zeta)+eta z). Its actual spatial
Frechet differential has the factor eta^2; differentiating that actual
gradient in core time gives eta^4 times the material spatial Jacobian.
The center enters only through its genuine first derivative.

The unconditional spatial-fderiv identity uses primary affine/scalar
change-of-variable lemmas, including their zero-scalar case. Genuine
HasFDerivAt and HasDerivAt certificates are proved separately, and local
joint smoothness discharges their field hypotheses. No global field
extension, second center derivative, rotation, coefficient interchange,
or analytic-patch/Euler existence claim occurs here.
-/

noncomputable section
namespace EulerLean.Patch.ExteriorCoreScaling
open Set MaterialStreamHessian SourceExteriorNormRegularity

def point (η : ℝ) (b : ℝ → Plane) (ζ : ℝ) (z : Plane) : ℝ × Plane :=
  (η ^ 2 * ζ, b (η ^ 2 * ζ) + η • z)

def velocity (η : ℝ) (V : ℝ → Plane → Plane) (b : ℝ → Plane) (ζ : ℝ) (z : Plane) : Plane :=
  η • V (η ^ 2 * ζ) (b (η ^ 2 * ζ) + η • z)

theorem fderiv_velocity (η : ℝ) (V : ℝ → Plane → Plane) (b : ℝ → Plane) (ζ : ℝ) (z : Plane) :
    fderiv ℝ (velocity η V b ζ) z =
      η ^ 2 • spatialJacobian (Function.uncurry V) (point η b ζ z) := by
  change fderiv ℝ (η • (fun x : Plane => V (η ^ 2 * ζ) (b (η ^ 2 * ζ) + η • x))) z = _
  rw [fderiv_const_smul_field]
  change η • fderiv ℝ (fun x : Plane =>
    (fun y : Plane => V (η ^ 2 * ζ) (b (η ^ 2 * ζ) + y)) (η • x)) z = _
  rw [fderiv_comp_smul (𝕜 := ℝ) (f := fun y : Plane => V (η ^ 2 * ζ) (b (η ^ 2 * ζ) + y)) η,
    fderiv_comp_add_left, smul_smul]
  simp only [pow_two, spatialJacobian, point, Function.uncurry_apply_pair]

theorem hasFDerivAt_velocity (η : ℝ) (V : ℝ → Plane → Plane) (b : ℝ → Plane)
    (ζ : ℝ) (z : Plane) {D : Plane →L[ℝ] Plane}
    (hV : HasFDerivAt (V (η ^ 2 * ζ)) D (b (η ^ 2 * ζ) + η • z)) :
    HasFDerivAt (velocity η V b ζ) (η ^ 2 • D) z := by
  have ha := (hasFDerivAt_const (𝕜 := ℝ) (b (η ^ 2 * ζ)) z).add
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul η)
  have hd := (hV.comp z ha).const_smul η
  convert! hd using 1
  ext v
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, zero_add, map_smul, smul_smul, pow_two]

theorem fderiv_velocity_sub_constant (η : ℝ) (V : ℝ → Plane → Plane) (b : ℝ → Plane)
    (ζ : ℝ) (z c : Plane) :
    fderiv ℝ (fun x => velocity η V b ζ x - c) z =
      η ^ 2 • spatialJacobian (Function.uncurry V) (point η b ζ z) := by
  rw [fderiv_sub_const, fderiv_velocity]

theorem hasDerivAt_point (η : ℝ) (b : ℝ → Plane) (ζ : ℝ) (z b' : Plane)
    (hb : HasDerivAt b b' (η ^ 2 * ζ)) :
    HasDerivAt (fun s => point η b s z) (η ^ 2 • ((1 : ℝ), b')) ζ := by
  have ht : HasDerivAt (fun s : ℝ => η ^ 2 * s) (η ^ 2) ζ := by
    convert! (hasDerivAt_id ζ).const_mul (η ^ 2) using 1
    simp only [mul_one]
  have hd := ht.prodMk ((hb.scomp ζ ht).add_const (η • z))
  convert! hd using 1
  simp only [Prod.smul_mk, smul_eq_mul, mul_one]

theorem hasDerivAt_fderiv_velocity (η : ℝ) (V : ℝ → Plane → Plane) (b : ℝ → Plane)
    (ζ : ℝ) (z b' : Plane) {L : (ℝ × Plane) →L[ℝ] (Plane →L[ℝ] Plane)}
    (hJ : HasFDerivAt (spatialJacobian (Function.uncurry V)) L (point η b ζ z))
    (hb : HasDerivAt b b' (η ^ 2 * ζ)) :
    HasDerivAt (fun s => fderiv ℝ (velocity η V b s) z) (η ^ 4 • L (1, b')) ζ := by
  simp_rw [fderiv_velocity]
  have hd := HasDerivAt.const_smul (η ^ 2)
    (hJ.comp_hasDerivAt ζ (hasDerivAt_point η b ζ z b' hb))
  convert! hd using 1
  rw [map_smul, smul_smul]
  congr 1
  ring

theorem norm_fderiv_velocity_le (η : ℝ) (V : ℝ → Plane → Plane) (b : ℝ → Plane)
    (ζ : ℝ) (z : Plane) {A : ℝ}
    (hA : ‖spatialJacobian (Function.uncurry V) (point η b ζ z)‖ ≤ A) :
    ‖fderiv ℝ (velocity η V b ζ) z‖ ≤ η ^ 2 * A := by
  rw [fderiv_velocity, norm_smul, Real.norm_of_nonneg (sq_nonneg η)]
  exact mul_le_mul_of_nonneg_left hA (sq_nonneg η)

theorem norm_deriv_fderiv_velocity_le (η : ℝ) (V : ℝ → Plane → Plane) (b : ℝ → Plane)
    (ζ : ℝ) (z b' : Plane) {L : (ℝ × Plane) →L[ℝ] (Plane →L[ℝ] Plane)} {B : ℝ}
    (hJ : HasFDerivAt (spatialJacobian (Function.uncurry V)) L (point η b ζ z))
    (hb : HasDerivAt b b' (η ^ 2 * ζ)) (hB : ‖L (1, b')‖ ≤ B) :
    ‖deriv (fun s => fderiv ℝ (velocity η V b s) z) ζ‖ ≤ η ^ 4 * B := by
  rw [(hasDerivAt_fderiv_velocity η V b ζ z b' hJ hb).deriv,
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ η ^ 4)]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

theorem jets_of_contDiffOn (η : ℝ) (V : ℝ → Plane → Plane) (b : ℝ → Plane)
    (ζ : ℝ) (z b' : Plane) {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S) (hp : point η b ζ z ∈ S)
    (hb : HasDerivAt b b' (η ^ 2 * ζ)) :
    HasFDerivAt (velocity η V b ζ)
        (η ^ 2 • spatialJacobian (Function.uncurry V) (point η b ζ z)) z ∧
      HasDerivAt (fun s => fderiv ℝ (velocity η V b s) z)
        (η ^ 4 • materialJacobian (Function.uncurry V) b' (point η b ζ z)) ζ := by
  have hdV := ((hV.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hslice := hdV.comp (point η b ζ z).2
    ((hasFDerivAt_const (point η b ζ z).1 (point η b ζ z).2).prodMk
      (hasFDerivAt_id (point η b ζ z).2))
  have hJ := (((contDiffOn_spatialJacobian hS hV).contDiffAt (hS.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt
  exact ⟨hasFDerivAt_velocity η V b ζ z hslice.differentiableAt.hasFDerivAt,
    hasDerivAt_fderiv_velocity η V b ζ z b' hJ hb⟩

theorem norm_bounds_of_contDiffOn (η : ℝ) (V : ℝ → Plane → Plane) (b : ℝ → Plane)
    (ζ : ℝ) (z b' : Plane) {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S) (hp : point η b ζ z ∈ S)
    (hb : HasDerivAt b b' (η ^ 2 * ζ)) {A B : ℝ}
    (hA : ‖spatialJacobian (Function.uncurry V) (point η b ζ z)‖ ≤ A)
    (hB : ‖materialJacobian (Function.uncurry V) b' (point η b ζ z)‖ ≤ B) :
    ‖fderiv ℝ (velocity η V b ζ) z‖ ≤ η ^ 2 * A ∧
      ‖deriv (fun s => fderiv ℝ (velocity η V b s) z) ζ‖ ≤ η ^ 4 * B := by
  have hj := jets_of_contDiffOn η V b ζ z b' hS hV hp hb
  refine ⟨norm_fderiv_velocity_le η V b ζ z hA, ?_⟩
  rw [hj.2.deriv, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ η ^ 4)]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

end EulerLean.Patch.ExteriorCoreScaling

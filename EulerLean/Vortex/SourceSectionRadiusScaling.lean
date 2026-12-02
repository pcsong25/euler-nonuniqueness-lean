import EulerLean.Vortex.SourceSectionRadius

/-!
# Exact physical scaling of the manuscript's outgoing radius

Source PDF pp.35--36,60--61: normalized centered half axes use the
original positive spatial scale d; the physical section is d^2*Rout.
The literal product radius is homogeneous of degree two for every real
scale, including zero and negative scales. Common translation cancels
exactly. Inverse normalization and the genuine nonzero-scale section
equivalence are proved algebraically without a trajectory, derivative,
crossing, phase, support or Euler hypothesis.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceSectionRadiusScaling
open ConfigurationField SourceSectionRadius

theorem radius_smul (d : ℝ) (y : Configuration) :
    radius (fun i => d • y i)=d^2*radius y := by
  have hHalf (i j : Fin 4) :
      (d • y i-d • y j)/2=d • ((y i-y j)/2) := by
    rw [←smul_sub,smul_div_assoc]
  simp only [radius,Intrinsic.R,hHalf,norm_smul,Real.norm_eq_abs]
  calc
    _=|d|^2*(2*‖(y 0-y 1)/2‖*‖(y 2-y 3)/2‖) := by ring
    _=d^2*(2*‖(y 0-y 1)/2‖*‖(y 2-y 3)/2‖) := by rw [sq_abs]

theorem radius_affine (d : ℝ) (c : Plane) (y : Configuration) :
    radius (fun i => c+d • y i)=d^2*radius y := by
  rw [radius_translation,radius_smul]

theorem radius_sub_const (c : Plane) (y : Configuration) :
    radius (fun i => y i-c)=radius y := by
  simpa only [sub_eq_add_neg,add_comm] using radius_translation (-c) y

theorem radius_normalized (d : ℝ) (c : Plane) (y : Configuration) :
    radius (fun i => d⁻¹ • (y i-c))=(d^2)⁻¹*radius y := by
  rw [radius_smul,radius_sub_const,inv_pow]

theorem normalized_section_iff {d R : ℝ} (hd : d≠0) (c : Plane) (y : Configuration) :
    radius (fun i => d⁻¹ • (y i-c))=R ↔ radius y=d^2*R := by
  rw [radius_normalized]
  constructor
  · intro h
    calc
      radius y=d^2*((d^2)⁻¹*radius y) := by rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hd),one_mul]
      _=d^2*R := by rw [h]
  · intro h
    rw [h,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hd),one_mul]

end EulerLean.Vortex.SourceSectionRadiusScaling

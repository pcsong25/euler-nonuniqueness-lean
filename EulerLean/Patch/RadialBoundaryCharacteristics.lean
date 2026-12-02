/-
The genuine kinematics connecting a radial normal equation to boundary
characteristics. The actual orthonormal e,Je decomposition determines the
angular speed <Je,W>/R. With a genuine joint radius differential and an
actual angular characteristic jet, the full moving boundary has derivative
W, not merely its normal component. No angular-flow existence, joint
radius regularity, transport or no-crossing property is assumed as a
conclusion; these remain separate applications to the analytic contour.
-/
import EulerLean.Patch.RadialNormalProjection

noncomputable section
namespace EulerLean.Patch.RadialBoundaryCharacteristics
open Euler RadialNormalProjection

theorem unit_decomposition {e : Plane} (he : ‖e‖=1) (W : Plane) :
    inner ℝ e W • e+inner ℝ (perp e) W • perp e=W := by
  have hh := real_inner_self_eq_norm_sq e
  rw [inner_coordinates,he,one_pow] at hh
  apply Complex.ext
  · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul,inner_coordinates,perp_re,perp_im]
    linear_combination W.re*hh
  · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul,inner_coordinates,perp_re,perp_im]
    linear_combination W.im*hh

theorem normal_rate_decomposition {e : Plane} (he : ‖e‖=1) {R : ℝ} (hR : R≠0) (s : ℝ) (W : Plane) :
    inner ℝ (normal R s e) W • e+
      (inner ℝ (perp e) W/R) • (R • perp e+s • e)=W := by
  let A := inner ℝ e W
  let B := inner ℝ (perp e) W
  have hmul : (B/R)*R=B := div_mul_cancel₀ B hR
  have hsum : (A-s/R*B)+(B/R)*s=A := by field_simp [hR];ring
  rw [normal,inner_sub_left,real_inner_smul_left]
  change (A-s/R*B) • e+(B/R) • (R • perp e+s • e)=W
  calc
    _ = ((A-s/R*B)+(B/R)*s) • e+((B/R)*R) • perp e := by module
    _ = A • e+B • perp e := by rw [hsum,hmul]
    _ = W := unit_decomposition he W

theorem hasDerivAt_boundary {R : ℝ×ℝ→ℝ} {angle : ℝ→ℝ} {t : ℝ}
    {D : (ℝ×ℝ) →L[ℝ] ℝ} (hD : HasFDerivAt R D (t,angle t))
    (hR : R (t,angle t)≠0) (W : Plane)
    (hRate : D (1,0)=inner ℝ
      (normal (R (t,angle t)) (D (0,1)) (kernelCircle 1 (angle t))) W)
    (hAngle : HasDerivAt angle
      (inner ℝ (perp (kernelCircle 1 (angle t))) W/R (t,angle t)) t) :
    HasDerivAt (fun s=>R (s,angle s) • kernelCircle 1 (angle s)) W t := by
  let e := kernelCircle 1 (angle t)
  let q := inner ℝ (perp e) W/R (t,angle t)
  have he : ‖e‖=1 := by simp only [e,norm_kernelCircle_eq_abs,abs_one]
  have hp : (1,q)=(1,0)+q • ((0,1):ℝ×ℝ) := by ext <;> simp
  have hDR : D (1,q)=D (1,0)+q*D (0,1) := by rw [hp,map_add,map_smul,smul_eq_mul]
  have hpair := (hasDerivAt_id t).prodMk hAngle
  have hRad := hD.comp_hasDerivAt t hpair
  have hCirc := (hasDerivAt_kernelCircle 1 (angle t)).scomp t hAngle
  have hh := hRad.smul hCirc
  apply hh.congr_deriv
  change R (t,angle t) • (q • perp e)+D (1,q) • e=W
  calc
    _ = inner ℝ (normal (R (t,angle t)) (D (0,1)) e) W • e+
        q • (R (t,angle t) • perp e+D (0,1) • e) := by rw [hDR,hRate];module
    _ = W := normal_rate_decomposition he hR (D (0,1)) W

end EulerLean.Patch.RadialBoundaryCharacteristics

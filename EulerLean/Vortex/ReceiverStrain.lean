import EulerLean.Vortex.ReceiverLeading
import EulerLean.Vortex.ActualSaddle

/-!
# The actual expanding-coordinate differential of an affine receiver strain

Source: Proposition 2.4, (2.24), original PDF p.19. The positive labeled
axis is horizontal and the negative labeled axis points downward. We
differentiate the actual A, R, B and U functions along genuine velocity
jets. The receiver projection is identified with this differential only
after that calculation.
-/

noncomputable section

namespace EulerLean.Vortex.ReceiverStrain

open Intrinsic KernelGradient

/-- At A=R=1 and B=0, the true coordinate differential is dU=dR−dA+dB. -/
theorem hasDerivAt_U_reference_of_rates {z w : ℝ → Plane} {t a r b : ℝ}
    (hA : HasDerivAt (fun s => A (z s) (w s)) a t)
    (hR : HasDerivAt (fun s => R (z s) (w s)) r t)
    (hB : HasDerivAt (fun s => B (z s) (w s)) b t)
    (hA₀ : A (z t) (w t) = 1) (hR₀ : R (z t) (w t) = 1)
    (hB₀ : B (z t) (w t) = 0) :
    HasDerivAt (fun s => ActualSaddle.U (z s) (w s)) (r - a + b) t := by
  have hden := (hA.mul hR).sqrt (by
    change A (z t) (w t) * R (z t) (w t) ≠ 0
    rw [hA₀, hR₀]
    norm_num)
  have hden0 : Real.sqrt (A (z t) (w t) * R (z t) (w t)) ≠ 0 := by
    rw [hA₀, hR₀]
    norm_num
  have h := ((hR.sub hA).div hden hden0).sub (hB.neg.div hden hden0)
  apply h.congr_deriv
  simp [hA₀, hR₀, hB₀]

theorem normSq_positive_strain_rate {z : ℝ → Plane} {t : ℝ} (c : Plane)
    (hz : HasDerivAt z (antiLinear c (z t)) t) (haxis : (z t).im = 0) :
    HasDerivAt (fun s => Complex.normSq (z s)) (2 * c.re * Complex.normSq (z t)) t := by
  have h : HasDerivAt (fun s => Complex.normSq (z s))
      (2 * inner ℝ (z t) (antiLinear c (z t))) t := by
    simpa only [Complex.normSq_eq_norm_sq] using hz.norm_sq
  apply h.congr_deriv
  simp only [Complex.inner, antiLinear_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.star_def, Complex.normSq_apply, haxis]
  ring

theorem normSq_negative_strain_rate {w : ℝ → Plane} {t : ℝ} (c : Plane)
    (hw : HasDerivAt w (antiLinear c (w t)) t) (haxis : (w t).re = 0) :
    HasDerivAt (fun s => Complex.normSq (w s)) (-2 * c.re * Complex.normSq (w t)) t := by
  have h : HasDerivAt (fun s => Complex.normSq (w s))
      (2 * inner ℝ (w t) (antiLinear c (w t))) t := by
    simpa only [Complex.normSq_eq_norm_sq] using hw.norm_sq
  apply h.congr_deriv
  simp only [Complex.inner, antiLinear_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.star_def, Complex.normSq_apply, haxis]
  ring

/-- The real geometric rates are derived from the actual affine velocities.
The sign of C fixes the source's labeled relative-angle orientation. -/
theorem hasDerivAt_reference_geometry {z w : ℝ → Plane} {t : ℝ} (c : Plane)
    (hz : HasDerivAt z (antiLinear c (z t)) t)
    (hw : HasDerivAt w (antiLinear c (w t)) t)
    (hzim : (z t).im = 0) (hwre : (w t).re = 0)
    (hA₀ : A (z t) (w t) = 1) (hR₀ : R (z t) (w t) = 1)
    (hC₀ : C (z t) (w t) = 1) :
    HasDerivAt (fun s => A (z s) (w s)) (2 * Real.sqrt 2 * c.re) t ∧
      HasDerivAt (fun s => R (z s) (w s)) 0 t ∧
      HasDerivAt (fun s => B (z s) (w s)) (-2 * c.im) t := by
  have hzsq := normSq_positive_strain_rate c hz hzim
  have hwsq := normSq_negative_strain_rate c hw hwre
  have hS : S (z t) (w t) = Real.sqrt 2 := by
    rw [S_eq_sqrt_A_sq_add_R_sq, hA₀, hR₀]
    norm_num
  have hAd : HasDerivAt (fun s => A (z s) (w s)) (2 * Real.sqrt 2 * c.re) t := by
    apply (hzsq.sub hwsq).congr_deriv
    change 2 * c.re * Complex.normSq (z t) - -2 * c.re * Complex.normSq (w t) = _
    rw [show 2 * c.re * Complex.normSq (z t) - -2 * c.re * Complex.normSq (w t) =
      2 * c.re * S (z t) (w t) by unfold S; ring, hS]
    ring
  have hprod : HasDerivAt (fun s => 4 * Complex.normSq (z s) * Complex.normSq (w s)) 0 t := by
    apply ((hzsq.const_mul 4).mul hwsq).congr_deriv
    ring
  have hprod0 : 4 * Complex.normSq (z t) * Complex.normSq (w t) ≠ 0 := by
    rw [← R_sq, hR₀]
    norm_num
  have hRf : (fun s => Real.sqrt (4 * Complex.normSq (z s) * Complex.normSq (w s))) =
      (fun s => R (z s) (w s)) := by
    funext s
    rw [← R_sq, Real.sqrt_sq (R_nonneg _ _)]
  have hRd : HasDerivAt (fun s => R (z s) (w s)) 0 t := by
    simpa only [hRf, zero_div] using hprod.sqrt hprod0
  have hcross := hz.mul hw.star
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcross
  have hBd : HasDerivAt (fun s => B (z s) (w s)) (-2 * c.im) t := by
    apply (hre.const_mul 2).congr_deriv
    change 2 * (antiLinear c (z t) * star (w t) + z t * star (antiLinear c (w t))).re = _
    have heq : 2 * (antiLinear c (z t) * star (w t) + z t * star (antiLinear c (w t))).re =
        -2 * c.im * C (z t) (w t) := by
      simp only [C, antiLinear_apply, Complex.mul_re, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re, hzim, hwre]
      ring
    rw [heq, hC₀, mul_one]
  exact ⟨hAd, hRd, hBd⟩

/-- The actual expanding coordinate responds to this affine strain with
the exact source sign and coefficient −2(√2 a+b). -/
theorem hasDerivAt_U_strain_reference {z w : ℝ → Plane} {t : ℝ} (c : Plane)
    (hz : HasDerivAt z (antiLinear c (z t)) t)
    (hw : HasDerivAt w (antiLinear c (w t)) t)
    (hzim : (z t).im = 0) (hwre : (w t).re = 0)
    (hA₀ : A (z t) (w t) = 1) (hR₀ : R (z t) (w t) = 1)
    (hC₀ : C (z t) (w t) = 1) :
    HasDerivAt (fun s => ActualSaddle.U (z s) (w s))
      (-2 * (Real.sqrt 2 * c.re + c.im)) t := by
  have hB₀ : B (z t) (w t) = 0 := by
    simp only [B, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, hzim, hwre]
    ring
  obtain ⟨hAd, hRd, hBd⟩ := hasDerivAt_reference_geometry c hz hw hzim hwre hA₀ hR₀ hC₀
  exact (hasDerivAt_U_reference_of_rates hAd hRd hBd hA₀ hR₀ hB₀).congr_deriv (by ring)

set_option backward.isDefEq.respectTransparency false in
/-- Differentiability is established for the actual U map, so its fderiv
can be tested on velocity jets rather than supplied as a projection oracle. -/
theorem differentiableAt_actualU {z w : Plane} (hz0 : z ≠ 0) (hw0 : w ≠ 0)
    (hA : 0 < A z w) :
    DifferentiableAt ℝ (fun p : VortexState => ActualSaddle.U p.1 p.2) (z, w) := by
  have hz : DifferentiableAt ℝ (fun p : VortexState => p.1) (z, w) := differentiableAt_fst
  have hw : DifferentiableAt ℝ (fun p : VortexState => p.2) (z, w) := differentiableAt_snd
  have hAd : DifferentiableAt ℝ (fun p : VortexState => A p.1 p.2) (z, w) := by
    simpa only [A, Complex.normSq_eq_norm_sq, Pi.sub_def] using (hz.norm_sq ℂ).sub (hw.norm_sq ℂ)
  have hRd : DifferentiableAt ℝ (fun p : VortexState => R p.1 p.2) (z, w) :=
    ((differentiableAt_const (2 : ℝ)).mul (hz.norm ℂ hz0)).mul (hw.norm ℂ hw0)
  have hBd : DifferentiableAt ℝ (fun p : VortexState => B p.1 p.2) (z, w) :=
    (differentiableAt_const (2 : ℝ)).mul (Complex.reCLM.differentiableAt.comp (z, w)
      (hz.mul (Complex.conjCLE.differentiableAt.comp (z, w) hw)))
  have hpos : 0 < A z w * R z w := mul_pos hA (R_pos hz0 hw0)
  have hden := (hAd.mul hRd).sqrt hpos.ne'
  have hden0 : Real.sqrt (A z w * R z w) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hinv := (hasDerivAt_inv hden0).differentiableAt.comp (z, w) hden
  simpa only [ActualSaddle.U, ActualSaddle.X, ActualSaddle.Y, div_eq_mul_inv,
    Pi.sub_def, Pi.mul_def, Pi.neg_def, Function.comp_def] using
    ((hRd.sub hAd).mul hinv).sub (hBd.neg.mul hinv)

set_option backward.isDefEq.respectTransparency false in
/-- Equation (2.24) as a true differential at arbitrary reference axes. -/
theorem fderiv_actualU_antiLinear_reference (c z w : Plane)
    (hzim : z.im = 0) (hwre : w.re = 0)
    (hA : A z w = 1) (hR : R z w = 1) (hC : C z w = 1) :
    fderiv ℝ (fun p : VortexState => ActualSaddle.U p.1 p.2) (z, w)
      (antiLinear c z, antiLinear c w) = -2 * (Real.sqrt 2 * c.re + c.im) := by
  have hz0 : z ≠ 0 := by intro h; simp only [h, R, norm_zero, mul_zero, zero_mul] at hR; norm_num at hR
  have hw0 : w ≠ 0 := by intro h; simp only [h, R, norm_zero, mul_zero] at hR; norm_num at hR
  let zj : ℝ → Plane := fun s => z + s • antiLinear c z
  let wj : ℝ → Plane := fun s => w + s • antiLinear c w
  have hzj0 : zj 0 = z := by simp [zj]
  have hwj0 : wj 0 = w := by simp [wj]
  have hzj : HasDerivAt zj (antiLinear c z) 0 := by
    simpa only [zj, one_smul, id_eq] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (antiLinear c z)).const_add z)
  have hwj : HasDerivAt wj (antiLinear c w) 0 := by
    simpa only [wj, one_smul, id_eq] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (antiLinear c w)).const_add w)
  have hrates := hasDerivAt_U_strain_reference (z := zj) (w := wj) (t := 0) c
    (by simpa only [hzj0] using hzj) (by simpa only [hwj0] using hwj)
    (by simpa only [hzj0] using hzim) (by simpa only [hwj0] using hwre)
    (by simpa only [hzj0, hwj0] using hA) (by simpa only [hzj0, hwj0] using hR)
    (by simpa only [hzj0, hwj0] using hC)
  have hd : HasFDerivAt (fun p : VortexState => ActualSaddle.U p.1 p.2)
      (fderiv ℝ (fun p : VortexState => ActualSaddle.U p.1 p.2) (z, w)) (zj 0, wj 0) := by
    rw [hzj0, hwj0]
    exact (differentiableAt_actualU hz0 hw0 (by rw [hA]; norm_num)).hasFDerivAt
  have hc : HasDerivAt (fun s => (zj s, wj s)) (antiLinear c z, antiLinear c w) 0 :=
    hzj.prodMk hwj
  have hchain : HasDerivAt (fun s => ActualSaddle.U (zj s) (wj s))
      (fderiv ℝ (fun p : VortexState => ActualSaddle.U p.1 p.2) (z, w)
        (antiLinear c z, antiLinear c w)) 0 := by
    simpa only [Function.comp_def] using hd.comp_hasDerivAt 0 hc
  exact hchain.unique hrates

/-- Symmetric trace-free real plane operators are exactly these anti-linear
maps, proved from their actual values on the Euclidean basis (1,i). -/
theorem eq_antiLinear_of_symmetric_traceFree (T : Plane →L[ℝ] Plane)
    (hsym : (T Complex.I).re = (T 1).im)
    (htrace : (T 1).re + (T Complex.I).im = 0) : T = antiLinear (T 1) := by
  ext v
  have hv : v = v.re • (1 : Plane) + v.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hTv : T v = v.re • T 1 + v.im • T Complex.I := by
    calc
      _ = T (v.re • (1 : Plane) + v.im • Complex.I) := congrArg T hv
      _ = _ := by rw [map_add, map_smul, map_smul]
  rw [hTv]
  have htrace' : (T Complex.I).im = -(T 1).re := by linarith
  apply Complex.ext <;>
    simp only [antiLinear_apply, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      smul_eq_mul, hsym, htrace'] <;> ring

/-- The receiver's previously defined linear functional is now identified
with the actual U differential of any symmetric trace-free affine strain. -/
theorem fderiv_actualU_strain_reference (T : Plane →L[ℝ] Plane) (z w : Plane)
    (hsym : (T Complex.I).re = (T 1).im)
    (htrace : (T 1).re + (T Complex.I).im = 0)
    (hzim : z.im = 0) (hwre : w.re = 0)
    (hA : A z w = 1) (hR : R z w = 1) (hC : C z w = 1) :
    fderiv ℝ (fun p : VortexState => ActualSaddle.U p.1 p.2) (z, w) (T z, T w) =
      ReceiverCoefficient.projection T := by
  have heq := eq_antiLinear_of_symmetric_traceFree T hsym htrace
  rw [heq, ReceiverCoefficient.projection_antiLinear]
  exact fderiv_actualU_antiLinear_reference (T 1) z w hzim hwre hA hR hC

end EulerLean.Vortex.ReceiverStrain

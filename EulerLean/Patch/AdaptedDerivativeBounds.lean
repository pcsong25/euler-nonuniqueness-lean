import EulerLean.Patch.AdaptedRadius
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# Actual derivatives of the adapted moment correction

Source: (7.6), original PDFp78. Constants in this module are local and may
depend on the actual regular stream, angle, circulation and rotation rate.
Uniform finite-cluster and temporal bounds are separate obligations.
-/

noncomputable section

namespace EulerLean.Patch.AdaptedDerivativeBounds

open Set Filter AdaptedRadius
open scoped Topology NNReal

/-- Actual Hessian in the equivalent iterated continuous-linear-map form. -/
def secondDerivative (f : Plane → ℝ) (y : Plane) : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) y

/-- A C² correction with zero first jet has genuine local quadratic,
linear-derivative and bounded-Hessian estimates, on one common ball. -/
theorem local_correction_bounds {q : Plane → ℝ} (hq : ContDiffAt ℝ 2 q 0)
    (hq0 : q 0 = 0) (hd0 : fderiv ℝ q 0 = 0) :
    ∃ C ≥ 1, ∃ r > 0, ∀ y : Plane, ‖y‖ < r →
      ContDiffAt ℝ 2 q y ∧ |q y| ≤ C * ‖y‖ ^ 2 ∧
      ‖fderiv ℝ q y‖ ≤ C * ‖y‖ ∧ ‖secondDerivative q y‖ ≤ C := by
  obtain ⟨Q, hQ, R, hR, hquad⟩ := exists_quadratic_bound hq hq0 hd0
  have hg : ContDiffAt ℝ 1 (fderiv ℝ q) 0 := hq.fderiv_right (by norm_num)
  obtain ⟨K, s, hs, hLip⟩ := hg.exists_lipschitzOnWith
  have hH : ContinuousAt (fun y : Plane => ‖secondDerivative q y‖) 0 :=
    (hg.continuousAt_fderiv (by norm_num)).norm
  have hHb : ∀ᶠ y in 𝓝 (0 : Plane), ‖secondDerivative q y‖ < ‖secondDerivative q 0‖ + 1 :=
    hH.eventually (gt_mem_nhds (by linarith))
  have hreg := hq.eventually (by norm_num)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Metric.ball_mem_nhds (0 : Plane) hR) (inter_mem hs (inter_mem hHb hreg)))
  let C : ℝ := max 1 (max Q (max K (‖secondDerivative q 0‖ + 1)))
  have hCQ : Q ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCK : (K : ℝ) ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCH : ‖secondDerivative q 0‖ + 1 ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, le_max_left _ _, r, hr, fun y hy => ?_⟩
  have hmem := hsub (by simpa only [Metric.mem_ball, dist_zero_right] using hy)
  have hmem0 := hsub (Metric.mem_ball_self hr)
  have hD := hLip.dist_le_mul y hmem.2.1 0 hmem0.2.1
  simp only [dist_eq_norm, hd0, sub_zero] at hD
  refine ⟨hmem.2.2.2, ?_, ?_, hmem.2.2.1.le.trans hCH⟩
  · exact (hquad y (by simpa only [Metric.mem_ball, dist_zero_right] using hmem.1)).trans
      (mul_le_mul_of_nonneg_right hCQ (sq_nonneg _))
  · exact hD.trans (mul_le_mul_of_nonneg_right hCK (norm_nonneg _))

theorem local_actual_correction_bounds {P : Plane → ℝ} {b : Plane} (θ ε Ω : ℝ)
    (hP : ContDiffAt ℝ 2 P b) :
    ∃ C ≥ 1, ∃ r > 0, ∀ y : Plane, ‖y‖ < r →
      ContDiffAt ℝ 2 (correction P b θ ε Ω) y ∧
      |correction P b θ ε Ω y| ≤ C * ‖y‖ ^ 2 ∧
      ‖fderiv ℝ (correction P b θ ε Ω) y‖ ≤ C * ‖y‖ ∧
      ‖secondDerivative (correction P b θ ε Ω) y‖ ≤ C := by
  apply local_correction_bounds
    (contDiffAt_correction (by simpa only [map_zero, add_zero] using hP))
    (correction_zero P b θ ε Ω)
  exact fderiv_correction_zero θ ε Ω (hP.differentiableAt (by norm_num))

theorem norm_fderiv_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → ℝ} {g : Plane → F} {y : Plane}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    ‖fderiv ℝ (fun z => f z • g z) y‖ ≤
      |f y| * ‖fderiv ℝ g y‖ + ‖fderiv ℝ f y‖ * ‖g y‖ := by
  rw [fderiv_fun_smul hf hg]
  exact (norm_add_le _ _).trans (by
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply])

theorem norm_fderiv_mul_le {f g : Plane → ℝ} {y : Plane}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    ‖fderiv ℝ (fun z => f z * g z) y‖ ≤
      |f y| * ‖fderiv ℝ g y‖ + |g y| * ‖fderiv ℝ f y‖ := by
  rw [fderiv_fun_mul hf hg]
  simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (f y • fderiv ℝ g y) (g y • fderiv ℝ f y)

/-- The true second product rule, bounded in actual operator norm. -/
theorem norm_second_mul_le {f g : Plane → ℝ} {y : Plane}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    ‖secondDerivative (fun z => f z * g z) y‖ ≤
      |f y| * ‖secondDerivative g y‖ + ‖fderiv ℝ f y‖ * ‖fderiv ℝ g y‖ +
      (|g y| * ‖secondDerivative f y‖ + ‖fderiv ℝ g y‖ * ‖fderiv ℝ f y‖) := by
  have hdf := hf.differentiableAt (by norm_num)
  have hdg := hg.differentiableAt (by norm_num)
  have hDf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun z => f z * g z) =ᶠ[𝓝 y]
      (fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with z hzf hzg
    exact fderiv_fun_mul (hzf.differentiableAt (by norm_num)) (hzg.differentiableAt (by norm_num))
  change ‖fderiv ℝ (fderiv ℝ (fun z => f z * g z)) y‖ ≤ _
  rw [heq.fderiv_eq]
  have hA : DifferentiableAt ℝ (fun z => f z • fderiv ℝ g z) y := hdf.smul hDg
  have hB : DifferentiableAt ℝ (fun z => g z • fderiv ℝ f z) y := hdg.smul hDf
  rw [fderiv_fun_add hA hB]
  exact (norm_add_le _ _).trans (add_le_add (norm_fderiv_smul_le hdf hDg) (norm_fderiv_smul_le hdg hDf))

theorem norm_secondDerivative_eq_iterated (f : Plane → ℝ) (y : Plane) :
    ‖secondDerivative f y‖ = ‖iteratedFDeriv ℝ 2 f y‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  rfl

def radialPolynomial (k : ℕ) (y : Plane) : ℝ := (‖y‖ ^ 2) ^ k

theorem contDiff_radialPolynomial (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (radialPolynomial k) :=
  ((contDiff_id (𝕜 := ℝ) (E := Plane)).norm_sq ℝ).pow k

theorem fderiv_radialPolynomial (k : ℕ) (y : Plane) :
    fderiv ℝ (radialPolynomial k) y =
      (2 * (k : ℝ) * ‖y‖ ^ (2 * (k - 1))) • innerSL ℝ y := by
  have hd := ((hasFDerivAt_id y).norm_sq).pow k
  rw [show fderiv ℝ (radialPolynomial k) y = _ from hd.fderiv]
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, id_eq, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, pow_mul]
  ring

theorem norm_fderiv_radialPolynomial {k : ℕ} (hk : 1 ≤ k) (y : Plane) :
    ‖fderiv ℝ (radialPolynomial k) y‖ = (2 * (k : ℝ)) * ‖y‖ ^ (2 * k - 1) := by
  rw [fderiv_radialPolynomial, norm_smul, Real.norm_of_nonneg (by positivity), innerSL_apply_norm]
  rw [mul_assoc, ← pow_succ]
  congr 2
  omega

theorem norm_second_radialPolynomial_le {k : ℕ} (hk : 2 ≤ k) (y : Plane) :
    ‖secondDerivative (radialPolynomial k) y‖ ≤
      (2 * (k : ℝ)) * (1 + 2 * ((k - 1 : ℕ) : ℝ)) * ‖y‖ ^ (2 * k - 2) := by
  have hdiff (j : ℕ) : DifferentiableAt ℝ (radialPolynomial j) y :=
    (contDiff_radialPolynomial j).differentiable (by simp) y
  have heq : fderiv ℝ (radialPolynomial k) =
      (fun z : Plane => (2 * (k : ℝ) * radialPolynomial (k - 1) z) • (innerSL ℝ z)) := by
    funext z
    simpa only [radialPolynomial, pow_mul] using fderiv_radialPolynomial k z
  change ‖fderiv ℝ (fderiv ℝ (radialPolynomial k)) y‖ ≤ _
  rw [heq]
  have h := norm_fderiv_smul_le ((hdiff (k - 1)).const_mul (2 * (k : ℝ)))
    ((innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).differentiableAt (x := y))
  have hcoe : 0 ≤ 2 * (k : ℝ) := by positivity
  simp only [ContinuousLinearMap.fderiv,
    fderiv_const_mul (hdiff (k - 1)), norm_smul, Real.norm_of_nonneg hcoe] at h
  have hI : ‖(innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ)‖ = 1 := by
    convert! InnerProductSpace.innerSL_norm (𝕜 := ℝ) (E := Plane) using 1
  have hIy : ‖(innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ) y‖ = ‖y‖ := by
    convert! innerSL_apply_norm (𝕜 := ℝ) y using 1
  rw [hI, hIy, mul_one] at h
  have hp : |radialPolynomial (k - 1) y| = ‖y‖ ^ (2 * (k - 1)) := by
    simp only [radialPolynomial, pow_mul, abs_of_nonneg (by positivity : 0 ≤ (‖y‖ ^ 2) ^ (k - 1))]
  rw [abs_mul, abs_of_nonneg hcoe, hp, norm_fderiv_radialPolynomial (by omega : 1 ≤ k - 1)] at h
  have he : ‖y‖ ^ (2 * (k - 1) - 1) * ‖y‖ = ‖y‖ ^ (2 * (k - 1)) := by
    rw [← pow_succ]
    congr 1
    omega
  apply h.trans_eq
  calc
    _ = (2 * (k : ℝ)) * ‖y‖ ^ (2 * (k - 1)) +
        (2 * (k : ℝ)) * (2 * ((k - 1 : ℕ) : ℝ)) *
          (‖y‖ ^ (2 * (k - 1) - 1) * ‖y‖) := by ring
    _ = _ := by rw [he, show 2 * (k - 1) = 2 * k - 2 by omega]; ring

def expCorrection (ν : ℝ) (q : Plane → ℝ) (y : Plane) : ℝ := Real.exp (ν * q y) - 1

theorem fderiv_expCorrection {ν : ℝ} {q : Plane → ℝ} {y : Plane}
    (hq : DifferentiableAt ℝ q y) :
    fderiv ℝ (expCorrection ν q) y = Real.exp (ν * q y) • (ν • fderiv ℝ q y) := by
  exact (((hq.hasFDerivAt.const_mul ν).exp).sub_const 1).fderiv

theorem norm_fderiv_expCorrection {ν : ℝ} (hν : 0 ≤ ν) {q : Plane → ℝ} {y : Plane}
    (hq : DifferentiableAt ℝ q y) :
    ‖fderiv ℝ (expCorrection ν q) y‖ = ν * Real.exp (ν * q y) * ‖fderiv ℝ q y‖ := by
  rw [fderiv_expCorrection hq]
  simp only [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg hν]
  ring

theorem norm_second_expCorrection_le {ν : ℝ} (hν : 0 ≤ ν) {q : Plane → ℝ} {y : Plane}
    (hq : ContDiffAt ℝ 2 q y) :
    ‖secondDerivative (expCorrection ν q) y‖ ≤ Real.exp (ν * q y) *
      (ν * ‖secondDerivative q y‖ + ν ^ 2 * ‖fderiv ℝ q y‖ ^ 2) := by
  have hdq := hq.differentiableAt (by norm_num)
  have hDq := (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : fderiv ℝ (expCorrection ν q) =ᶠ[𝓝 y]
      (fun z => Real.exp (ν * q z) • (ν • fderiv ℝ q z)) := by
    filter_upwards [hq.eventually (by norm_num)] with z hz
    exact fderiv_expCorrection (hz.differentiableAt (by norm_num))
  change ‖fderiv ℝ (fderiv ℝ (expCorrection ν q)) y‖ ≤ _
  rw [heq.fderiv_eq]
  have h := norm_fderiv_smul_le ((hdq.const_mul ν).exp) (hDq.const_smul ν)
  have hE : ‖fderiv ℝ (fun z => Real.exp (ν * q z)) y‖ =
      ν * Real.exp (ν * q y) * ‖fderiv ℝ q y‖ := by
    rw [← fderiv_sub_const (f := fun z => Real.exp (ν * q z)) (1 : ℝ)]
    exact norm_fderiv_expCorrection hν hdq
  rw [hE] at h
  simp only [fderiv_const_smul hDq, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hν,
    abs_of_pos (Real.exp_pos _)] at h
  apply h.trans_eq
  change Real.exp (ν * q y) * (ν * ‖secondDerivative q y‖) +
    (ν * Real.exp (ν * q y) * ‖fderiv ℝ q y‖) * (ν * ‖fderiv ℝ q y‖) = _
  ring

theorem expCorrection_bounds {ν C : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C)
    {q : Plane → ℝ} {y : Plane} (hq : ContDiffAt ℝ 2 q y)
    (hy : ‖y‖ ≤ 1) (hsmall : |ν * q y| ≤ 1)
    (hval : |q y| ≤ C * ‖y‖ ^ 2) (hD : ‖fderiv ℝ q y‖ ≤ C * ‖y‖)
    (hH : ‖secondDerivative q y‖ ≤ C) :
    |expCorrection ν q y| ≤ (2 * ν * C) * ‖y‖ ^ 2 ∧
    ‖fderiv ℝ (expCorrection ν q) y‖ ≤ (ν * Real.exp 1 * C) * ‖y‖ ∧
    ‖secondDerivative (expCorrection ν q) y‖ ≤ Real.exp 1 * (ν * C + ν ^ 2 * C ^ 2) := by
  have hE : Real.exp (ν * q y) ≤ Real.exp 1 := Real.exp_le_exp.mpr (le_trans (le_abs_self _) hsmall)
  have hD' : ‖fderiv ℝ q y‖ ≤ C := hD.trans (by nlinarith [norm_nonneg y])
  refine ⟨?_, ?_, ?_⟩
  · change |Real.exp (ν * q y) - 1| ≤ _
    apply (Real.abs_exp_sub_one_le hsmall).trans
    rw [abs_mul, abs_of_nonneg hν]
    nlinarith
  · rw [norm_fderiv_expCorrection hν (hq.differentiableAt (by norm_num))]
    calc
      _ ≤ ν * Real.exp 1 * (C * ‖y‖) := by gcongr
      _ = _ := by ring
  · apply (norm_second_expCorrection_le hν hq).trans
    gcongr

def momentCorrection (q : Plane → ℝ) (k : ℕ) (y : Plane) : ℝ :=
  radialPolynomial k y * expCorrection (2 * (k : ℝ)) q y

def firstCoefficient (k : ℕ) (C : ℝ) : ℝ :=
  (2 * (k : ℝ) * Real.exp 1 * C) + (2 * (2 * (k : ℝ)) * C) * (2 * (k : ℝ))

def secondCoefficient (k : ℕ) (C : ℝ) : ℝ :=
  Real.exp 1 * ((2 * (k : ℝ)) * C + (2 * (k : ℝ)) ^ 2 * C ^ 2) +
    2 * (2 * (k : ℝ)) * (2 * (k : ℝ) * Real.exp 1 * C) +
    (2 * (2 * (k : ℝ)) * C) * ((2 * (k : ℝ)) * (1 + 2 * ((k - 1 : ℕ) : ℝ)))

/-- The exact derivative powers come from the true first and second
product rules. These pointwise hypotheses are discharged below for the
actual centered/rotated source correction. -/
theorem momentCorrection_derivative_bounds {k : ℕ} (hk : 2 ≤ k) {C : ℝ} (hC : 0 ≤ C)
    {q : Plane → ℝ} {y : Plane} (hq : ContDiffAt ℝ 2 q y)
    (hy : ‖y‖ ≤ 1) (hsmall : |(2 * (k : ℝ)) * q y| ≤ 1)
    (hval : |q y| ≤ C * ‖y‖ ^ 2) (hD : ‖fderiv ℝ q y‖ ≤ C * ‖y‖)
    (hH : ‖secondDerivative q y‖ ≤ C) :
    ‖fderiv ℝ (momentCorrection q k) y‖ ≤ firstCoefficient k C * ‖y‖ ^ (2 * k + 1) ∧
    ‖secondDerivative (momentCorrection q k) y‖ ≤ secondCoefficient k C * ‖y‖ ^ (2 * k) := by
  let ν : ℝ := 2 * (k : ℝ)
  let A : ℝ := 2 * ν * C
  let B : ℝ := ν * Real.exp 1 * C
  let D : ℝ := Real.exp 1 * (ν * C + ν ^ 2 * C ^ 2)
  let H : ℝ := ν * (1 + 2 * ((k - 1 : ℕ) : ℝ))
  change ‖fderiv ℝ (momentCorrection q k) y‖ ≤ (B + A * ν) * ‖y‖ ^ (2 * k + 1) ∧
    ‖secondDerivative (momentCorrection q k) y‖ ≤ (D + 2 * ν * B + A * H) * ‖y‖ ^ (2 * k)
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  obtain ⟨hg0, hg1, hg2⟩ := expCorrection_bounds hν hC hq hy hsmall hval hD hH
  have hp : ContDiffAt ℝ 2 (radialPolynomial k) y :=
    (contDiff_radialPolynomial k).contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hg : ContDiffAt ℝ 2 (expCorrection ν q) y :=
    (((contDiffAt_const (c := ν)).mul hq).exp).sub (contDiffAt_const (c := 1))
  have hp0 : |radialPolynomial k y| = ‖y‖ ^ (2 * k) := by
    simp only [radialPolynomial, pow_mul, abs_of_nonneg (by positivity : 0 ≤ (‖y‖ ^ 2) ^ k)]
  have hp1 := norm_fderiv_radialPolynomial (by omega : 1 ≤ k) y
  have hp2 := norm_second_radialPolynomial_le hk y
  have hpow1 : ‖y‖ ^ (2 * k - 1) * ‖y‖ = ‖y‖ ^ (2 * k) := by
    rw [← pow_succ]; congr 1; omega
  have hpow2 : ‖y‖ ^ 2 * ‖y‖ ^ (2 * k - 2) = ‖y‖ ^ (2 * k) := by
    rw [← pow_add]; congr 1; omega
  have hpow3 : ‖y‖ ^ (2 * k) * ‖y‖ = ‖y‖ ^ (2 * k + 1) := by rw [pow_succ]
  have hpow4 : ‖y‖ ^ 2 * ‖y‖ ^ (2 * k - 1) = ‖y‖ ^ (2 * k + 1) := by
    rw [← pow_add]; congr 1; omega
  constructor
  · have h := norm_fderiv_mul_le (hp.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))
    apply h.trans
    rw [hp0, hp1]
    calc
      _ ≤ ‖y‖ ^ (2 * k) * (B * ‖y‖) + (A * ‖y‖ ^ 2) * (ν * ‖y‖ ^ (2 * k - 1)) := by
        gcongr
      _ = B * (‖y‖ ^ (2 * k) * ‖y‖) + A * ν * (‖y‖ ^ 2 * ‖y‖ ^ (2 * k - 1)) := by ring
      _ = _ := by rw [hpow3, hpow4]; ring
  · have h := norm_second_mul_le hp hg
    apply h.trans
    rw [hp0, hp1]
    calc
      _ ≤ ‖y‖ ^ (2 * k) * D + (ν * ‖y‖ ^ (2 * k - 1)) * (B * ‖y‖) +
          ((A * ‖y‖ ^ 2) * (H * ‖y‖ ^ (2 * k - 2)) + (B * ‖y‖) * (ν * ‖y‖ ^ (2 * k - 1))) := by
        gcongr
      _ = D * ‖y‖ ^ (2 * k) + ν * B * (‖y‖ ^ (2 * k - 1) * ‖y‖) +
          (A * H * (‖y‖ ^ 2 * ‖y‖ ^ (2 * k - 2)) + ν * B * (‖y‖ ^ (2 * k - 1) * ‖y‖)) := by ring
      _ = _ := by rw [hpow1, hpow2]; ring

/-- Proved local derivative estimates for a genuine C² correction, with
one constant and one ball fixed before the spatial point. -/
theorem local_momentCorrection_derivative_bounds {q : Plane → ℝ}
    (hq : ContDiffAt ℝ 2 q 0) (hq0 : q 0 = 0) (hd0 : fderiv ℝ q 0 = 0)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ D ≥ 1, ∃ r > 0, ∀ y : Plane, ‖y‖ < r →
      ‖fderiv ℝ (momentCorrection q k) y‖ ≤ D * ‖y‖ ^ (2 * k + 1) ∧
      ‖iteratedFDeriv ℝ 2 (momentCorrection q k) y‖ ≤ D * ‖y‖ ^ (2 * k) := by
  obtain ⟨C, hC, r, hr, hbounds⟩ := local_correction_bounds hq hq0 hd0
  have hc : ContinuousAt (fun y : Plane => |(2 * (k : ℝ)) * q y|) 0 :=
    (continuousAt_const.mul hq.continuousAt).abs
  have hsmall : ∀ᶠ y in 𝓝 (0 : Plane), |(2 * (k : ℝ)) * q y| < 1 :=
    hc.eventually (gt_mem_nhds (by simp only [hq0, mul_zero, abs_zero]; norm_num))
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Metric.ball_mem_nhds (0 : Plane) hr)
      (inter_mem (Metric.ball_mem_nhds (0 : Plane) zero_lt_one) hsmall))
  let D : ℝ := max 1 (max (firstCoefficient k C) (secondCoefficient k C))
  have hD1 : firstCoefficient k C ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD2 : secondCoefficient k C ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D, le_max_left _ _, R, hR, fun y hy => ?_⟩
  have hmem := hsub (by simpa only [Metric.mem_ball, dist_zero_right] using hy)
  obtain ⟨hqy, hval, hD, hH⟩ := hbounds y
    (by simpa only [Metric.mem_ball, dist_zero_right] using hmem.1)
  have hyle : ‖y‖ ≤ 1 :=
    (show ‖y‖ < 1 by simpa only [Metric.mem_ball, dist_zero_right] using hmem.2.1).le
  obtain ⟨hfirst, hsecond⟩ := momentCorrection_derivative_bounds hk (zero_le_one.trans hC)
    hqy hyle hmem.2.2.le hval hD hH
  rw [norm_secondDerivative_eq_iterated] at hsecond
  exact ⟨hfirst.trans (mul_le_mul_of_nonneg_right hD1 (by positivity)),
    hsecond.trans (mul_le_mul_of_nonneg_right hD2 (by positivity))⟩

/-- Exactly F_{i,ν}=ρ_i^ν−|y|^ν, with ν=2k. -/
def actualMomentCorrection (P : Plane → ℝ) (b : Plane) (θ ε Ω : ℝ) (k : ℕ) (y : Plane) : ℝ :=
  adaptedPower P b θ ε Ω k y - ‖y‖ ^ (2 * k)

theorem actualMomentCorrection_eq (P : Plane → ℝ) (b : Plane) (θ ε Ω : ℝ) (k : ℕ) :
    actualMomentCorrection P b θ ε Ω k = momentCorrection (correction P b θ ε Ω) k := by
  funext y
  simp only [actualMomentCorrection, adaptedPower, momentCorrection, radialPolynomial, expCorrection,
    Nat.cast_mul, Nat.cast_ofNat, pow_mul]
  ring

/-- Actual (7.6) derivative powers from the regular centered C² stream.
The correction's derivative bounds are conclusions of real calculus,
not opaque big-O or tangency hypotheses. Both bounds include y=0. -/
theorem actual_momentCorrection_derivative_bounds {P : Plane → ℝ} {b : Plane}
    (hP : ContDiffAt ℝ 2 P b) (θ ε Ω : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ D ≥ 1, ∃ r > 0, ∀ y : Plane, ‖y‖ < r →
      ‖fderiv ℝ (actualMomentCorrection P b θ ε Ω k) y‖ ≤ D * ‖y‖ ^ (2 * k + 1) ∧
      ‖iteratedFDeriv ℝ 2 (actualMomentCorrection P b θ ε Ω k) y‖ ≤ D * ‖y‖ ^ (2 * k) := by
  rw [actualMomentCorrection_eq]
  exact local_momentCorrection_derivative_bounds
    (contDiffAt_correction (by simpa only [map_zero, add_zero] using hP))
    (correction_zero P b θ ε Ω)
    (fderiv_correction_zero θ ε Ω (hP.differentiableAt (by norm_num))) hk

/-- Source specialization of the derivative powers: the actual point
stream is differentiated, and its own label strength is used in1/ε_i. -/
theorem source_momentCorrection_derivative_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι) {Ψ : Plane → ℝ}
    (hsep : ∀ j, j ≠ i → centers i ≠ centers j)
    (hΨ : ContDiffAt ℝ (⊤ : ℕ∞) Ψ (centers i)) (θ Ω : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ D ≥ 1, ∃ r > 0, ∀ y : Plane, ‖y‖ < r →
      ‖fderiv ℝ (actualMomentCorrection (regularPointStream strength centers i Ψ)
        (centers i) θ (strength i) Ω k) y‖ ≤ D * ‖y‖ ^ (2 * k + 1) ∧
      ‖iteratedFDeriv ℝ 2 (actualMomentCorrection (regularPointStream strength centers i Ψ)
        (centers i) θ (strength i) Ω k) y‖ ≤ D * ‖y‖ ^ (2 * k) :=
  actual_momentCorrection_derivative_bounds
    ((contDiffAt_regularPointStream strength centers i hsep hΨ).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) θ (strength i) Ω hk

theorem norm_gradient_eq_fderiv (f : Plane → ℝ) (y : Plane) :
    ‖gradient f y‖ = ‖fderiv ℝ f y‖ :=
  (InnerProductSpace.toDual ℝ Plane).symm.norm_map _

theorem norm_fderiv_norm_mul_exp_le {q : Plane → ℝ} {y : Plane} {C : ℝ}
    (hq : DifferentiableAt ℝ q y) (hy0 : y ≠ 0) (hC : 0 ≤ C)
    (hy : ‖y‖ ≤ 1) (hq1 : q y ≤ 1) (hDq : ‖fderiv ℝ q y‖ ≤ C * ‖y‖) :
    ‖fderiv ℝ (fun z : Plane => ‖z‖ * Real.exp (q z)) y‖ ≤ Real.exp 1 * (C + 1) := by
  have hn : DifferentiableAt ℝ (fun z : Plane => ‖z‖) y :=
    (contDiffAt_norm ℝ hy0 : ContDiffAt ℝ 1 norm y).differentiableAt (by norm_num)
  have hDE : ‖fderiv ℝ (fun z => Real.exp (q z)) y‖ = Real.exp (q y) * ‖fderiv ℝ q y‖ := by
    rw [hq.hasFDerivAt.exp.fderiv, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hE : Real.exp (q y) ≤ Real.exp 1 := Real.exp_le_exp.mpr hq1
  have h := norm_fderiv_mul_le hn hq.exp
  rw [abs_of_nonneg (norm_nonneg y), abs_of_pos (Real.exp_pos _), norm_fderiv_norm hn,
    hDE, mul_one] at h
  calc
    _ ≤ ‖y‖ * (Real.exp (q y) * ‖fderiv ℝ q y‖) + Real.exp (q y) := h
    _ ≤ ‖y‖ * (Real.exp 1 * (C * ‖y‖)) + Real.exp 1 := by gcongr
    _ = Real.exp 1 * (C * ‖y‖ ^ 2 + 1) := by ring
    _ ≤ _ := by
      have hysq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg 1)
      exact add_le_add ((mul_le_mul_of_nonneg_left hysq hC).trans_eq (mul_one C)) le_rfl

/-- The source radius has a genuine bounded derivative off the origin.
No differentiability at the origin is asserted for the radius itself. -/
theorem local_actual_radius_gradient_bound {P : Plane → ℝ} {b : Plane}
    (hP : ContDiffAt ℝ 2 P b) (θ ε Ω : ℝ) :
    ∃ D ≥ 1, ∃ r > 0, ∀ y : Plane, ‖y‖ < r → y ≠ 0 →
      DifferentiableAt ℝ (radius P b θ ε Ω) y ∧ ‖gradient (radius P b θ ε Ω) y‖ ≤ D := by
  obtain ⟨C, hC, r, hr, hbounds⟩ := local_actual_correction_bounds θ ε Ω hP
  have hq : ContDiffAt ℝ 2 (correction P b θ ε Ω) 0 :=
    contDiffAt_correction (by simpa only [map_zero, add_zero] using hP)
  have hsmall : ∀ᶠ y in 𝓝 (0 : Plane), correction P b θ ε Ω y < 1 :=
    hq.continuousAt.eventually (gt_mem_nhds (by rw [correction_zero]; norm_num))
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Metric.ball_mem_nhds (0 : Plane) hr)
      (inter_mem (Metric.ball_mem_nhds (0 : Plane) zero_lt_one) hsmall))
  refine ⟨max 1 (Real.exp 1 * (C + 1)), le_max_left _ _, R, hR, fun y hy hy0 => ?_⟩
  have hmem := hsub (by simpa only [Metric.mem_ball, dist_zero_right] using hy)
  obtain ⟨hqy, _, hDq, _⟩ := hbounds y
    (by simpa only [Metric.mem_ball, dist_zero_right] using hmem.1)
  have hdq := hqy.differentiableAt (by norm_num)
  have hyle : ‖y‖ ≤ 1 :=
    (show ‖y‖ < 1 by simpa only [Metric.mem_ball, dist_zero_right] using hmem.2.1).le
  have hn : DifferentiableAt ℝ (fun z : Plane => ‖z‖) y :=
    (contDiffAt_norm ℝ hy0 : ContDiffAt ℝ 1 norm y).differentiableAt (by norm_num)
  refine ⟨hn.mul hdq.exp, ?_⟩
  rw [norm_gradient_eq_fderiv]
  exact (norm_fderiv_norm_mul_exp_le hdq hy0 (zero_le_one.trans hC) hyle hmem.2.2.le hDq).trans
    (le_max_right _ _)

/-- Source specialization of the off-center radius gradient bound. -/
theorem source_radius_gradient_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strength : ι → ℝ) (centers : ι → Plane) (i : ι) {Ψ : Plane → ℝ}
    (hsep : ∀ j, j ≠ i → centers i ≠ centers j)
    (hΨ : ContDiffAt ℝ (⊤ : ℕ∞) Ψ (centers i)) (θ Ω : ℝ) :
    ∃ D ≥ 1, ∃ r > 0, ∀ y : Plane, ‖y‖ < r → y ≠ 0 →
      DifferentiableAt ℝ (radius (regularPointStream strength centers i Ψ) (centers i) θ (strength i) Ω) y ∧
      ‖gradient (radius (regularPointStream strength centers i Ψ) (centers i) θ (strength i) Ω) y‖ ≤ D :=
  local_actual_radius_gradient_bound
    ((contDiffAt_regularPointStream strength centers i hsep hΨ).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) θ (strength i) Ω

end EulerLean.Patch.AdaptedDerivativeBounds

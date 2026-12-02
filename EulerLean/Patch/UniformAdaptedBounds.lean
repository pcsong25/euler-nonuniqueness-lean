import EulerLean.Patch.AdaptedDerivativeBounds
import EulerLean.Foundation.KernelGradient

/-!
# Uniform frozen-stream bounds on a fixed source tube

Source: (7.6), PDFp78, with the fixed tube radius permitted by Lemma3.2,
PDFp24. The exterior hypotheses are actual C² regularity and an actual
Hessian bound on B_{2r}(b_i). No correction bound is a field hypothesis.
All final constants and the smaller radius are chosen before the centers,
rotations, signs and rotation rate.
-/

noncomputable section

namespace EulerLean.Patch.UniformAdaptedBounds

open Set Filter AdaptedRadius AdaptedDerivativeBounds
open scoped Topology NNReal

def quarterTurn : Plane ≃ₗᵢ[ℝ] Plane := rotation ⟨Complex.I, by
  exact mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

@[simp] theorem quarterTurn_apply (y : Plane) : quarterTurn y = perp y := rfl

def kernelToDual : Plane ≃ₗᵢ[ℝ] (Plane →L[ℝ] ℝ) :=
  quarterTurn.symm.trans (InnerProductSpace.toDual ℝ Plane)

theorem fderiv_G0_eq_kernelToDual {y : Plane} (hy : y ≠ 0) :
    fderiv ℝ G0 y = kernelToDual (kernel y) := by
  have hK : kernel y = quarterTurn (gradient G0 y) := by
    rw [quarterTurn_apply, gradient_G0 hy, perp_smul, kernel, normSq_eq_norm_sq]
  rw [hK]
  change fderiv ℝ G0 y = (InnerProductSpace.toDual ℝ Plane) (quarterTurn.symm (quarterTurn (gradient G0 y)))
  rw [LinearIsometryEquiv.symm_apply_apply, toDual_gradient]

/-- The exact logarithmic Hessian norm follows from the actual kernel
differential through two genuine real isometries. -/
theorem norm_second_G0 {y : Plane} (hy : y ≠ 0) :
    ‖secondDerivative G0 y‖ = ‖y‖⁻¹ ^ 2 := by
  have heq : fderiv ℝ G0 =ᶠ[𝓝 y] (fun z => kernelToDual (kernel z)) := by
    filter_upwards [eventually_ne_nhds hy] with z hz
    exact fderiv_G0_eq_kernelToDual hz
  have hd := (kernelToDual : Plane →L[ℝ] (Plane →L[ℝ] ℝ)).hasFDerivAt.comp y (KernelGradient.hasFDerivAt_kernel hy)
  have hd' := hd.congr_of_eventuallyEq
    (show (fun z : Plane => kernelToDual (kernel z)) =ᶠ[𝓝 y]
      ((kernelToDual : Plane →L[ℝ] (Plane →L[ℝ] ℝ)) ∘ kernel) from
        Eventually.of_forall fun z => rfl)
  unfold secondDerivative
  rw [heq.fderiv_eq, hd'.fderiv, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    KernelGradient.norm_gradient]

theorem secondDerivative_comp_sub (f : Plane → ℝ) (c y : Plane) :
    secondDerivative (fun z => f (z - c)) y = secondDerivative f (y - c) := by
  have heq : fderiv ℝ (fun z => f (z - c)) = fun z => fderiv ℝ f (z - c) :=
    funext fun z => fderiv_comp_sub c
  unfold secondDerivative
  rw [heq, fderiv_comp_sub]

def precompose (Q : Plane ≃ₗᵢ[ℝ] Plane) : (Plane →L[ℝ] ℝ) →L[ℝ] (Plane →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip (Q : Plane →L[ℝ] Plane)

@[simp] theorem precompose_apply (Q : Plane ≃ₗᵢ[ℝ] Plane) (L : Plane →L[ℝ] ℝ) :
    precompose Q L = L.comp (Q : Plane →L[ℝ] Plane) := rfl

theorem norm_precompose_le_one (Q : Plane ≃ₗᵢ[ℝ] Plane) : ‖precompose Q‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro L
  simp only [precompose_apply, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, one_mul, le_refl]

/-- The real scalar restriction makes the real Riesz map explicit. -/
def realInnerDual : Plane →L[ℝ] (Plane →L[ℝ] ℝ) := (innerSL ℝ).restrictScalars ℝ

@[simp] theorem realInnerDual_apply (y : Plane) : realInnerDual y = innerSL ℝ y := rfl

theorem norm_realInnerDual : ‖realInnerDual‖ = 1 := by
  convert! InnerProductSpace.innerSL_norm (𝕜 := ℝ) (E := Plane) using 1

/-- The rotating correction's actual Hessian is uniformly controlled by
the actual regular-stream Hessian and |Ω|; rotations cost no norm factor. -/
theorem norm_second_correction_le {P : Plane → ℝ} {b y : Plane} {θ ε Ω : ℝ}
    (hP : ContDiffAt ℝ 2 P (b + rotation (Circle.exp θ) y)) (hε : |ε| = 1) :
    ‖secondDerivative (correction P b θ ε Ω) y‖ ≤
      ‖secondDerivative P (b + rotation (Circle.exp θ) y)‖ + |Ω| := by
  let Q := rotation (Circle.exp θ)
  let L : Plane → (Plane →L[ℝ] ℝ) := fun z => precompose Q (fderiv ℝ P (b + Q z) - fderiv ℝ P b)
  let DL := (precompose Q).comp ((secondDerivative P (b + Q y)).comp (Q : Plane →L[ℝ] Plane))
  have hgrad := (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hL : HasFDerivAt L DL y :=
    (precompose Q).hasFDerivAt.comp y
      ((hgrad.hasFDerivAt.comp y ((Q : Plane →L[ℝ] Plane).hasFDerivAt.const_add b)).sub_const (fderiv ℝ P b))
  have hfield := (hL.sub
    (realInnerDual.hasFDerivAt.const_smul Ω)).const_smul ε⁻¹
  have hfield' := hfield.congr_of_eventuallyEq
    (show (fun z : Plane => ε⁻¹ • (L z - Ω • realInnerDual z)) =ᶠ[𝓝 y]
      (ε⁻¹ • (L - Ω • (fun z : Plane => realInnerDual z))) from
        Eventually.of_forall fun z => rfl)
  have hregP : ∀ᶠ z in 𝓝 (b + Q y), DifferentiableAt ℝ P z :=
    (hP.eventually (by norm_num)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hreg : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ P (b + Q z) :=
    (continuous_const.add Q.continuous).continuousAt.eventually hregP
  have heq : fderiv ℝ (correction P b θ ε Ω) =ᶠ[𝓝 y]
      (fun z => ε⁻¹ • (L z - Ω • realInnerDual z)) := by
    filter_upwards [hreg] with z hz
    exact (hasFDerivAt_correction (θ := θ) (ε := ε) (Ω := Ω) hz).fderiv
  have hεnorm : ‖ε⁻¹‖ = 1 := by rw [Real.norm_eq_abs, abs_inv, hε, inv_one]
  have hDL : ‖DL‖ ≤ ‖secondDerivative P (b + Q y)‖ := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_precompose_le_one Q)
      (norm_nonneg (secondDerivative P (b + Q y)))
  have heval (v w : Plane) : secondDerivative (correction P b θ ε Ω) y v w =
      ε⁻¹ * (DL v w - Ω * inner ℝ v w) := by
    have h := congrArg (fun T => T v w) (heq.fderiv_eq.trans hfield'.fderiv)
    simpa only [secondDerivative, smul_apply, sub_apply, realInnerDual_apply,
      innerSL_apply_apply, smul_eq_mul] using h
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [heval, norm_mul, hεnorm, one_mul]
  have hDLvw : ‖DL v w‖ ≤ (‖secondDerivative P (b + Q y)‖ * ‖v‖) * ‖w‖ :=
    ((DL v).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      ((DL.le_opNorm v).trans (mul_le_mul_of_nonneg_right hDL (norm_nonneg v))) (norm_nonneg w))
  calc
    _ ≤ ‖DL v w‖ + ‖Ω * inner ℝ v w‖ := norm_sub_le _ _
    _ ≤ (‖secondDerivative P (b + Q y)‖ * ‖v‖) * ‖w‖ + |Ω| * (‖v‖ * ‖w‖) := by
      rw [norm_mul, Real.norm_eq_abs]
      exact add_le_add hDLvw (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg Ω))
    _ = _ := by ring

theorem norm_second_add_le {f g : Plane → ℝ} {x : Plane}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ‖secondDerivative (fun z => f z + g z) x‖ ≤ ‖secondDerivative f x‖ + ‖secondDerivative g x‖ := by
  simp only [norm_secondDerivative_eq_iterated]
  rw [fun_iteratedFDeriv_add_apply hf hg]
  exact norm_add_le _ _

theorem norm_second_const_mul {f : Plane → ℝ} {x : Plane}
    (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    ‖secondDerivative (fun z => c * f z) x‖ = |c| * ‖secondDerivative f x‖ := by
  simp only [norm_secondDerivative_eq_iterated]
  change ‖iteratedFDeriv ℝ 2 (fun z => c • f z) x‖ = _
  rw [iteratedFDeriv_const_smul_apply' hf, norm_smul, Real.norm_eq_abs]

/-- Actual point-stream Hessians are bounded on the manuscript tube by
4m/ell²+A0, uniformly in the centers and signs. -/
theorem regularPointStream_hessian_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ell r A0 : ℝ} (hell : 0 < ell) (hr : 0 < r) (hrsep : r ≤ ell / 16)
    {strength : ι → ℝ} (hsign : ∀ j, |strength j| = 1) {centers : ι → Plane} (i : ι)
    (hsep : ∀ j, j ≠ i → ell ≤ ‖centers i - centers j‖) {Ψ : Plane → ℝ} {x : Plane}
    (hx : ‖x - centers i‖ < 2 * r) (hΨ : ContDiffAt ℝ 2 Ψ x)
    (hΨH : ‖secondDerivative Ψ x‖ ≤ A0) :
    ContDiffAt ℝ 2 (regularPointStream strength centers i Ψ) x ∧
      ‖secondDerivative (regularPointStream strength centers i Ψ) x‖ ≤
        (Fintype.card ι : ℝ) * (4 / ell ^ 2) + A0 := by
  have haway (j : ι) (hj : j ∈ Finset.univ.erase i) : ell / 2 ≤ ‖x - centers j‖ := by
    have htri := norm_add_le (centers i - x) (x - centers j)
    rw [sub_add_sub_cancel, norm_sub_rev (centers i) x] at htri
    linarith [hsep j (Finset.mem_erase.mp hj).1]
  have hlog (j : ι) (hj : j ∈ Finset.univ.erase i) :
      ContDiffAt ℝ 2 (fun z => G0 (z - centers j)) x := by
    have hne : x - centers j ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (haway j hj))
    exact ((contDiffAt_G0 hne).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).comp x
      (f := fun z : Plane => z - centers j) (contDiffAt_id.sub contDiffAt_const)
  have hf := fun j hj => (contDiffAt_const (c := strength j)).mul (hlog j hj)
  have hsum : ContDiffAt ℝ 2 (fun z => ∑ j ∈ Finset.univ.erase i, strength j * G0 (z - centers j)) x :=
    ContDiffAt.sum hf
  refine ⟨hsum.add hΨ, ?_⟩
  apply (norm_second_add_le hsum hΨ).trans
  apply add_le_add _ hΨH
  rw [norm_secondDerivative_eq_iterated, iteratedFDeriv_fun_sum_apply hf]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, (4 / ell ^ 2) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← norm_secondDerivative_eq_iterated, norm_second_const_mul (hlog j hj), hsign j, one_mul,
        secondDerivative_comp_sub, norm_second_G0 (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (haway j hj)))]
      calc
        _ ≤ ((ell / 2)⁻¹) ^ 2 := by
          gcongr
          exact haway j hj
        _ = 4 / ell ^ 2 := by field_simp; ring
    _ = ((Finset.univ.erase i).card : ℝ) * (4 / ell ^ 2) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le (s := Finset.univ) (a := i))
      (by positivity)

/-- Two actual convex mean-value estimates turn a uniform Hessian bound
and a vanishing first jet into uniform linear and quadratic estimates. -/
theorem quadratic_of_uniform_hessian {q : Plane → ℝ} {B r : ℝ}
    (hr : 0 < r) (hq : ∀ z : Plane, ‖z‖ < 2 * r → ContDiffAt ℝ 2 q z)
    (hH : ∀ z : Plane, ‖z‖ < 2 * r → ‖secondDerivative q z‖ ≤ B)
    (hq0 : q 0 = 0) (hD0 : fderiv ℝ q 0 = 0) :
    ∀ y : Plane, ‖y‖ < r → |q y| ≤ B * ‖y‖ ^ 2 ∧ ‖fderiv ℝ q y‖ ≤ B * ‖y‖ := by
  have hD (z : Plane) (hz : ‖z‖ < r) : ‖fderiv ℝ q z‖ ≤ B * ‖z‖ := by
    have hin (w : Plane) (hw : w ∈ Metric.closedBall 0 ‖z‖) : ‖w‖ < 2 * r := by
      have hwn : ‖w‖ ≤ ‖z‖ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hw
      linarith
    have hmv := (convex_closedBall (0 : Plane) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => ((hq w (hin w hw)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun w hw => hH w (hin w hw))
      (by simp : (0 : Plane) ∈ Metric.closedBall 0 ‖z‖)
      (by simp : z ∈ Metric.closedBall 0 ‖z‖)
    simpa only [hD0, sub_zero] using hmv
  intro y hy
  refine ⟨?_, hD y hy⟩
  have hin (z : Plane) (hz : z ∈ Metric.closedBall 0 ‖y‖) : ‖z‖ < r := by
    have hzn : ‖z‖ ≤ ‖y‖ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    exact hzn.trans_lt hy
  have hmv := (convex_closedBall (0 : Plane) ‖y‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hq z (by linarith [hin z hz])).differentiableAt (by norm_num))
    (fun z hz => (hD z (hin z hz)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)
      (by have h := hH 0 (by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hr)
          exact (norm_nonneg (secondDerivative q 0)).trans h)))
    (by simp : (0 : Plane) ∈ Metric.closedBall 0 ‖y‖)
    (by simp : y ∈ Metric.closedBall 0 ‖y‖)
  simpa only [hq0, sub_zero, Real.norm_eq_abs, pow_two, mul_assoc] using hmv

def clusterBound (m : ℕ) (ell A0 Ω0 : ℝ) : ℝ := (m : ℝ) * (4 / ell ^ 2) + A0 + Ω0

theorem clusterBound_nonneg (m : ℕ) {ell A0 Ω0 : ℝ} (hA0 : 0 ≤ A0) (hΩ0 : 0 ≤ Ω0) :
    0 ≤ clusterBound m ell A0 Ω0 := by unfold clusterBound; positivity

/-- Uniform actual source correction estimates on the fixed tube.
All inputs concern the point centers, signs, exterior stream and Ω. -/
theorem uniform_correction_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ell r A0 Ω0 : ℝ} (hell : 0 < ell) (hr : 0 < r) (hrsep : r ≤ ell / 16)
    {strength : ι → ℝ} (hsign : ∀ j, |strength j| = 1) {centers : ι → Plane} (i : ι)
    (hsep : ∀ j, j ≠ i → ell ≤ ‖centers i - centers j‖) {Ψ : Plane → ℝ}
    (hΨ : ∀ x : Plane, ‖x - centers i‖ < 2 * r → ContDiffAt ℝ 2 Ψ x)
    (hΨH : ∀ x : Plane, ‖x - centers i‖ < 2 * r → ‖secondDerivative Ψ x‖ ≤ A0)
    (θ Ω : ℝ) (hΩ : |Ω| ≤ Ω0) :
    ∀ y : Plane, ‖y‖ < r →
      ContDiffAt ℝ 2 (correction (regularPointStream strength centers i Ψ) (centers i) θ (strength i) Ω) y ∧
      |correction (regularPointStream strength centers i Ψ) (centers i) θ (strength i) Ω y| ≤
        clusterBound (Fintype.card ι) ell A0 Ω0 * ‖y‖ ^ 2 ∧
      ‖fderiv ℝ (correction (regularPointStream strength centers i Ψ) (centers i) θ (strength i) Ω) y‖ ≤
        clusterBound (Fintype.card ι) ell A0 Ω0 * ‖y‖ ∧
      ‖secondDerivative (correction (regularPointStream strength centers i Ψ) (centers i) θ (strength i) Ω) y‖ ≤
        clusterBound (Fintype.card ι) ell A0 Ω0 := by
  let P := regularPointStream strength centers i Ψ
  let q := correction P (centers i) θ (strength i) Ω
  have hP (z : Plane) (hz : ‖z‖ < 2 * r) :
      ContDiffAt ℝ 2 P (centers i + rotation (Circle.exp θ) z) ∧
      ‖secondDerivative P (centers i + rotation (Circle.exp θ) z)‖ ≤
        (Fintype.card ι : ℝ) * (4 / ell ^ 2) + A0 := by
    have hin : ‖(centers i + rotation (Circle.exp θ) z) - centers i‖ < 2 * r := by
      simpa only [add_sub_cancel_left, LinearIsometryEquiv.norm_map] using hz
    exact regularPointStream_hessian_bound hell hr hrsep hsign i hsep hin (hΨ _ hin) (hΨH _ hin)
  have hq (z : Plane) (hz : ‖z‖ < 2 * r) : ContDiffAt ℝ 2 q z :=
    contDiffAt_correction (hP z hz).1
  have hH (z : Plane) (hz : ‖z‖ < 2 * r) :
      ‖secondDerivative q z‖ ≤ clusterBound (Fintype.card ι) ell A0 Ω0 :=
    (norm_second_correction_le (hP z hz).1 (hsign i)).trans
      (by dsimp only [clusterBound]; linarith [(hP z hz).2])
  have h0 : ‖(0 : Plane)‖ < 2 * r := by simpa only [norm_zero] using mul_pos (by norm_num : (0 : ℝ) < 2) hr
  have hD0 : fderiv ℝ q 0 = 0 := fderiv_correction_zero θ (strength i) Ω
    (by simpa only [map_zero, add_zero] using (hP 0 h0).1.differentiableAt (by norm_num))
  have hquad := quadratic_of_uniform_hessian hr hq hH (correction_zero P (centers i) θ (strength i) Ω) hD0
  intro y hy
  have hy2 : ‖y‖ < 2 * r := by linarith
  exact ⟨hq y hy2, (hquad y hy).1, (hquad y hy).2, hH y hy2⟩

def correctionConstant (m : ℕ) (ell A0 Ω0 : ℝ) : ℝ := 1 + clusterBound m ell A0 Ω0

def uniformRadius (r C : ℝ) (k : ℕ) : ℝ :=
  min (r / 2) (min 1 (1 / ((2 * (k : ℝ)) * C + 1)))

theorem uniformRadius_pos {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (k : ℕ) :
    0 < uniformRadius r C k := by unfold uniformRadius; positivity

theorem uniformRadius_le_half (r C : ℝ) (k : ℕ) : uniformRadius r C k ≤ r / 2 := min_le_left _ _

theorem uniformRadius_le_one (r C : ℝ) (k : ℕ) : uniformRadius r C k ≤ 1 :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem uniformRadius_sq_bound {r C a : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (ha : 0 ≤ a) (haR : a ≤ uniformRadius r C k) : (2 * (k : ℝ)) * C * a ^ 2 ≤ 1 := by
  have hden : 0 < (2 * (k : ℝ)) * C + 1 := by positivity
  have hadiv : a ≤ 1 / ((2 * (k : ℝ)) * C + 1) :=
    haR.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha1 : a ≤ 1 := haR.trans (uniformRadius_le_one r C k)
  have hprod := (le_div_iff₀ hden).mp hadiv
  have hsq : a ^ 2 ≤ a := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (2 * (k : ℝ)) * C by positivity)
  nlinarith

def derivativeConstant (k : ℕ) (C : ℝ) : ℝ :=
  max 1 (max (firstCoefficient k C) (max (secondCoefficient k C) (Real.exp 1 * (C + 1))))

/-- One data-dependent radius and constants work before every cluster,
rotation, sign choice and Ω. This is the uniform spatial (7.6) package;
it contains no time-variation or material-moment assertion. -/
theorem source_uniform_spatial_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ell r A0 Ω0 : ℝ} (hell : 0 < ell) (hr : 0 < r) (hrsep : r ≤ ell / 16)
    (hA0 : 0 ≤ A0) (hΩ0 : 0 ≤ Ω0) {k : ℕ} (hk : 2 ≤ k) :
    ∃ R > 0, R ≤ r / 2 ∧ R ≤ ell / 32 ∧ ∃ C ≥ 1, ∃ D ≥ 1,
      ∀ (strength : ι → ℝ) (centers : ι → Plane) (i : ι) (Ψ : Plane → ℝ) (θ Ω : ℝ),
        (∀ j, |strength j| = 1) →
        (∀ j, j ≠ i → ell ≤ ‖centers i - centers j‖) →
        (∀ x : Plane, ‖x - centers i‖ < 2 * r → ContDiffAt ℝ 2 Ψ x) →
        (∀ x : Plane, ‖x - centers i‖ < 2 * r → ‖secondDerivative Ψ x‖ ≤ A0) → |Ω| ≤ Ω0 →
        ∀ y : Plane, ‖y‖ < R →
          let P := regularPointStream strength centers i Ψ
          let q := correction P (centers i) θ (strength i) Ω
          |q y| ≤ C * ‖y‖ ^ 2 ∧ ‖fderiv ℝ q y‖ ≤ C * ‖y‖ ∧ ‖secondDerivative q y‖ ≤ C ∧
          Real.exp (-1) * ‖y‖ ≤ radius P (centers i) θ (strength i) Ω y ∧
          radius P (centers i) θ (strength i) Ω y ≤ Real.exp 1 * ‖y‖ ∧
          ‖fderiv ℝ (actualMomentCorrection P (centers i) θ (strength i) Ω k) y‖ ≤ D * ‖y‖ ^ (2 * k + 1) ∧
          ‖iteratedFDeriv ℝ 2 (actualMomentCorrection P (centers i) θ (strength i) Ω k) y‖ ≤ D * ‖y‖ ^ (2 * k) ∧
          (y ≠ 0 → DifferentiableAt ℝ (radius P (centers i) θ (strength i) Ω) y ∧
            ‖gradient (radius P (centers i) θ (strength i) Ω) y‖ ≤ D) := by
  let B := clusterBound (Fintype.card ι) ell A0 Ω0
  let C := correctionConstant (Fintype.card ι) ell A0 Ω0
  let D := derivativeConstant k C
  let R := uniformRadius r C k
  have hB : 0 ≤ B := clusterBound_nonneg _ hA0 hΩ0
  have hC : 1 ≤ C := by dsimp only [C, correctionConstant]; linarith
  have hBC : B ≤ C := by dsimp only [C, correctionConstant, B]; linarith
  have hR := uniformRadius_pos hr (zero_le_one.trans hC) k
  have hRhalf := uniformRadius_le_half r C k
  refine ⟨R, hR, hRhalf, by linarith, C, hC, D, le_max_left _ _, ?_⟩
  intro strength centers i Ψ θ Ω hsign hsep hΨ hΨH hΩ y hy
  let P := regularPointStream strength centers i Ψ
  let q := correction P (centers i) θ (strength i) Ω
  have hyr : ‖y‖ < r := by linarith
  obtain ⟨hq, hq0, hq1, hq2⟩ := uniform_correction_bounds hell hr hrsep hsign i hsep hΨ hΨH θ Ω hΩ y hyr
  have hval : |q y| ≤ C * ‖y‖ ^ 2 := hq0.trans (mul_le_mul_of_nonneg_right hBC (sq_nonneg _))
  have hDq : ‖fderiv ℝ q y‖ ≤ C * ‖y‖ := hq1.trans (mul_le_mul_of_nonneg_right hBC (norm_nonneg _))
  have hHq : ‖secondDerivative q y‖ ≤ C := hq2.trans hBC
  have hy1 : ‖y‖ ≤ 1 := hy.le.trans (uniformRadius_le_one r C k)
  have hsq := uniformRadius_sq_bound (zero_le_one.trans hC) k (norm_nonneg y) hy.le
  have hν : (1 : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
  have hqsmall : |q y| ≤ 1 := by nlinarith [sq_nonneg ‖y‖]
  have hsmall : |(2 * (k : ℝ)) * q y| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ))]
    nlinarith
  have hfirst := momentCorrection_derivative_bounds hk (zero_le_one.trans hC) hq hy1 hsmall hval hDq hHq
  have hFD : firstCoefficient k C ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hSD : secondCoefficient k C ≤ D :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hRD : Real.exp 1 * (C + 1) ≤ D :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨hval, hDq, hHq, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp hqsmall).1) (norm_nonneg _)).trans_eq (mul_comm _ _)
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hqsmall).2) (norm_nonneg _)).trans_eq (mul_comm _ _)
  · rw [actualMomentCorrection_eq]
    exact hfirst.1.trans (mul_le_mul_of_nonneg_right hFD (by positivity))
  · rw [actualMomentCorrection_eq, ← norm_secondDerivative_eq_iterated]
    exact hfirst.2.trans (mul_le_mul_of_nonneg_right hSD (by positivity))
  · intro hy0
    have hdq := hq.differentiableAt (by norm_num)
    have hn : DifferentiableAt ℝ (fun z : Plane => ‖z‖) y :=
      (contDiffAt_norm ℝ hy0 : ContDiffAt ℝ 1 norm y).differentiableAt (by norm_num)
    refine ⟨hn.mul hdq.exp, ?_⟩
    rw [norm_gradient_eq_fderiv]
    exact (norm_fderiv_norm_mul_exp_le hdq hy0 (zero_le_one.trans hC) hy1
      ((le_abs_self _).trans hqsmall) hDq).trans hRD

end EulerLean.Patch.UniformAdaptedBounds

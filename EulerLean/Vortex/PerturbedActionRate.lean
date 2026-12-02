import EulerLean.Vortex.OffsetErrors
import EulerLean.Vortex.Conservation

/-!
# Actual action rates with midpoint offset and perturbations

Source PDF pp.33--34, (4.7). The action is the positive same-sign
half-axis squared norm MINUS the negative half-axis squared norm. The
actual full point field is used, with arbitrary mean position and a
possibly NONZERO midpoint offset. Only its central part cancels;
the proved quadratic offset errors remain. No action-rate smallness,
zero impulse, fixed pair center or PDE law is assumed.
-/

noncomputable section
namespace EulerLean.Vortex.PerturbedActionRate
open ConfigurationField

/-- The genuine derivative of the literal action at a configuration. -/
def rate (y v : Configuration) : ℝ :=
  2 * inner ℝ (CenteredChart.axesCLM y).1.1 (CenteredChart.axesCLM v).1.1 -
    2 * inner ℝ (CenteredChart.axesCLM y).1.2 (CenteredChart.axesCLM v).1.2

theorem hasDerivAt_action {y : ℝ → Configuration} {v : Configuration} {t : ℝ}
    (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => Intrinsic.A (CenteredChart.axesCLM (y s)).1.1
      (CenteredChart.axesCLM (y s)).1.2) (rate (y t) v) t := by
  have hh : HasDerivAt (fun s => CenteredChart.axesCLM (y s)) (CenteredChart.axesCLM v) t :=
    CenteredChart.axesCLM.hasFDerivAt.comp_hasDerivAt t hy
  have hz : HasDerivAt (fun s => (CenteredChart.axesCLM (y s)).1.1) (CenteredChart.axesCLM v).1.1 t :=
    hh.fst.fst
  have hw : HasDerivAt (fun s => (CenteredChart.axesCLM (y s)).1.2) (CenteredChart.axesCLM v).1.2 t :=
    hh.fst.snd
  simpa only [rate, Intrinsic.A, Complex.normSq_eq_norm_sq] using!
    hz.norm_sq.sub hw.norm_sq

theorem translation_velocity (y v : Configuration) (c : Plane) :
    rate y (fun i => v i+c) = rate y v := by
  change 2 * inner ℝ (CenteredChart.axesCLM y).1.1 ((v 0+c-(v 1+c))/2) -
      2 * inner ℝ (CenteredChart.axesCLM y).1.2 ((v 2+c-(v 3+c))/2) =
    2 * inner ℝ (CenteredChart.axesCLM y).1.1 ((v 0-v 1)/2) -
      2 * inner ℝ (CenteredChart.axesCLM y).1.2 ((v 2-v 3)/2)
  simp only [add_sub_add_right_eq_sub]

private theorem rate_le (y v : Configuration) :
    |rate y v| ≤ 2 * ‖(CenteredChart.axesCLM y).1.1‖ * ‖(CenteredChart.axesCLM v).1.1‖ +
      2 * ‖(CenteredChart.axesCLM y).1.2‖ * ‖(CenteredChart.axesCLM v).1.2‖ := by
  unfold rate
  calc
    _ ≤ |2 * inner ℝ (CenteredChart.axesCLM y).1.1 (CenteredChart.axesCLM v).1.1| +
        |2 * inner ℝ (CenteredChart.axesCLM y).1.2 (CenteredChart.axesCLM v).1.2| := abs_sub _ _
    _ = 2 * |inner ℝ (CenteredChart.axesCLM y).1.1 (CenteredChart.axesCLM v).1.1| +
        2 * |inner ℝ (CenteredChart.axesCLM y).1.2 (CenteredChart.axesCLM v).1.2| := by
      rw [abs_mul, abs_mul]
      norm_num
    _ ≤ _ := by
      have hz := abs_real_inner_le_norm (CenteredChart.axesCLM y).1.1 (CenteredChart.axesCLM v).1.1
      have hw := abs_real_inner_le_norm (CenteredChart.axesCLM y).1.2 (CenteredChart.axesCLM v).1.2
      nlinarith

/-- The FULL point field has a quadratic action error, not zero action rate. -/
theorem internal_bound (y : Configuration)
    (hz : ‖(CenteredChart.axesCLM y).1.1‖ ≤ 3/2)
    (hw : ‖(CenteredChart.axesCLM y).1.2‖ ≤ 3/2)
    (hξ : ‖(CenteredChart.axesCLM y).2‖ ≤ 1/16)
    (hm : 3/4 ≤ ‖(CenteredChart.axesCLM y).1.1-(CenteredChart.axesCLM y).1.2‖)
    (hp : 3/4 ≤ ‖(CenteredChart.axesCLM y).1.1+(CenteredChart.axesCLM y).1.2‖) :
    |rate y (field y)| ≤ 96 * ‖(CenteredChart.axesCLM y).2‖^2 := by
  let z := (CenteredChart.axesCLM y).1.1
  let w := (CenteredChart.axesCLM y).1.2
  let ξ := (CenteredChart.axesCLM y).2
  let dz := OffsetErrors.positiveAxisVelocity ξ z w-positiveVelocity z w
  let dw := OffsetErrors.negativeAxisVelocity ξ z w-negativeVelocity z w
  have hzErr : ‖dz‖ ≤ 16 * ‖ξ‖^2 := OffsetErrors.norm_positiveAxisVelocity_error_le hξ hm hp
  have hwErr : ‖dw‖ ≤ 16 * ‖ξ‖^2 := OffsetErrors.norm_negativeAxisVelocity_error_le hξ hm hp
  have heq : rate y (field y) = 2 * inner ℝ z dz - 2 * inner ℝ w dw := by
    rw [rate, OffsetErrors.axesCLM_field]
    have hc := radial_rates_eq z w
    simp only [OffsetErrors.axisVelocity, dz, dw, inner_sub_right]
    change 2 * inner ℝ z (OffsetErrors.positiveAxisVelocity ξ z w) -
        2 * inner ℝ w (OffsetErrors.negativeAxisVelocity ξ z w) = _
    linarith
  have hzRate : |inner ℝ z dz| ≤ (3/2) * (16 * ‖ξ‖^2) :=
    (abs_real_inner_le_norm z dz).trans (mul_le_mul hz hzErr (norm_nonneg _) (by norm_num))
  have hwRate : |inner ℝ w dw| ≤ (3/2) * (16 * ‖ξ‖^2) :=
    (abs_real_inner_le_norm w dw).trans (mul_le_mul hw hwErr (norm_nonneg _) (by norm_num))
  rw [heq]
  have hh := abs_sub (2 * inner ℝ z dz) (2 * inner ℝ w dw)
  rw [abs_mul, abs_mul] at hh
  simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  nlinarith

theorem perturbation_bound (y e : Configuration)
    (hz : ‖(CenteredChart.axesCLM y).1.1‖ ≤ 3/2)
    (hw : ‖(CenteredChart.axesCLM y).1.2‖ ≤ 3/2) :
    |rate y e| ≤ (3/2) * (‖e 0-e 1‖+‖e 2-e 3‖) := by
  have he0 : ‖(CenteredChart.axesCLM e).1.1‖ = ‖e 0-e 1‖/2 := by
    change ‖(e 0-e 1)/(2 : Plane)‖ = _
    rw [norm_div]
    norm_num
  have he1 : ‖(CenteredChart.axesCLM e).1.2‖ = ‖e 2-e 3‖/2 := by
    change ‖(e 2-e 3)/(2 : Plane)‖ = _
    rw [norm_div]
    norm_num
  have hh := rate_le y e
  rw [he0, he1] at hh
  have h0 := mul_le_mul_of_nonneg_right hz (norm_nonneg (e 0-e 1))
  have h1 := mul_le_mul_of_nonneg_right hw (norm_nonneg (e 2-e 3))
  nlinarith

theorem perturbed_bound (y e : Configuration) (a : ℝ)
    (hz : ‖(CenteredChart.axesCLM y).1.1‖ ≤ 3/2)
    (hw : ‖(CenteredChart.axesCLM y).1.2‖ ≤ 3/2)
    (hξ : ‖(CenteredChart.axesCLM y).2‖ ≤ 1/16)
    (hm : 3/4 ≤ ‖(CenteredChart.axesCLM y).1.1-(CenteredChart.axesCLM y).1.2‖)
    (hp : 3/4 ≤ ‖(CenteredChart.axesCLM y).1.1+(CenteredChart.axesCLM y).1.2‖) :
    |rate y (a • field y+e)| ≤ 96 * |a| * ‖(CenteredChart.axesCLM y).2‖^2 +
      (3/2) * (‖e 0-e 1‖+‖e 2-e 3‖) := by
  have heq : rate y (a • field y+e) = a * rate y (field y)+rate y e := by
    simp only [rate, map_add, map_smul]
    change 2 * inner ℝ (CenteredChart.axesCLM y).1.1
        (a • (CenteredChart.axesCLM (field y)).1.1+(CenteredChart.axesCLM e).1.1) -
      2 * inner ℝ (CenteredChart.axesCLM y).1.2
        (a • (CenteredChart.axesCLM (field y)).1.2+(CenteredChart.axesCLM e).1.2) = _
    simp only [inner_add_right, real_inner_smul_right]
    ring
  rw [heq]
  have hh := abs_add_le (a * rate y (field y)) (rate y e)
  rw [abs_mul] at hh
  have hi := mul_le_mul_of_nonneg_left (internal_bound y hz hw hξ hm hp) (abs_nonneg a)
  have he := perturbation_bound y e hz hw
  nlinarith

/-- Actual selected jets give an actual action derivative and the bound. -/
theorem perturbed_jet {y : ℝ → Configuration} {t a : ℝ} (e : Configuration)
    (hy : HasDerivAt y (a • field (y t)+e) t)
    (hz : ‖(CenteredChart.axesCLM (y t)).1.1‖ ≤ 3/2)
    (hw : ‖(CenteredChart.axesCLM (y t)).1.2‖ ≤ 3/2)
    (hξ : ‖(CenteredChart.axesCLM (y t)).2‖ ≤ 1/16)
    (hm : 3/4 ≤ ‖(CenteredChart.axesCLM (y t)).1.1-(CenteredChart.axesCLM (y t)).1.2‖)
    (hp : 3/4 ≤ ‖(CenteredChart.axesCLM (y t)).1.1+(CenteredChart.axesCLM (y t)).1.2‖) :
    HasDerivAt (fun s => Intrinsic.A (CenteredChart.axesCLM (y s)).1.1
      (CenteredChart.axesCLM (y s)).1.2) (rate (y t) (a • field (y t)+e)) t ∧
      |deriv (fun s => Intrinsic.A (CenteredChart.axesCLM (y s)).1.1
        (CenteredChart.axesCLM (y s)).1.2) t| ≤
        96 * |a| * ‖(CenteredChart.axesCLM (y t)).2‖^2 + (3/2) * (‖e 0-e 1‖+‖e 2-e 3‖) := by
  have hh := hasDerivAt_action hy
  exact ⟨hh, by rw [hh.deriv]; exact perturbed_bound (y t) e a hz hw hξ hm hp⟩

/-- A genuine spatial derivative bound controls the external pair differences.
The arbitrary common velocity `c` cancels; no bound on its value is needed. -/
theorem gradient_perturbed_jet {y : ℝ → Configuration} {t a M E : ℝ}
    (V : Plane → Plane) (δ : Configuration) (c : Plane) (S : Set Plane)
    (hy : HasDerivAt y (a • field (y t)+(fun i => V (y t i)+δ i-c)) t)
    (hz : ‖(CenteredChart.axesCLM (y t)).1.1‖ ≤ 3/2)
    (hw : ‖(CenteredChart.axesCLM (y t)).1.2‖ ≤ 3/2)
    (hξ : ‖(CenteredChart.axesCLM (y t)).2‖ ≤ 1/16)
    (hm : 3/4 ≤ ‖(CenteredChart.axesCLM (y t)).1.1-(CenteredChart.axesCLM (y t)).1.2‖)
    (hp : 3/4 ≤ ‖(CenteredChart.axesCLM (y t)).1.1+(CenteredChart.axesCLM (y t)).1.2‖)
    (hS : Convex ℝ S) (hmem : ∀ i, y t i ∈ S)
    (hV : ∀ x ∈ S, DifferentiableAt ℝ V x)
    (hDV : ∀ x ∈ S, ‖fderiv ℝ V x‖ ≤ M) (hδ : ∀ i, ‖δ i‖ ≤ E) :
    HasDerivAt (fun s => Intrinsic.A (CenteredChart.axesCLM (y s)).1.1
      (CenteredChart.axesCLM (y s)).1.2)
        (rate (y t) (a • field (y t)+(fun i => V (y t i)+δ i-c))) t ∧
      |deriv (fun s => Intrinsic.A (CenteredChart.axesCLM (y s)).1.1
        (CenteredChart.axesCLM (y s)).1.2) t| ≤
        96 * |a| * ‖(CenteredChart.axesCLM (y t)).2‖^2 + 9*M+6*E := by
  have hlen0 : ‖y t 0-y t 1‖ ≤ 3 := by
    have heq : ‖(CenteredChart.axesCLM (y t)).1.1‖ = ‖y t 0-y t 1‖/2 := by
      change ‖(y t 0-y t 1)/(2 : Plane)‖ = _
      rw [norm_div]
      norm_num
    rw [heq] at hz
    linarith
  have hlen1 : ‖y t 2-y t 3‖ ≤ 3 := by
    have heq : ‖(CenteredChart.axesCLM (y t)).1.2‖ = ‖y t 2-y t 3‖/2 := by
      change ‖(y t 2-y t 3)/(2 : Plane)‖ = _
      rw [norm_div]
      norm_num
    rw [heq] at hw
    linarith
  have hM : 0 ≤ M := (norm_nonneg _).trans (hDV (y t 0) (hmem 0))
  have hpair (i j : Fin 4) (hlen : ‖y t i-y t j‖ ≤ 3) :
      ‖(V (y t i)+δ i-c)-(V (y t j)+δ j-c)‖ ≤ 3*M+2*E := by
    have hremote := hS.norm_image_sub_le_of_norm_fderiv_le hV hDV (hmem j) (hmem i)
    have hremote' := hremote.trans (mul_le_mul_of_nonneg_left hlen hM)
    have herror := (norm_sub_le (δ i) (δ j)).trans (add_le_add (hδ i) (hδ j))
    calc
      _ = ‖(V (y t i)-V (y t j))+(δ i-δ j)‖ := by congr 1; abel
      _ ≤ ‖V (y t i)-V (y t j)‖+‖δ i-δ j‖ := norm_add_le _ _
      _ ≤ 3*M+2*E := by linarith
  obtain ⟨hd, hbound⟩ := perturbed_jet (fun i => V (y t i)+δ i-c) hy hz hw hξ hm hp
  exact ⟨hd, hbound.trans (by linarith [hpair 0 1 hlen0, hpair 2 3 hlen1])⟩

end EulerLean.Vortex.PerturbedActionRate

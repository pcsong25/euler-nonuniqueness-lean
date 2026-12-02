import EulerLean.Patch.AdaptedTimeDerivative
import EulerLean.Patch.UniformAdaptedBounds

/-!
# Actual time bounds for the centered logarithmic interactions

Source: PDFp78, interaction part of the level-set time estimate feeding
(7.7). The true C¹ center/angle jets cancel rigid rotation first. Exact
kernel algebra then gives a quadratic remainder, uniformly under genuine
center separation. No K0 bound or adapted-moment differential inequality
is supplied as a hypothesis.
-/

noncomputable section

namespace EulerLean.Patch.AdaptedInteractionTimeBounds

open Set Filter AdaptedRadius AdaptedDerivativeBounds AdaptedTimeDerivative UniformAdaptedBounds
open scoped Topology

theorem kernel_linear_remainder_eq {a y : Plane} (ha : a ≠ 0) (hay : a + y ≠ 0) :
    kernel (a + y) - kernel a - KernelGradient.gradient a y =
      Complex.I * (star y) ^ 2 / ((star a) ^ 2 * star (a + y)) := by
  simp only [kernel_eq_I_div_conj, KernelGradient.gradient, KernelGradient.antiLinear_apply, star_add]
  have ha' := star_ne_zero.mpr ha
  have hay' : star a + star y ≠ 0 := by simpa only [← star_add] using star_ne_zero.mpr hay
  field_simp
  ring

theorem norm_kernel_linear_remainder {a y : Plane} (ha : a ≠ 0) (hay : a + y ≠ 0) :
    ‖kernel (a + y) - kernel a - KernelGradient.gradient a y‖ =
      ‖y‖ ^ 2 / (‖a‖ ^ 2 * ‖a + y‖) := by
  rw [kernel_linear_remainder_eq ha hay]
  simp only [norm_div, norm_mul, norm_pow, norm_star, Complex.norm_I, one_mul]

theorem separated_add_lower {ell : ℝ} (_hell : 0 < ell) {a y : Plane}
    (ha : ell ≤ ‖a‖) (hy : ‖y‖ ≤ ell / 2) : ell / 2 ≤ ‖a + y‖ := by
  have htri := norm_add_le (a + y) (-y)
  simp only [add_neg_cancel_right, norm_neg] at htri
  linarith

/-- The genuine first-order Taylor remainder of K has the required
quadratic numerator and uniform inverse-cubic separation factor. -/
theorem norm_kernel_linear_remainder_le {ell : ℝ} (hell : 0 < ell) {a y : Plane}
    (ha : ell ≤ ‖a‖) (hy : ‖y‖ ≤ ell / 2) :
    ‖kernel (a + y) - kernel a - KernelGradient.gradient a y‖ ≤ 2 * ‖y‖ ^ 2 / ell ^ 3 := by
  have hay := separated_add_lower hell ha hy
  rw [norm_kernel_linear_remainder (norm_pos_iff.mp (hell.trans_le ha))
    (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) hay))]
  have hden : ell ^ 2 * (ell / 2) ≤ ‖a‖ ^ 2 * ‖a + y‖ :=
    mul_le_mul (pow_le_pow_left₀ hell.le ha 2) hay (by linarith) (sq_nonneg _)
  calc
    _ ≤ ‖y‖ ^ 2 / (ell ^ 2 * (ell / 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    _ = _ := by field_simp

theorem second_G0_eq_kernel_derivative {a : Plane} (ha : a ≠ 0) :
    fderiv ℝ (fderiv ℝ G0) a =
      (kernelToDual : Plane →L[ℝ] (Plane →L[ℝ] ℝ)).comp (KernelGradient.gradient a) := by
  have heq : fderiv ℝ G0 =ᶠ[𝓝 a] (fun z => kernelToDual (kernel z)) := by
    filter_upwards [eventually_ne_nhds ha] with z hz
    exact fderiv_G0_eq_kernelToDual hz
  have hd := (kernelToDual : Plane →L[ℝ] (Plane →L[ℝ] ℝ)).hasFDerivAt.comp a
    (KernelGradient.hasFDerivAt_kernel ha)
  have hd' := hd.congr_of_eventuallyEq
    (show (fun z : Plane => kernelToDual (kernel z)) =ᶠ[𝓝 a]
      ((kernelToDual : Plane →L[ℝ] (Plane →L[ℝ] ℝ)) ∘ kernel) from Eventually.of_forall fun z => rfl)
  exact heq.fderiv_eq.trans hd'.fderiv

def interactionRate (a y v : Plane) : ℝ :=
  fderiv ℝ G0 (a + y) v - fderiv ℝ G0 a v - fderiv ℝ (fderiv ℝ G0) a v y

/-- Schwarz symmetry converts the actual time derivative to the genuine
kernel remainder; this is not an assumed Taylor/time-rate identity. -/
theorem interactionRate_eq_kernel_remainder {a y : Plane} (ha : a ≠ 0) (hay : a + y ≠ 0) (v : Plane) :
    interactionRate a y v = kernelToDual (kernel (a + y) - kernel a - KernelGradient.gradient a y) v := by
  have hC2 : ContDiffAt ℝ 2 G0 a := (contDiffAt_G0 ha).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hsym := (hC2.isSymmSndFDerivAt (by norm_num)).eq v y
  unfold interactionRate
  rw [hsym, second_G0_eq_kernel_derivative ha, fderiv_G0_eq_kernelToDual ha,
    fderiv_G0_eq_kernelToDual hay]
  simp only [ContinuousLinearMap.comp_apply, map_sub, sub_apply]
  congr 1

theorem abs_interactionRate_le {ell : ℝ} (hell : 0 < ell) {a y : Plane}
    (ha : ell ≤ ‖a‖) (hy : ‖y‖ ≤ ell / 2) (v : Plane) :
    |interactionRate a y v| ≤ (2 / ell ^ 3) * ‖v‖ * ‖y‖ ^ 2 := by
  have hay := separated_add_lower hell ha hy
  rw [interactionRate_eq_kernel_remainder (norm_pos_iff.mp (hell.trans_le ha))
    (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) hay))]
  change ‖kernelToDual (kernel (a + y) - kernel a - KernelGradient.gradient a y) v‖ ≤ _
  calc
    _ ≤ ‖kernelToDual (kernel (a + y) - kernel a - KernelGradient.gradient a y)‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖kernel (a + y) - kernel a - KernelGradient.gradient a y‖ * ‖v‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ (2 * ‖y‖ ^ 2 / ell ^ 3) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (norm_kernel_linear_remainder_le hell ha hy) (norm_nonneg _)
    _ = _ := by ring

def pairRate (θ : ℝ → ℝ) (bᵢ bⱼ : ℝ → Plane) (εᵢ εⱼ t : ℝ)
    (Wᵢ Wⱼ δᵢ δⱼ y : Plane) : ℝ :=
  (εⱼ / εᵢ) * interactionRate (rotatedGap θ bᵢ bⱼ t) y
    (rotation (Circle.exp (-θ t)) (Wᵢ - Wⱼ + δᵢ - δⱼ))

theorem norm_defect_le (Wᵢ Wⱼ δᵢ δⱼ : Plane) :
    ‖Wᵢ - Wⱼ + δᵢ - δⱼ‖ ≤ ‖Wᵢ‖ + ‖Wⱼ‖ + ‖δᵢ‖ + ‖δⱼ‖ := by
  calc
    _ ≤ ‖Wᵢ - Wⱼ + δᵢ‖ + ‖δⱼ‖ := norm_sub_le _ _
    _ ≤ (‖Wᵢ - Wⱼ‖ + ‖δᵢ‖) + ‖δⱼ‖ := by linarith [norm_add_le (Wᵢ - Wⱼ) δᵢ]
    _ ≤ _ := by linarith [norm_sub_le Wᵢ Wⱼ]

/-- The source's original moving-center logarithmic contribution has an
actual derivative. Its bound contains only the center defects after the
genuine θ′=Ω cancellation; rigid rotation contributes no error term. -/
theorem actual_pair_time_bound {ell : ℝ} (hell : 0 < ell)
    {bᵢ bⱼ : ℝ → Plane} {θ : ℝ → ℝ} {t ω εᵢ εⱼ : ℝ}
    {c c' Wᵢ Wⱼ δᵢ δⱼ y : Plane}
    (hθ : HasDerivAt θ ω t)
    (hbi : HasDerivAt bᵢ (c' + ω • perp (bᵢ t - c) + Wᵢ + δᵢ) t)
    (hbj : HasDerivAt bⱼ (c' + ω • perp (bⱼ t - c) + Wⱼ + δⱼ) t)
    (hεi : |εᵢ| = 1) (hεj : |εⱼ| = 1)
    (hsep : ell ≤ ‖bᵢ t - bⱼ t‖) (hy : ‖y‖ ≤ ell / 2) :
    HasDerivAt (fun s => (εⱼ / εᵢ) * centeredStream (fun x => G0 (x - bⱼ s)) (bᵢ s)
      (rotation (Circle.exp (θ s)) y)) (pairRate θ bᵢ bⱼ εᵢ εⱼ t Wᵢ Wⱼ δᵢ δⱼ y) t ∧
    |pairRate θ bᵢ bⱼ εᵢ εⱼ t Wᵢ Wⱼ δᵢ δⱼ y| ≤
      (2 / ell ^ 3) * (‖Wᵢ‖ + ‖Wⱼ‖ + ‖δᵢ‖ + ‖δⱼ‖) * ‖y‖ ^ 2 := by
  have ha : ell ≤ ‖rotatedGap θ bᵢ bⱼ t‖ := by
    simpa only [rotatedGap, LinearIsometryEquiv.norm_map] using hsep
  have ha0 := norm_pos_iff.mp (hell.trans_le ha)
  have hay := norm_pos_iff.mp
    (lt_of_lt_of_le (by linarith : 0 < ell / 2) (separated_add_lower hell ha hy))
  refine ⟨hasDerivAt_actual_rotating_interaction hθ hbi hbj ha0 hay, ?_⟩
  unfold pairRate
  rw [abs_mul, abs_div, hεi, hεj, div_one, one_mul]
  calc
    _ ≤ (2 / ell ^ 3) * ‖rotation (Circle.exp (-θ t)) (Wᵢ - Wⱼ + δᵢ - δⱼ)‖ * ‖y‖ ^ 2 :=
      abs_interactionRate_le hell ha hy _
    _ = (2 / ell ^ 3) * ‖Wᵢ - Wⱼ + δᵢ - δⱼ‖ * ‖y‖ ^ 2 := by
      rw [LinearIsometryEquiv.norm_map]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_defect_le Wᵢ Wⱼ δᵢ δⱼ) (by positivity)) (sq_nonneg _)

def interactionCorrection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) (θ : ℝ → ℝ) (i : ι) (t : ℝ) (y : Plane) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (ε j / ε i) *
    centeredStream (fun x => G0 (x - b j t)) (b i t) (rotation (Circle.exp (θ t)) y)

def clusterRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) (θ : ℝ → ℝ) (i : ι) (t : ℝ)
    (W δ : ι → Plane) (y : Plane) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, pairRate θ (b i) (b j) (ε i) (ε j) t (W i) (W j) (δ i) (δ j) y

/-- One finite-cluster coefficient works before all centers, phases and
rigid angular speeds. Only genuine separation and the nonrigid center
velocities enter the quadratic time bound for the actual interaction sum. -/
theorem actual_cluster_time_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ell W₀ D₀ : ℝ} (hell : 0 < ell) (hW₀ : 0 ≤ W₀) (hD₀ : 0 ≤ D₀)
    {ε : ι → ℝ} {b : ι → ℝ → Plane} {θ : ℝ → ℝ} {t ω : ℝ}
    {c c' : Plane} {W δ : ι → Plane} {y : Plane} (i : ι)
    (hθ : HasDerivAt θ ω t)
    (hb : ∀ j, HasDerivAt (b j) (c' + ω • perp (b j t - c) + W j + δ j) t)
    (hε : ∀ j, |ε j| = 1)
    (hsep : ∀ j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    (hW : ∀ j, ‖W j‖ ≤ W₀) (hδ : ∀ j, ‖δ j‖ ≤ D₀)
    (hy : ‖y‖ ≤ ell / 2) :
    HasDerivAt (fun s => interactionCorrection ε b θ i s y)
      (clusterRate ε b θ i t W δ y) t ∧
    |clusterRate ε b θ i t W δ y| ≤
      (4 * Fintype.card ι / ell ^ 3) * (W₀ + D₀) * ‖y‖ ^ 2 := by
  have hpair (j : ι) (hj : j ∈ Finset.univ.erase i) :=
    actual_pair_time_bound hell hθ (hb i) (hb j) (hε i) (hε j)
      (hsep j (Finset.mem_erase.mp hj).1) hy
  refine ⟨HasDerivAt.fun_sum (fun j hj => (hpair j hj).1), ?_⟩
  unfold clusterRate
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i,
        |pairRate θ (b i) (b j) (ε i) (ε j) t (W i) (W j) (δ i) (δ j) y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, (4 / ell ^ 3) * (W₀ + D₀) * ‖y‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      apply (hpair j hj).2.trans
      have hdef : ‖W i‖ + ‖W j‖ + ‖δ i‖ + ‖δ j‖ ≤ 2 * (W₀ + D₀) := by
        linarith [hW i, hW j, hδ i, hδ j]
      calc
        _ ≤ (2 / ell ^ 3) * (2 * (W₀ + D₀)) * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdef (by positivity)) (sq_nonneg _)
        _ = _ := by ring
    _ ≤ (Fintype.card ι : ℝ) * ((4 / ell ^ 3) * (W₀ + D₀) * ‖y‖ ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card (Finset.erase_subset (s := Finset.univ) (a := i))
    _ = _ := by ring

end EulerLean.Patch.AdaptedInteractionTimeBounds

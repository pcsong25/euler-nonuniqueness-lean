import EulerLean.Patch.ClusterEnergy
import EulerLean.Patch.LogarithmicTaylor
import EulerLean.Patch.DiskDensity

/-!
# The actual static corrected cluster energy

Source: page 76, equation (7.2) and the static comparison immediately
following it. The reference is the literal normalized disk density,
the centers are the actual unit-mass centroids, and the variances,
logarithmic interactions and energies are actual integrals.

The corrected energy identity uses genuine neutrality and the proved
kinetic/log identity. The quadratic errors come from the actual local
Hessian and separated logarithmic kernels. No deficit positivity, time
energy differentiation, concentration, or sharp support estimate is asserted.
-/

noncomputable section

namespace EulerLean.Patch.CorrectedEnergyStatic

open Set Filter MeasureTheory Euler AdaptedRadius AdaptedDerivativeBounds
open LogEnergyIntegrability LogInteraction ClusterEnergy
open scoped ENNReal

def center (μ : Plane → ℝ) : Plane := ∫ x : Plane, μ x • x

def variance (μ : Plane → ℝ) : ℝ := ∫ x : Plane, μ x * ‖x - center μ‖ ^ 2

def pointHamiltonian {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) : ℝ :=
  -(∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    (ε i * ε j) * G0 (center (μ i) - center (μ j)))

def deficit (η : ℝ) (μ : Plane → ℝ) : ℝ :=
  selfEnergy (DiskDensity.density η) - selfEnergy μ

def correctedEnergy {ι : Type*} [Fintype ι] [LinearOrder ι]
    (η : ℝ) (ε : ι → ℝ) (μ : ι → Plane → ℝ) (P : Plane → ℝ) : ℝ :=
  kineticEnergy ε μ - (∑ i, ε i * ∫ x : Plane, μ i x * P x) - pointHamiltonian ε μ +
    (∑ i, ε i * P (center (μ i))) -
      (Fintype.card ι : ℝ) / 2 * selfEnergy (DiskDensity.density η)

/-- The fixed reference disk's actual logarithmic self-integral is
absolutely integrable, independently of the energy algebra below. -/
theorem integrable_disk_interaction (η : ℝ) :
    Integrable (density (DiskDensity.density η) (DiskDensity.density η)) (volume.prod volume) := by
  have hs : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) η → DiskDensity.density η x = 0 :=
    Eventually.of_forall fun x hx => DiskDensity.density_of_notMem
      (fun h => hx (Metric.ball_subset_closedBall h))
  exact integrable_density (DiskDensity.memLp_density η 1) (DiskDensity.memLp_density η ⊤)
    (DiskDensity.memLp_density η 1) (DiskDensity.memLp_density η ⊤) hs hs

/-- Finite localized components have one common actual support ball. -/
theorem support_common_origin {ι : Type*} [Fintype ι] (μ : ι → Plane → ℝ) {r : ℝ}
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (center (μ i)) r → μ i x = 0) :
    ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) ((∑ j, ‖center (μ j)‖) + r) → μ i x = 0 := by
  intro i
  have hsi := LogarithmicTaylor.ae_support_origin (hs i)
  filter_upwards [hsi] with x hx
  intro hout
  apply hx
  intro hin
  apply hout
  apply Metric.closedBall_subset_closedBall _ hin
  have hnorm : ‖center (μ i)‖ ≤ ∑ j, ‖center (μ j)‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (center (μ j))) (Finset.mem_univ i)
  exact add_le_add hnorm le_rfl

/-- The exact static identity before estimating any Taylor remainder. -/
theorem correctedEnergy_add_half_deficits {ι : Type*} [Fintype ι] [LinearOrder ι]
    (η : ℝ) (ε : ι → ℝ) (μ : ι → Plane → ℝ) (P : Plane → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1)
    (hμ1 : ∀ i, MemLp (μ i) 1 volume) (hμT : ∀ i, MemLp (μ i) ⊤ volume)
    {r : ℝ} (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (center (μ i)) r → μ i x = 0)
    (hmass : ∀ i, (∫ x : Plane, μ i x) = 1) (hεsum : ∑ i, ε i = 0) :
    correctedEnergy η ε μ P + (1 / 2 : ℝ) * (∑ i, deficit η (μ i)) =
      -(∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (ε i * ε j) * (interaction (μ i) (μ j) - G0 (center (μ i) - center (μ j)))) -
      ∑ i, ε i * ((∫ x : Plane, μ i x * P x) - P (center (μ i))) := by
  have he := ClusterEnergy.source_energy_identity_of_unit_masses ε μ hε hμ1 hμT
    (support_common_origin μ hs) hmass hεsum
  have hd : (∑ i, deficit η (μ i)) = (Fintype.card ι : ℝ) *
      selfEnergy (DiskDensity.density η) - ∑ i, selfEnergy (μ i) := by
    simp only [deficit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (ε i * ε j) * (interaction (μ i) (μ j) - G0 (center (μ i) - center (μ j)))) =
      crossInteraction ε μ + pointHamiltonian ε μ := by
    simp only [mul_sub, Finset.sum_sub_distrib, crossInteraction, pointHamiltonian]
    ring
  have hP : (∑ i, ε i * ((∫ x : Plane, μ i x * P x) - P (center (μ i)))) =
      (∑ i, ε i * ∫ x : Plane, μ i x * P x) - ∑ i, ε i * P (center (μ i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hc, hP, hd]
  unfold correctedEnergy
  rw [he]
  ring

/-- Counting each unordered pair once gives a coefficient bounded by the
number of components, without introducing a parameter-dependent constant. -/
theorem sum_upper_pair_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    (I : ι → ℝ) (hI : ∀ i, 0 ≤ I i) :
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (I i + I j)) ≤
      (Fintype.card ι : ℝ) * ∑ i, I i := by
  have hsym := ClusterEnergy.sum_symmetric (fun i j => I i + I j) (fun i j => add_comm _ _)
  have hfull : (∑ i, ∑ j, (I i + I j)) =
      2 * (Fintype.card ι : ℝ) * ∑ i, I i := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have hdiag : 0 ≤ ∑ i, (I i + I i) := Finset.sum_nonneg (fun i _ => add_nonneg (hI i) (hI i))
  rw [hfull] at hsym
  linarith

/-- Actual static source comparison: local scalar Hessians and separated
logarithmic kernels bound the corrected energy by the actual variances.
All scalar tested integrals and the variance integrals are genuinely
integrable; no quadratic error or energy identity is assumed. -/
theorem correctedEnergy_bound {ι : Type*} [Fintype ι] [LinearOrder ι]
    (η : ℝ) (ε : ι → ℝ) (μ : ι → Plane → ℝ) (P : Plane → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1)
    (hμ1 : ∀ i, MemLp (μ i) 1 volume) (hμT : ∀ i, MemLp (μ i) ⊤ volume)
    (hμpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i x)
    (hmass : ∀ i, (∫ x : Plane, μ i x) = 1) (hεsum : ∑ i, ε i = 0)
    {r ell A : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 8)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (center (μ i)) r → μ i x = 0)
    (hsep : ∀ i j, i ≠ j → ell ≤ ‖center (μ i) - center (μ j)‖)
    (hP : ∀ i x, ‖x - center (μ i)‖ < 2 * r → ContDiffAt ℝ 2 P x)
    (hH : ∀ i x, ‖x - center (μ i)‖ < 2 * r → ‖secondDerivative P x‖ ≤ A) :
    (∀ i, Integrable (fun x : Plane => μ i x * P x) volume ∧
      Integrable (fun x : Plane => μ i x * ‖x - center (μ i)‖ ^ 2) volume) ∧
    |correctedEnergy η ε μ P + (1 / 2 : ℝ) * (∑ i, deficit η (μ i))| ≤
      (16 * (Fintype.card ι : ℝ) / ell ^ 2 + A) * ∑ i, variance (μ i) := by
  have hmean (i : ι) := CenteredDensityEstimate.average_centroid_bound hr (hμT i)
    (hμpos i) (hmass i) (hs i) (hP i) (hH i)
  have hI (i : ι) : 0 ≤ variance (μ i) :=
    integral_nonneg_of_ae ((hμpos i).mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hεabs (i : ι) : |ε i| = 1 := by
    have hsq : |ε i| ^ 2 = 1 := by simpa only [sq_abs] using hε i
    nlinarith [abs_nonneg (ε i)]
  have hpair (i j : ι) (hij : i < j) :
      |(ε i * ε j) * (interaction (μ i) (μ j) - G0 (center (μ i) - center (μ j)))| ≤
        (16 / ell ^ 2) * (variance (μ i) + variance (μ j)) := by
    rw [abs_mul, abs_mul, hεabs i, hεabs j, one_mul, one_mul]
    exact LogarithmicTaylor.interaction_centroid_error (hμ1 i) (hμT i) (hμ1 j) (hμT j)
      (hμpos i) (hμpos j) (hmass i) (hmass j) hr hell hrl (hs i) (hs j)
      (hsep i j hij.ne)
  have hext (i : ι) : |ε i * ((∫ x : Plane, μ i x * P x) - P (center (μ i)))| ≤
      A * variance (μ i) := by
    rw [abs_mul, hεabs, one_mul]
    exact (hmean i).2.2
  refine ⟨fun i => ⟨(hmean i).1, (hmean i).2.1⟩, ?_⟩
  rw [correctedEnergy_add_half_deficits η ε μ P hε hμ1 hμT hs hmass hεsum]
  calc
    _ ≤ |∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (ε i * ε j) * (interaction (μ i) (μ j) - G0 (center (μ i) - center (μ j)))| +
        |∑ i, ε i * ((∫ x : Plane, μ i x * P x) - P (center (μ i)))| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le
        (-(∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (ε i * ε j) * (interaction (μ i) (μ j) - G0 (center (μ i) - center (μ j)))))
        (-(∑ i, ε i * ((∫ x : Plane, μ i x * P x) - P (center (μ i)))))
    _ ≤ (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (16 / ell ^ 2) * (variance (μ i) + variance (μ j))) +
        ∑ i, A * variance (μ i) := by
      apply add_le_add
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro i _
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro j hj
        exact hpair i j (Finset.mem_filter.mp hj).2
      · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hext i)
    _ = (16 / ell ^ 2) *
        (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (variance (μ i) + variance (μ j))) +
        A * ∑ i, variance (μ i) := by simp_rw [← Finset.mul_sum]
    _ ≤ (16 / ell ^ 2) * ((Fintype.card ι : ℝ) * ∑ i, variance (μ i)) +
        A * ∑ i, variance (μ i) := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (sum_upper_pair_le (fun i => variance (μ i)) hI)
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg ell))) le_rfl
    _ = _ := by ring

end EulerLean.Patch.CorrectedEnergyStatic

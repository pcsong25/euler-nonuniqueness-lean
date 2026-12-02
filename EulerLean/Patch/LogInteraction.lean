import EulerLean.Patch.LogPotentialGradient

/-!
# Genuine mixed logarithmic interactions

Source: the finite cluster expansion in (7.2), page 76. Absolute product
integrability is established for two different signed real densities
before any symmetry, Fubini, or finite-sum expansion is used.
-/

noncomputable section

namespace EulerLean.Patch.LogInteraction

open Set Filter MeasureTheory LogEnergyIntegrability LogPotentialGradient
open scoped ENNReal

def density (μ ν : Plane → ℝ) (q : Plane × Plane) : ℝ :=
  logKernel (q.1 - q.2) * μ q.1 * ν q.2

def interaction (μ ν : Plane → ℝ) : ℝ := ∫ q : Plane × Plane, density μ ν q ∂(volume.prod volume)

theorem integrable_density {μ ν : Plane → ℝ}
    (hμ1 : MemLp μ 1 volume) (hμT : MemLp μ ⊤ volume)
    (hν1 : MemLp ν 1 volume) (hνT : MemLp ν ⊤ volume) {Rμ Rν : ℝ}
    (hμs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) Rμ → μ x = 0)
    (hνs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) Rν → ν x = 0) :
    Integrable (density μ ν) (volume.prod volume) := by
  let g : Plane → ℝ := fun x => ‖μ x‖ + ‖ν x‖
  have hg1 : MemLp g 1 volume := hμ1.norm.add hν1.norm
  have hgT : MemLp g ⊤ volume := hμT.norm.add hνT.norm
  have hgs : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) (max Rμ Rν) → g x = 0 := by
    filter_upwards [hμs, hνs] with x hμ hν
    intro hx
    simp only [g, hμ (fun h => hx (Metric.closedBall_subset_closedBall (le_max_left _ _) h)),
      hν (fun h => hx (Metric.closedBall_subset_closedBall (le_max_right _ _) h)), norm_zero, add_zero]
  have hi := (integrable_log_interaction hg1 hgT hgs).norm
  have hm : AEStronglyMeasurable (density μ ν) (volume.prod volume) :=
    ((measurable_logKernel.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      hμ1.aestronglyMeasurable.comp_fst).mul hν1.aestronglyMeasurable.comp_snd
  apply hi.mono' hm
  exact Eventually.of_forall fun q => by
    simp only [density, norm_mul, Real.norm_eq_abs]
    have hg (x : Plane) : 0 ≤ g x := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [abs_of_nonneg (hg q.1), abs_of_nonneg (hg q.2)]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg (ν q.1))) (abs_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg (μ q.2))) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hg _))

theorem interaction_eq_potential {μ ν : Plane → ℝ}
    (hμ1 : MemLp μ 1 volume) (hμT : MemLp μ ⊤ volume)
    (hν1 : MemLp ν 1 volume) (hνT : MemLp ν ⊤ volume) {Rμ Rν : ℝ}
    (hμs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) Rμ → μ x = 0)
    (hνs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) Rν → ν x = 0) :
    Integrable (fun x => μ x * potential ν x) volume ∧
      interaction μ ν = ∫ x : Plane, μ x * potential ν x := by
  have hi := integrable_density hμ1 hμT hν1 hνT hμs hνs
  have heq (x : Plane) : (∫ y : Plane, density μ ν (x, y)) = μ x * potential ν x := by
    unfold density potential
    rw [← integral_const_mul]
    congr 1
    funext y
    ring
  refine ⟨hi.integral_prod_left.congr (Eventually.of_forall heq), ?_⟩
  rw [interaction, integral_prod _ hi]
  simp_rw [heq]

theorem interaction_symm {μ ν : Plane → ℝ}
    (hμ1 : MemLp μ 1 volume) (hμT : MemLp μ ⊤ volume)
    (hν1 : MemLp ν 1 volume) (hνT : MemLp ν ⊤ volume) {Rμ Rν : ℝ}
    (hμs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) Rμ → μ x = 0)
    (hνs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) Rν → ν x = 0) :
    interaction μ ν = interaction ν μ := by
  have hi := integrable_density hμ1 hμT hν1 hνT hμs hνs
  have hj := integrable_density hν1 hνT hμ1 hμT hνs hμs
  rw [interaction, integral_prod _ hi, integral_integral_swap (f := fun x y => density μ ν (x, y)) hi,
    interaction, integral_prod _ hj]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun x => by
    simp only [density, logKernel, norm_sub_rev]
    ring)

theorem selfEnergy_eq (μ : Plane → ℝ) : selfEnergy μ = -interaction μ μ := rfl

/-- Genuine finite bilinearity: every mixed product is absolutely
integrable before either finite sum is moved through the integral. -/
theorem interaction_sum_mul {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (μ : ι → Plane → ℝ) (ν : κ → Plane → ℝ)
    (hμ1 : ∀ i ∈ s, MemLp (μ i) 1 volume) (hμT : ∀ i ∈ s, MemLp (μ i) ⊤ volume)
    (hν1 : ∀ j ∈ t, MemLp (ν j) 1 volume) (hνT : ∀ j ∈ t, MemLp (ν j) ⊤ volume)
    {Rμ Rν : ℝ}
    (hμs : ∀ i ∈ s, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) Rμ → μ i x = 0)
    (hνs : ∀ j ∈ t, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) Rν → ν j x = 0) :
    interaction (fun x => ∑ i ∈ s, a i * μ i x) (fun x => ∑ j ∈ t, b j * ν j x) =
      ∑ i ∈ s, ∑ j ∈ t, (a i * b j) * interaction (μ i) (ν j) := by
  have hi (i : ι) (hi : i ∈ s) (j : κ) (hj : j ∈ t) :
      Integrable (fun q => (a i * b j) * density (μ i) (ν j) q) (volume.prod volume) :=
    (integrable_density (hμ1 i hi) (hμT i hi) (hν1 j hj) (hνT j hj) (hμs i hi) (hνs j hj)).const_mul _
  have heq : density (fun x => ∑ i ∈ s, a i * μ i x) (fun x => ∑ j ∈ t, b j * ν j x) =
      fun q => ∑ i ∈ s, ∑ j ∈ t, (a i * b j) * density (μ i) (ν j) q := by
    funext q
    simp only [density, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [interaction, heq, integral_finsetSum s (fun i his => integrable_finsetSum t (hi i his))]
  apply Finset.sum_congr rfl
  intro i his
  rw [integral_finsetSum t (hi i his)]
  simp only [integral_const_mul, interaction]

end EulerLean.Patch.LogInteraction

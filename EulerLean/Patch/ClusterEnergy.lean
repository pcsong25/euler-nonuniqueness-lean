import EulerLean.Patch.KineticEnergyIdentity
import EulerLean.Patch.LogInteraction

/-!
# Actual finite signed-cluster kinetic energy

Source: equation (7.2), manuscript page 76. All vorticities, velocities,
logarithmic interactions and self-energies are the actual integrals.
Finite mixed absolute integrability precedes expansion, and genuine
neutrality precedes the whole-plane kinetic-energy identity.

The finite algebra is independent of positivity of the component densities.
Unit masses and balanced signs can derive neutrality; sign squares alone
are not used as a substitute for that mass condition. No corrected energy
or time-energy derivative is asserted.
-/

noncomputable section

namespace EulerLean.Patch.ClusterEnergy

open Set Filter MeasureTheory Euler LogEnergyIntegrability LogPotentialGradient LogInteraction
open scoped ENNReal Topology

def vorticity {ι : Type*} [Fintype ι] (ε : ι → ℝ) (μ : ι → Plane → ℝ) (x : Plane) : ℝ :=
  ∑ i, ε i * μ i x

def kineticEnergy {ι : Type*} [Fintype ι] (ε : ι → ℝ) (μ : ι → Plane → ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ x : Plane, ‖canonicalVelocity (vorticity ε μ) x‖ ^ 2

def crossInteraction {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    (ε i * ε j) * interaction (μ i) (μ j)

theorem memLp_vorticity {ι : Type*} [Fintype ι] (ε : ι → ℝ) (μ : ι → Plane → ℝ)
    {p : ℝ≥0∞} (hμ : ∀ i, MemLp (μ i) p volume) : MemLp (vorticity ε μ) p volume := by
  exact memLp_finsetSum Finset.univ (fun i _ => (hμ i).const_mul (ε i))

theorem support_vorticity {ι : Type*} [Fintype ι] (ε : ι → ℝ) (μ : ι → Plane → ℝ) {R : ℝ}
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → μ i x = 0) :
    ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → vorticity ε μ x = 0 := by
  filter_upwards [ae_all_iff.mpr hs] with x hx
  intro hnot
  exact Finset.sum_eq_zero fun i _ => by rw [hx i hnot, mul_zero]

theorem integral_vorticity {ι : Type*} [Fintype ι] (ε : ι → ℝ) (μ : ι → Plane → ℝ)
    (hμ1 : ∀ i, MemLp (μ i) 1 volume) :
    (∫ x : Plane, vorticity ε μ x) = ∑ i, ε i * ∫ x : Plane, μ i x := by
  unfold vorticity
  rw [integral_finsetSum Finset.univ
    (fun i _ => (memLp_one_iff_integrable.mp (hμ1 i)).const_mul (ε i))]
  simp only [integral_const_mul]

theorem neutral_of_unit_masses {ι : Type*} [Fintype ι] (ε : ι → ℝ) (μ : ι → Plane → ℝ)
    (hμ1 : ∀ i, MemLp (μ i) 1 volume) (hmass : ∀ i, (∫ x : Plane, μ i x) = 1)
    (hεsum : ∑ i, ε i = 0) : (∫ x : Plane, vorticity ε μ x) = 0 := by
  rw [integral_vorticity ε μ hμ1]
  simp only [hmass, mul_one]
  exact hεsum

/-- Pure finite algebra: symmetric off-diagonal terms occur twice,
whereas the diagonal terms occur once. -/
theorem sum_symmetric {ι : Type*} [Fintype ι] [LinearOrder ι] (f : ι → ι → ℝ)
    (hsym : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) +
      2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j := by
  have hsplit (i j : ι) : f i j =
      (if i = j then f i j else 0) + (if i < j then f i j else 0) +
        (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt_of_gt h]
    · subst j; simp
    · simp [h, h.ne', not_lt_of_gt h]
  have hfull : (∑ i, ∑ j, f i j) = (∑ i, f i i) +
      (∑ i, ∑ j, if i < j then f i j else 0) +
        (∑ i, ∑ j, if j < i then f i j else 0) := by
    calc
      _ = ∑ i, ∑ j, ((if i = j then f i j else 0) +
          (if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hsplit i j))
      _ = _ := by simp only [Finset.sum_add_distrib]; simp
  have hswap : (∑ i, ∑ j, if j < i then f i j else 0) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs
    · exact hsym j i
    · rfl
  rw [hfull, hswap]
  simp only [Finset.sum_filter]
  ring

/-- The genuine finite bilinear expansion, split into its exact
self-energy diagonal and its strictly upper-triangular cross sum. -/
theorem interaction_vorticity_self {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hμ1 : ∀ i, MemLp (μ i) 1 volume) (hμT : ∀ i, MemLp (μ i) ⊤ volume) {R : ℝ}
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → μ i x = 0) :
    interaction (vorticity ε μ) (vorticity ε μ) =
      -(∑ i, selfEnergy (μ i)) + 2 * crossInteraction ε μ := by
  have he := interaction_sum_mul Finset.univ Finset.univ ε ε μ μ
    (fun i _ => hμ1 i) (fun i _ => hμT i) (fun i _ => hμ1 i) (fun i _ => hμT i)
    (fun i _ => hs i) (fun i _ => hs i)
  have he' : interaction (vorticity ε μ) (vorticity ε μ) =
      ∑ i, ∑ j, (ε i * ε j) * interaction (μ i) (μ j) := he
  have hsym (i j : ι) : (ε i * ε j) * interaction (μ i) (μ j) =
      (ε j * ε i) * interaction (μ j) (μ i) := by
    rw [interaction_symm (hμ1 i) (hμT i) (hμ1 j) (hμT j) (hs i) (hs j)]
    ring
  have hd : (∑ i, (ε i * ε i) * interaction (μ i) (μ i)) = -(∑ i, selfEnergy (μ i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    calc
      (ε i * ε i) * interaction (μ i) (μ i) = interaction (μ i) (μ i) := by
        rw [← pow_two, hε i, one_mul]
      _ = -selfEnergy (μ i) := by rw [selfEnergy_eq, neg_neg]
  rw [he', sum_symmetric (fun i j => (ε i * ε j) * interaction (μ i) (μ j)) hsym, hd]
  rfl

/-- Exact source (7.2), with genuine kinetic, potential and mixed-product
integrability. Neutrality is an actual condition on the bounded cluster,
not an assumed kinetic/log identity or a consequence of sign squares alone. -/
theorem source_energy_identity {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hμ1 : ∀ i, MemLp (μ i) 1 volume) (hμT : ∀ i, MemLp (μ i) ⊤ volume) {R : ℝ}
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → μ i x = 0)
    (hzero : (∫ x : Plane, vorticity ε μ x) = 0) :
    Integrable (fun x : Plane => ‖canonicalVelocity (vorticity ε μ) x‖ ^ 2) volume ∧
      Integrable (fun x : Plane => vorticity ε μ x * potential (vorticity ε μ) x) volume ∧
      (∀ i j, Integrable (density (μ i) (μ j)) (volume.prod volume)) ∧
      kineticEnergy ε μ = -(1 / 2 : ℝ) *
        (∫ x : Plane, vorticity ε μ x * potential (vorticity ε μ) x) ∧
      kineticEnergy ε μ = (1 / 2 : ℝ) * (∑ i, selfEnergy (μ i)) - crossInteraction ε μ := by
  have hw1 := memLp_vorticity ε μ hμ1
  have hwT := memLp_vorticity ε μ hμT
  have hws := support_vorticity ε μ hs
  have he := KineticEnergyIdentity.source_energy_identity hw1 hwT hws hzero
  have hp := interaction_eq_potential hw1 hwT hw1 hwT hws hws
  refine ⟨he.1, he.2.1,
    fun i j => integrable_density (hμ1 i) (hμT i) (hμ1 j) (hμT j) (hs i) (hs j),
    he.2.2, ?_⟩
  unfold kineticEnergy
  rw [he.2.2, ← hp.2, interaction_vorticity_self ε μ hε hμ1 hμT hs]
  ring

/-- For unit-mass components and balanced signs the required neutrality
is proved by genuine finite integral linearity, then (7.2) applies. -/
theorem source_energy_identity_of_unit_masses {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hμ1 : ∀ i, MemLp (μ i) 1 volume) (hμT : ∀ i, MemLp (μ i) ⊤ volume) {R : ℝ}
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → μ i x = 0)
    (hmass : ∀ i, (∫ x : Plane, μ i x) = 1) (hεsum : ∑ i, ε i = 0) :
    kineticEnergy ε μ = (1 / 2 : ℝ) * (∑ i, selfEnergy (μ i)) - crossInteraction ε μ :=
  (source_energy_identity ε μ hε hμ1 hμT hs
    (neutral_of_unit_masses ε μ hμ1 hmass hεsum)).2.2.2.2

end EulerLean.Patch.ClusterEnergy

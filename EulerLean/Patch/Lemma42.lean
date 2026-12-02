import EulerLean.Patch.ClosedNonselfExteriorEstimates
import EulerLean.Euler.Compactness
import EulerLean.Vortex.ConfigurationField

/-! Source Lemma 4.2, pages 30–32. One pair of transported finite histories,
with the original middle flow preserved, satisfies all five exterior estimates
on each common stopped prefix satisfying the localizations of Definition 4.1. -/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.Lemma42
open Set MeasureTheory Euler TransportMoment
open scoped ENNReal

private theorem remote_geometry {q L H δ c : ℝ} {N n : ℕ} (hn : n ≤ N) (hc : 0<c)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (σ : ℝ → ℕ → ℝ) (Z : ℝ → Plane)
    (hg : ∀ t ∈ Icc (0 : ℝ) H, ClosedNonselfExteriorEstimates.GeometryAt q L δ c N μ (σ t) t (Z t)) :
    ClosedHierarchyMaterialSourceSum.Geometry q L H δ (c/2) N n μ Z := by
  classical
  have hgap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :=
    VariableCoreActiveGaps.properties (I:=Iic N) hc (Scales.d q L) (σ t) (fun k _ => Scales.d_pos q L k)
      (hg t ht).lower (hg t ht).upper (fun k i => centroid (μ k i) t) (fun k i => μ k i t)
      (hg t ht).separation (hg t ht).core
  refine ⟨fun t ht => (hg t ht).coarse, ?_, ?_, ?_⟩
  · intro t ht P _ i _ j hj
    have hne := (Finset.mem_erase.mp hj).1
    exact (mul_le_mul_of_nonneg_right ((half_le_self hc.le).trans ((hg t ht).lower n hn))
      (Scales.d_pos q L n).le).trans ((hg t ht).separation n hn i j (Finset.mem_erase_of_ne_of_mem hne (Finset.mem_univ _)))
  · intro t ht P _ i hi j hj
    have hne : j ≠ i := fun he => (Finset.mem_sdiff.mp hj).2 (he ▸ hi)
    have hr : 0 ≤ σ t n * Scales.d q L n / 4 :=
      div_nonneg (mul_nonneg (hc.le.trans ((hg t ht).lower n hn)) (Scales.d_pos q L n).le) (by norm_num)
    exact (hgap t ht).2.1 n hn i _ (Metric.mem_closedBall_self hr) j
      (Finset.mem_erase_of_ne_of_mem hne (Finset.mem_univ _))
  · intro t ht k hk l
    exact (hgap t ht).1 k (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)) l

/-- The actual two source branches with strengths `(+,+,−,−)`. All stopped times,
indices and local core allowances are quantified after the physical histories. -/
theorem on_stopped_histories (q L : ℝ) (N : ℕ)
    (Ω₀ : Compactness.Branch → Plane → ℝ) (μ₀ : Compactness.Branch → ℕ → Fin 4 → Plane → ℝ)
    (hΩ₁ : ∀ κ, MemLp (Ω₀ κ) 1 volume) (hΩTop : ∀ κ, MemLp (Ω₀ κ) ⊤ volume)
    {R : Compactness.Branch → ℝ} (hs : ∀ κ x, x ∉ Metric.closedBall (0 : Plane) (R κ) → Ω₀ κ x = 0)
    {X : (κ : Compactness.Branch) → ℕ → ℝ → C(CompactLabelTransport.Labels (R κ), Plane)}
    (hX : ∀ κ m, RegularizedEuler.Conclusion (Ω₀ κ) (hΩ₁ κ) m (R κ) (X κ m))
    (hpart : ∀ κ, Ω₀ κ =ᵐ[volume] HierarchyVelocitySplitting.density q L N Vortex.ConfigurationField.strength (μ₀ κ))
    (h1 : ∀ κ k, k ≤ N → ∀ j, MemLp (μ₀ κ k j) 1 volume)
    (hTop : ∀ κ k, k ≤ N → ∀ j, MemLp (μ₀ κ k j) ⊤ volume)
    (hcs : ∀ κ k, k ≤ N → ∀ j, HasCompactSupport (μ₀ κ k j))
    (hpos : ∀ κ k, k ≤ N → ∀ j, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ κ k j y)
    (hmass : ∀ κ k, k ≤ N → ∀ j, (∫ y, μ₀ κ k j y) = 1) :
    ∃ μ : Compactness.Branch → ℕ → Fin 4 → ℝ → Plane → ℝ,
      (∀ κ, PreservedHierarchyExteriorCosts.Preserves q L N Vortex.ConfigurationField.strength
        (Ω₀ κ) (R κ) (X κ) (μ₀ κ) (μ κ)) ∧
      ∀ (H δ c : ℝ) (Z : Compactness.Branch → ℝ → Plane) (σ : Compactness.Branch → ℝ → ℕ → ℝ),
        0 ≤ H → H ≤ 1 → 3 ≤ q → Real.log 8 ≤ L → Real.log 2 ≤ 3*Scales.alpha q*L →
        0 < δ → δ ≤ 1/64 → 0 < c → Scales.h L/2 ≤ δ →
        let ν := fun κ => ClosedHierarchyMaterialNorm.physicalTags (μ κ)
        (∀ κ t, t ∈ Icc (0 : ℝ) H → ClosedNonselfExteriorEstimates.GeometryAt q L δ c N (ν κ) (σ κ t) t (Z κ t)) →
        (∀ n ≤ N, PreservedHierarchyExteriorCosts.Bounds q L H δ (c/2) N n Vortex.ConfigurationField.strength ν Z) ∧
        ∀ κ t, t ∈ Icc (0 : ℝ) H → ∀ k ≤ N, ∀ i, ClosedNonselfExteriorEstimates.At
          q L c N k Vortex.ConfigurationField.strength (ν κ) i t (σ κ t k) := by
  have hε : ∀ j, |Vortex.ConfigurationField.strength j| = 1 := by
    intro j
    fin_cases j <;> norm_num [Vortex.ConfigurationField.strength]
  obtain ⟨μ,hpres,hremote⟩ := PreservedHierarchyExteriorCosts.exists_extensions q L N Vortex.ConfigurationField.strength
    hε Ω₀ μ₀ hΩ₁ hΩTop hs hX hpart h1 hTop hcs hpos hmass
  refine ⟨μ,hpres,?_⟩
  intro H δ c Z σ hH hH1 hq hL hScale hδ hδmax hc hmargin
  dsimp only
  let ν := fun κ => ClosedHierarchyMaterialNorm.physicalTags (μ κ)
  intro hg
  have hzero : (0:ℝ) ∈ Icc (0:ℝ) H := ⟨le_rfl,hH⟩
  have hbase := hg Compactness.Branch.quiet 0 hzero
  have hc1 : c ≤ 1 := (hbase.lower 0 (Nat.zero_le _)).trans (hbase.upper 0 (Nat.zero_le _))
  constructor
  · intro n hn
    exact hremote H δ (c/2) n Z hH hH1 hq hL hScale hδ hδmax (half_pos hc) ((half_le_self hc.le).trans hc1) hn
      (fun κ => remote_geometry hn hc (ν κ) (σ κ) (Z κ) (hg κ))
  · intro κ t ht k hk i
    exact ClosedNonselfExteriorEstimates.preserved_at hq hL hScale hδ.le hδmax hc hmargin hk
      Vortex.ConfigurationField.strength hε i (hpres κ) (σ κ t) t ⟨ht.1,ht.2.trans hH1⟩ (Z κ t) (hg κ t ht)

end EulerLean.Patch.Lemma42

import EulerLean.Patch.CompactScalarExtension

/-!
# Genuine compact scalar extension at any finite or C-infinity order

The existing actual smooth cutoff is applied to the ORIGINAL scalar.
Only smoothness on its genuine open domain is needed. The extension
agrees on an open neighborhood of the compact set, hence its full real
first jet agrees there. The regularity parameter is in Nat-infinity,
so no analyticity is inferred from a smooth bump.
-/

noncomputable section
namespace EulerLean.Patch.CompactScalarRegularity

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_cutoff_mul {n : ℕ∞} {P χ : E → ℝ} {S : Set E} (hS : IsOpen S)
    (hP : ContDiffOn ℝ n P S) (hχ : ContDiff ℝ n χ) (hsupp : tsupport χ ⊆ S) :
    ContDiff ℝ n (fun x => χ x * P x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ S
  · exact hχ.contDiffAt.mul (hP.contDiffAt (hS.mem_nhds hx))
  · have hz : χ =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun hm => hx (hsupp hm))
    have he : (fun y => χ y * P y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hz] with y hy
      simp only [hy, Pi.zero_apply, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem exists_extension [FiniteDimensional ℝ E] {n : ℕ∞} {P : E → ℝ} {K S : Set E}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ n P S) :
    ∃ (Pe : E → ℝ) (U : Set E), ContDiff ℝ n Pe ∧ HasCompactSupport Pe ∧
      tsupport Pe ⊆ S ∧ IsOpen U ∧ K ⊆ U ∧ U ⊆ S ∧ EqOn Pe P U ∧
      EqOn (fderiv ℝ Pe) (fderiv ℝ P) U := by
  obtain ⟨χ, U, hχ, hc, hχS, _, hU, hKU, hUS, heq⟩ :=
    CompactScalarExtension.exists_smooth_cutoff hK hS hKS
  let Pe := fun x => χ x * P x
  have hPe : ContDiff ℝ n Pe := contDiff_cutoff_mul hS hP
    (hχ.of_le (WithTop.coe_le_coe.mpr le_top)) hχS
  have hPeEq : EqOn Pe P U := fun x hx => by dsimp only [Pe]; rw [heq hx, one_mul]
  exact ⟨Pe, U, hPe, hc.mul_right, tsupport_mul_subset_left.trans hχS,
    hU, hKU, hUS, hPeEq, CompactScalarExtension.fderiv_eqOn_of_eqOn_open hU hPeEq⟩

end EulerLean.Patch.CompactScalarRegularity

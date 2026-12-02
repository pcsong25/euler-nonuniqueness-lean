import EulerLean.Foundation.Plane
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Genuine compact-tube scalar extension with actual first-jet agreement

For a compact set K in an open set S, finitely many primary smooth bumps
construct one actual cutoff equal to one on an OPEN neighborhood of K,
with compact topological support contained in S. Multiplying the provided
locally C1 scalar by this cutoff gives a globally C1, compactly supported
extension, with exactly the original value and real Frechet derivative
on that neighborhood. The construction applies to the actual spacetime
plane ℝ × ℂ with its given norm; no replacement of the local scalar,
extension oracle, or global divergence assertion is made.
-/

noncomputable section
namespace EulerLean.Patch.CompactScalarExtension

open Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One genuine smooth compact cutoff for an arbitrary compact tube.
The finite product also handles the empty compact set without a separate oracle. -/
theorem exists_smooth_cutoff [FiniteDimensional ℝ E] {K S : Set E} (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) :
    ∃ (χ : E → ℝ) (U : Set E), ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ S ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      IsOpen U ∧ K ⊆ U ∧ U ⊆ S ∧ EqOn χ (fun _ => 1) U := by
  classical
  have hlocal (x : K) : ∃ δ : ℝ, 0 < δ ∧ ball (x : E) δ ⊆ S :=
    Metric.mem_nhds_iff.mp (hS.mem_nhds (hKS x.property))
  choose δ hδ hsub using hlocal
  let b (x : K) : ContDiffBump (x : E) :=
    { rIn := δ x / 4
      rOut := δ x / 2
      rIn_pos := div_pos (hδ x) (by norm_num)
      rIn_lt_rOut := by linarith [hδ x] }
  have hcover : K ⊆ ⋃ x : K, ball (x : E) (δ x / 4) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (div_pos (hδ ⟨x, hx⟩) (by norm_num))⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : E) (δ x / 4))
    (fun _ => isOpen_ball) hcover
  let U : Set E := ⋃ x ∈ t, ball (x : E) (δ x / 4)
  let χ : E → ℝ := fun y => 1 - ∏ x ∈ t, (1 - b x y)
  let T : Set E := ⋃ x ∈ t, tsupport (b x)
  have hTcompact : IsCompact T :=
    t.finite_toSet.isCompact_biUnion (fun x _ => (b x).hasCompactSupport)
  have hTS : T ⊆ S := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp hy
    have hdist : dist y (x : E) ≤ δ x / 2 := by
      simpa only [(b x).tsupport_eq, b, mem_closedBall] using hy
    exact hsub x (hdist.trans_lt (by linarith [hδ x]))
  have hsupp : Function.support χ ⊆ T := by
    intro y hy
    by_contra hn
    have hbzero : ∀ x ∈ t, b x y = 0 := by
      intro x hx
      exact image_eq_zero_of_notMem_tsupport (fun hm => hn (mem_iUnion₂.mpr ⟨x, hx, hm⟩))
    have hprod : (∏ x ∈ t, (1 - b x y)) = 1 :=
      Finset.prod_eq_one (fun x hx => by rw [hbzero x hx]; ring)
    exact hy (by dsimp only [χ]; rw [hprod, sub_self])
  have htSupp : tsupport χ ⊆ T := closure_minimal hsupp hTcompact.isClosed
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
    contDiff_const.sub (contDiff_prod (fun x _ => contDiff_const.sub (b x).contDiff))
  have hχrange (y : E) : 0 ≤ χ y ∧ χ y ≤ 1 := by
    have hprod0 : 0 ≤ ∏ x ∈ t, (1 - b x y) :=
      Finset.prod_nonneg (fun x _ => sub_nonneg.mpr (b x).le_one)
    have hprod1 : (∏ x ∈ t, (1 - b x y)) ≤ 1 :=
      Finset.prod_le_one (fun x _ => sub_nonneg.mpr (b x).le_one)
        (fun x _ => by linarith [(b x).nonneg (x := y)])
    dsimp only [χ]
    constructor <;> linarith
  refine ⟨χ, U, hχ, hTcompact.of_isClosed_subset (isClosed_tsupport χ) htSupp,
    htSupp.trans hTS, hχrange, isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_ball)),
    ht, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, hy⟩ := mem_iUnion₂.mp hy
    apply hsub x
    exact lt_trans (show dist y (x : E) < δ x / 4 from hy)
      (show δ x / 4 < δ x by linarith [hδ x])
  · intro y hy
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp hy
    have hbone : b x y = 1 := (b x).one_of_mem_closedBall (ball_subset_closedBall hy)
    have hprod : (∏ j ∈ t, (1 - b j y)) = 0 :=
      Finset.prod_eq_zero hx (by rw [hbone, sub_self])
    dsimp only [χ]
    rw [hprod, sub_zero]

/-- Local C1 regularity of the ORIGINAL scalar suffices: off S the cutoff
is identically zero on a neighborhood, so no global regularity is assumed. -/
theorem contDiff_cutoff_mul {P χ : E → ℝ} {S : Set E} (hS : IsOpen S)
    (hP : ContDiffOn ℝ 1 P S) (hχ : ContDiff ℝ 1 χ) (hsupp : tsupport χ ⊆ S) :
    ContDiff ℝ 1 (fun x => χ x * P x) := by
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

/-- Actual equality on an open set gives equality of the actual full real
Frechet derivatives, hence of both time and spatial first jets. -/
theorem fderiv_eqOn_of_eqOn_open {P Q : E → ℝ} {U : Set E}
    (hU : IsOpen U) (heq : EqOn Q P U) : EqOn (fderiv ℝ Q) (fderiv ℝ P) U := by
  intro x hx
  have he : Q =ᶠ[𝓝 x] P := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact heq hy
  exact he.fderiv_eq

/-- Genuine extension, preserving the exact supplied local scalar and all
its first derivatives on ONE open neighborhood of the entire compact tube. -/
theorem exists_extension [FiniteDimensional ℝ E] {P : E → ℝ} {K S : Set E}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S) :
    ∃ (χ Pe : E → ℝ) (U : Set E),
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ S ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ Pe = (fun x => χ x * P x) ∧
      ContDiff ℝ 1 Pe ∧ HasCompactSupport Pe ∧ tsupport Pe ⊆ S ∧
      IsOpen U ∧ K ⊆ U ∧ U ⊆ S ∧ EqOn Pe P U ∧ EqOn (fderiv ℝ Pe) (fderiv ℝ P) U := by
  obtain ⟨χ, U, hχ, hc, hχS, hrange, hU, hKU, hUS, heq⟩ := exists_smooth_cutoff hK hS hKS
  let Pe : E → ℝ := fun x => χ x * P x
  have hPe : ContDiff ℝ 1 Pe := contDiff_cutoff_mul hS hP (hχ.of_le (by simp)) hχS
  have hPeEq : EqOn Pe P U := fun x hx => by dsimp only [Pe]; rw [heq hx, one_mul]
  have hPeS : tsupport Pe ⊆ S := tsupport_mul_subset_left.trans hχS
  exact ⟨χ, Pe, U, hχ, hc, hχS, hrange, rfl, hPe, hc.mul_right, hPeS,
    hU, hKU, hUS, hPeEq, fderiv_eqOn_of_eqOn_open hU hPeEq⟩

/-- The literal source spacetime-domain specialization. -/
theorem exists_spacetime_extension {P : ℝ × Plane → ℝ} {K S : Set (ℝ × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S) :
    ∃ (Pe : ℝ × Plane → ℝ) (U : Set (ℝ × Plane)), ContDiff ℝ 1 Pe ∧ HasCompactSupport Pe ∧
      tsupport Pe ⊆ S ∧ IsOpen U ∧ K ⊆ U ∧ U ⊆ S ∧ EqOn Pe P U ∧ EqOn (fderiv ℝ Pe) (fderiv ℝ P) U := by
  obtain ⟨χ, Pe, U, _, _, _, _, _, hPe, hc, hPeS, hU, hKU, hUS, heq, hjet⟩ :=
    exists_extension hK hS hKS hP
  exact ⟨Pe, U, hPe, hc, hPeS, hU, hKU, hUS, heq, hjet⟩

end EulerLean.Patch.CompactScalarExtension

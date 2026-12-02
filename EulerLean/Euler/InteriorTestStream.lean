import EulerLean.Euler.CompactStreamSupport
import EulerLean.Euler.WeakEquation
import Mathlib.Topology.Order.Compact

/-!
# A genuine compact scalar stream for every solenoidal interior test

Compactness of the actual test support gives an interior time interval and
a spatial disk. The constructed radial primitive, normalized at one fixed
exterior point, is jointly C∞, compactly supported in that same interior
time interval, and reconstructs the actual vector test at every point.
No scalar primitive or primitive-support hypothesis is assumed.
-/

noncomputable section

namespace EulerLean.Euler.InteriorTestStream

open Set Filter WeakEquation
open scoped Topology

theorem exists_time_interval {φ : ℝ × Plane → Plane} (hφ : IsInteriorTest φ) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧
      ∀ p ∈ tsupport φ, p.1 ∈ Icc a b := by
  by_cases hne : (tsupport φ).Nonempty
  · let K := Prod.fst '' tsupport φ
    have hK : IsCompact K := hφ.compactSupport.image continuous_fst
    have hKn : K.Nonempty := hne.image Prod.fst
    obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hKn continuous_id.continuousOn
    obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hKn continuous_id.continuousOn
    have hsub : K ⊆ Ioo (0 : ℝ) 1 := by
      rintro q ⟨p, hp, rfl⟩
      exact (hφ.support_subset hp).1
    refine ⟨a, b, (hsub ha).1, hmin hb, (hsub hb).2, ?_⟩
    intro p hp
    exact ⟨hmin (mem_image_of_mem _ hp), hmax (mem_image_of_mem _ hp)⟩
  · refine ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, ?_⟩
    intro p hp
    exact (hne ⟨p, hp⟩).elim

theorem trace_spatial_slice_eq {φ : ℝ × Plane → Plane} (hφ : IsInteriorTest φ)
    (t : ℝ) (x : Plane) :
    LinearMap.trace ℝ Plane (fderiv ℝ (fun z => φ (t, z)) x).toLinearMap =
      spatialTestDivergence φ (t, x) := by
  have hd := (hφ.smooth.differentiable (by simp) (t, x)).hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have heq : fderiv ℝ (fun z => φ (t, z)) x =
      (fderiv ℝ φ (t, x)).comp
        ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) := hd.fderiv
  rw [heq, JacobianArea.trace_coordinates]
  rfl

theorem exists_scalar_interior_stream {φ : ℝ × Plane → Plane} (hφ : IsInteriorTest φ)
    (hdiv : ∀ p : ℝ × Plane, spatialTestDivergence φ p = 0) :
    ∃ ψ : ℝ × Plane → ℝ, IsInteriorTest ψ ∧
      ∀ t : ℝ, ∀ x : Plane, perp (gradient (fun z => ψ (t, z)) x) = φ (t, x) := by
  obtain ⟨a, b, ha, _, hb, htime⟩ := exists_time_interval hφ
  obtain ⟨R, hR, hbound⟩ := hφ.compactSupport.isBounded.exists_pos_norm_le
  have hspace : ∀ t : ℝ, ∀ x : Plane, R < ‖x‖ → φ (t, x) = 0 := by
    intro t x hx
    by_contra hne
    have hp : (t, x) ∈ tsupport φ := subset_closure hne
    exact (not_le_of_gt hx) ((norm_snd_le (t, x)).trans (hbound _ hp))
  have houtside : ∀ t : ℝ, t ∉ Icc a b → ∀ x : Plane, φ (t, x) = 0 := by
    intro t ht x
    by_contra hne
    exact ht (htime (t, x) (subset_closure hne))
  have htrace : ∀ t : ℝ, ∀ x : Plane,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun z => φ (t, z)) x).toLinearMap = 0 :=
    fun t x => (trace_spatial_slice_eq hφ t x).trans (hdiv (t, x))
  obtain ⟨ψ, hsmooth, hcompact, hsupp, hgrad⟩ :=
    CompactStreamSupport.exists_compact_smooth_stream hR.le hφ.smooth htrace hspace houtside
  refine ⟨ψ, ⟨hsmooth, hcompact, ?_⟩, hgrad⟩
  intro p hp
  have ht := (hsupp hp).1
  exact ⟨⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩, mem_univ _⟩

end EulerLean.Euler.InteriorTestStream

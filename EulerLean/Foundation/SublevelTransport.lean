import EulerLean.Foundation.ContinuousSupportStop

/-!
# Sublevel transport from actual boundary transport

A continuous scalar path cannot change sides of a level if every contact
with that level forces its initial value onto the level. This is proved
by the primary intermediate value theorem in both crossing orientations.

For actual injective point maps, equality of the transported level set
with the current level set derives that contact condition. The result is
pointwise strict-sublevel membership and literal constant-indicator
transport; actual surjectivity also gives equality of the transported sets.
No measure, RLF, boundary trajectory, radial-gauge continuity or PDE is
constructed or assumed implicitly. The contour application must derive
the displayed map, continuity and boundary-image hypotheses separately.
-/

namespace EulerLean.SublevelTransport
open Set

theorem lt_level_iff {f : ℝ → ℝ} {T c t : ℝ}
    (hf : ContinuousOn f (Icc 0 T))
    (hb : ∀ s ∈ Icc (0 : ℝ) T, f s = c ↔ f 0 = c)
    (ht : t ∈ Icc (0 : ℝ) T) : f t < c ↔ f 0 < c := by
  have hcont := hf.mono (Icc_subset_Icc le_rfl ht.2)
  constructor
  · intro hlt
    by_contra hn
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc' ht.1 hcont
      (show c ∈ Icc (f t) (f 0) from ⟨hlt.le, le_of_not_gt hn⟩)
    have hzero := (hb s ⟨hs.1, hs.2.trans ht.2⟩).mp he
    exact hlt.ne ((hb t ht).mpr hzero)
  · intro hlt
    by_contra hn
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht.1 hcont
      (show c ∈ Icc (f 0) (f t) from ⟨hlt.le, le_of_not_gt hn⟩)
    exact hlt.ne ((hb s ⟨hs.1, hs.2.trans ht.2⟩).mp he)

theorem strict_sublevel_of_boundary_image {E : Type*} {g : ℝ → E → ℝ}
    {X : ℝ → E → E} {T c : ℝ}
    (hX : ∀ t ∈ Icc (0 : ℝ) T, Function.Injective (X t))
    (hcont : ∀ x, ContinuousOn (fun t ↦ g t (X t x)) (Icc 0 T))
    (hzero : ∀ x, X 0 x = x)
    (himage : ∀ t ∈ Icc (0 : ℝ) T,
      X t '' {x | g 0 x = c} = {x | g t x = c}) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, g t (X t x) < c ↔ g 0 x < c := by
  intro t ht x
  have hb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      g s (X s x) = c ↔ g 0 (X 0 x) = c := by
    rw [hzero]
    constructor
    · intro he
      have hm : X s x ∈ X s '' {z | g 0 z = c} := by
        rw [himage s hs]
        exact he
      obtain ⟨y, hy, hxy⟩ := hm
      exact (hX s hs hxy) ▸ hy
    · intro he
      have hm : X s x ∈ X s '' {z | g 0 z = c} := ⟨x, he, rfl⟩
      rw [himage s hs] at hm
      exact hm
  simpa only [hzero] using lt_level_iff (hcont x) hb ht

theorem sublevel_image {E : Type*} {g : ℝ → E → ℝ} {X : ℝ → E → E} {T c : ℝ}
    (hX : ∀ t ∈ Icc (0 : ℝ) T, Function.Bijective (X t))
    (hcont : ∀ x, ContinuousOn (fun t ↦ g t (X t x)) (Icc 0 T))
    (hzero : ∀ x, X 0 x = x)
    (himage : ∀ t ∈ Icc (0 : ℝ) T,
      X t '' {x | g 0 x = c} = {x | g t x = c}) :
    ∀ t ∈ Icc (0 : ℝ) T,
      X t '' {x | g 0 x < c} = {x | g t x < c} := by
  intro t ht
  have hi := strict_sublevel_of_boundary_image (fun s hs ↦ (hX s hs).1) hcont hzero himage t ht
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hi x).mpr hx
  · intro hy
    obtain ⟨x, rfl⟩ := (hX t ht).2 y
    exact ⟨x, (hi x).mp hy, rfl⟩

theorem indicator_transport {E F : Type*} [Zero F] {g : ℝ → E → ℝ}
    {X : ℝ → E → E} {T c : ℝ}
    (hX : ∀ t ∈ Icc (0 : ℝ) T, Function.Injective (X t))
    (hcont : ∀ x, ContinuousOn (fun t ↦ g t (X t x)) (Icc 0 T))
    (hzero : ∀ x, X 0 x = x)
    (himage : ∀ t ∈ Icc (0 : ℝ) T,
      X t '' {x | g 0 x = c} = {x | g t x = c}) (v : F) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      ({z | g t z < c}.indicator (fun _ ↦ v)) (X t x) =
        ({z | g 0 z < c}.indicator (fun _ ↦ v)) x := by
  intro t ht x
  have hi := strict_sublevel_of_boundary_image hX hcont hzero himage t ht x
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hi]

end EulerLean.SublevelTransport

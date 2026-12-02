import EulerLean.Patch.IntervalCentroidTransport

/-!
# One actual compact physical tube for all transported components

Actual AC center paths give a genuine finite union of continuous compact
images on [0,T]. This fixes the entire physical tube before choosing a
time, component or support point. A strict radius margin puts it inside
the provided open source neighborhoods. No compact-tube existence or
support improvement is assumed.
-/

noncomputable section
namespace EulerLean.Patch.ClusterSupportTube

open Set Filter MeasureTheory Euler
open scoped Topology

def componentTube {ι : Type*} (b : ι → ℝ → Plane) (i : ι) (T R : ℝ) : Set (ℝ × Plane) :=
  (fun p : ℝ × Plane => (p.1, b i p.1 + p.2)) ''
    (Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Plane) R)

def tube {ι : Type*} (b : ι → ℝ → Plane) (T R : ℝ) : Set (ℝ × Plane) :=
  ⋃ i : ι, componentTube b i T R

theorem isCompact_componentTube {ι : Type*} {b : ι → ℝ → Plane} {T R : ℝ}
    (hT : 0 ≤ T) (i : ι) (hb : AbsolutelyContinuousOnInterval (b i) 0 T) :
    IsCompact (componentTube b i T R) := by
  have hbc : ContinuousOn (b i) (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT] using hb.continuousOn
  have hc : ContinuousOn (fun p : ℝ × Plane => (p.1, b i p.1 + p.2))
      (Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Plane) R) :=
    continuousOn_fst.prodMk ((hbc.comp continuousOn_fst (fun _ hp => hp.1)).add continuousOn_snd)
  exact (isCompact_Icc.prod (isCompact_closedBall (0 : Plane) R)).image_of_continuousOn hc

theorem isCompact_tube {ι : Type*} [Finite ι] {b : ι → ℝ → Plane} {T R : ℝ}
    (hT : 0 ≤ T) (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T) :
    IsCompact (tube b T R) := isCompact_iUnion fun i => isCompact_componentTube hT i (hb i)

theorem componentTube_subset_tube {ι : Type*} (b : ι → ℝ → Plane) (i : ι) (T R : ℝ) :
    componentTube b i T R ⊆ tube b T R := subset_iUnion (fun j => componentTube b j T R) i

theorem mem_componentTube_iff {ι : Type*} (b : ι → ℝ → Plane) (i : ι) (T R : ℝ)
    (p : ℝ × Plane) :
    p ∈ componentTube b i T R ↔ p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.closedBall (b i p.1) R := by
  constructor
  · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, heq⟩
    have ht' : t = p.1 := congrArg Prod.fst heq
    have hx : b i t + y = p.2 := congrArg Prod.snd heq
    rw [← ht', ← hx]
    exact ⟨ht, by simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      sub_zero, dist_zero_right] using hy⟩
  · rintro ⟨ht, hx⟩
    refine ⟨(p.1, p.2 - b i p.1), ⟨ht, ?_⟩, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero] using hx
    · simp only [add_sub_cancel]

/-- Genuine source separation makes the actual compact component tubes
disjoint in spacetime. No smoothness of the moving centers is used. -/
theorem disjoint_componentTubes {ι : Type*} {b : ι → ℝ → Plane} {T R ell : ℝ}
    (hR : 2 * R < ell)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖b i t - b j t‖)
    {i j : ι} (hij : i ≠ j) : Disjoint (componentTube b i T R) (componentTube b j T R) := by
  apply Set.disjoint_left.mpr
  intro p hi hj
  have hpi := (mem_componentTube_iff b i T R p).mp hi
  have hpj := (mem_componentTube_iff b j T R p).mp hj
  have hsep' : ell ≤ dist (b i p.1) (b j p.1) := by
    simpa only [dist_eq_norm] using hsep p.1 hpi.1 i j hij
  have hi' : dist (b i p.1) p.2 ≤ R := by
    simpa only [Metric.mem_closedBall, dist_comm] using hpi.2
  have hj' : dist p.2 (b j p.1) ≤ R := hpj.2
  have hd := dist_triangle (b i p.1) p.2 (b j p.1)
  linarith

theorem mem_tube {ι : Type*} (b : ι → ℝ → Plane) {T R t : ℝ} (i : ι)
    (ht : t ∈ Icc (0 : ℝ) T) {x : Plane} (hx : x ∈ Metric.closedBall (b i t) R) :
    (t, x) ∈ tube b T R := by
  apply mem_iUnion.mpr
  refine ⟨i, (t, x - b i t), ⟨ht, ?_⟩, ?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero] using hx
  · simp only [add_sub_cancel]

theorem centers_mem_tube {ι : Type*} (b : ι → ℝ → Plane) {T R t : ℝ} (hR : 0 ≤ R)
    (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : (t, b i t) ∈ tube b T R :=
  mem_tube b i ht (Metric.mem_closedBall_self hR)

theorem tube_subset {ι : Type*} {b : ι → ℝ → Plane} {T R r : ℝ} {S : Set (ℝ × Plane)}
    (hRr : R < r)
    (hS : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ x ∈ Metric.ball (b i t) r, (t, x) ∈ S) :
    tube b T R ⊆ S := by
  intro p hp
  obtain ⟨i, ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩⟩ := mem_iUnion.mp hp
  apply hS t ht i
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact (show ‖y‖ ≤ R by simpa only [Metric.mem_closedBall, dist_zero_right] using hy).trans_lt hRr

theorem ae_support_tube {ι : Type*} {b : ι → ℝ → Plane} {μ : ι → ℝ → Plane → ℝ}
    {T R : ℝ}
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (b i t) R → μ i t x = 0) :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      μ i t x ≠ 0 → (t, x) ∈ tube b T R := by
  intro i t ht
  filter_upwards [hs t ht i] with x hx
  intro hn
  exact mem_tube b i ht (by_contra fun hout => hn (hx hout))

end EulerLean.Patch.ClusterSupportTube

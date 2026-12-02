import EulerLean.Foundation.ContinuousSupportStop
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Order.Lattice

/-!
# Continuous first exits from a finite box with genuine outward jets

Source PDF p.69, Proposition6.7's contradiction-case exit-map argument.
For positive widths on a nonempty finite index set, the actual initial
trace and joint C0 family, together with true signed face jets, derive a
continuous FIRST-contact time and the literal boundary-valued exit map.
Every interior face jet is required ONLY on a genuine entire closed safe
prefix. Initial faces use actual RIGHT within derivatives, with no global
outside-slab jet. Corners require one active face, never a derivative of
max or continuity of derivative paths.

The actual finite Pi norm is the normalized max gauge; primary coordinate
norm equivalences identify it with the literal rectangular box before
first-contact construction. Existing ContinuousSupportStop supplies the
interior-start contact. Compact-prefix value continuity gives the lower
time inequality; the true slope limit gives arbitrarily short strict
escape and the upper inequality, including initial boundary starts.
Only the FIRST contact has the strict-prefix characterization: no later
root uniqueness, nonreturn or all-future monotonicity is asserted.

The input that every candidate really leaves before T is the explicit
contradiction case. No exit time, crossing selection, exit-map continuity,
quiet Euler history or no-retraction certificate is assumed. The actual
Euler family, a continuous observable equal to literal U on the controlled
chart, all other bootstrap improvements, and the topological obstruction
are separate application obligations. No time reset or phase is chosen.
All proofs use existing production/primary tools; private-library search
was read-only and no private module is imported or edited.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.OutwardBoxFirstExit
open Set Filter
open scoped Topology

variable {J : Type*} [Fintype J]

def box (b : J → ℝ) : Set (J → ℝ) := {y | ∀ i, |y i| ≤ b i}
def gauge (b : J → ℝ) (y : J → ℝ) : ℝ := ‖fun i => y i / b i‖

private theorem continuous_gauge (b : J → ℝ) : Continuous (gauge b) := by
  apply Continuous.norm
  exact continuous_pi (fun i => (continuous_apply i : Continuous (fun y : J → ℝ => y i)).div_const (b i))

private theorem gauge_le {b : J → ℝ} (hb : ∀ i, 0 < b i) (y : J → ℝ) :
    gauge b y ≤ 1 ↔ y ∈ box b := by
  rw [gauge, pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Real.norm_eq_abs, abs_div, abs_of_pos (hb _)]
  exact forall_congr' (fun i => by rw [div_le_iff₀ (hb i), one_mul])

private theorem gauge_lt {b : J → ℝ} (hb : ∀ i, 0 < b i) (y : J → ℝ) :
    gauge b y < 1 ↔ ∀ i, |y i| < b i := by
  rw [gauge, pi_norm_lt_iff zero_lt_one]
  simp only [Real.norm_eq_abs, abs_div, abs_of_pos (hb _)]
  exact forall_congr' (fun i => by rw [div_lt_iff₀ (hb i), one_mul])

private theorem interior_box (b : J → ℝ) :
    interior (box b) = {y | ∀ i, |y i| < b i} := by
  have he : box b = Set.pi Set.univ (fun i => Icc (-b i) (b i)) := by
    ext y
    simp only [box, mem_ofPred_eq, mem_univ_pi, mem_Icc, abs_le]
  rw [he, interior_pi_set Set.finite_univ]
  ext y
  simp only [mem_univ_pi, interior_Icc, mem_Ioo, mem_ofPred_eq, abs_lt]

private theorem frontier_box {b : J → ℝ} (hb : ∀ i, 0 < b i) (y : J → ℝ) :
    y ∈ frontier (box b) ↔ gauge b y = 1 := by
  have hc : IsClosed (box b) := by
    have he : box b = {y : J → ℝ | gauge b y ≤ 1} := by
      ext z
      exact (gauge_le hb z).symm
    rw [he]
    exact isClosed_le (continuous_gauge b) continuous_const
  simp only [hc.frontier_eq, Set.mem_sdiff, interior_box, mem_ofPred_eq]
  rw [← gauge_le hb y, ← gauge_lt hb y]
  exact ⟨fun h => le_antisymm h.1 (not_lt.mp h.2), fun h => ⟨h.le, not_lt.mpr h.ge⟩⟩

private theorem active_face {b : J → ℝ} (hb : ∀ i, 0 < b i) {y : J → ℝ}
    (hy : gauge b y = 1) :
    ∃ i : J, ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧ y i = sign * b i := by
  have hle : ∀ i, |y i| ≤ b i := (gauge_le hb y).mp hy.le
  have hn : ¬∀ i, |y i| < b i := by
    intro h
    exact (lt_irrefl (1 : ℝ)) (hy ▸ (gauge_lt hb y).mpr h)
  obtain ⟨i, hi⟩ := not_forall.mp hn
  have he : |y i| = b i := le_antisymm (hle i) (not_lt.mp hi)
  rcases le_or_gt 0 (y i) with hp | hn
  · exact ⟨i, 1, Or.inl rfl, by simpa only [abs_of_nonneg hp, one_mul] using he⟩
  · exact ⟨i, -1, Or.inr rfl, by rw [abs_of_neg hn] at he; linarith⟩

private theorem strict_right {f : ℝ → ℝ} {v t : ℝ}
    (hd : HasDerivWithinAt f v (Ici t) t) (hv : 0 < v) :
    ∀ᶠ s in 𝓝[>] t, f t < f s := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono t (show Ioi t ⊆ Ici t \ {t} from
      fun s hs => ⟨(show t < s from hs).le, by simpa only [mem_singleton_iff] using ne_of_gt (show t < s from hs)⟩))
  filter_upwards [hs.eventually (lt_mem_nhds hv), self_mem_nhdsWithin] with s hs hst
  rw [slope_def_field] at hs
  exact sub_pos.mp ((div_pos_iff.mp hs).resolve_right
    (fun h => (not_lt.mpr (sub_pos.mpr hst).le) h.2)).1


/-- In the contradiction case, genuine outward face jets construct a continuous
first-exit map, including corners and boundary starting points. -/
theorem exists_exit_map [Nonempty J] {b : J → ℝ} (hb : ∀ i, 0 < b i)
    {T : ℝ} (hT : 0 < T) (U : box b → ℝ → J → ℝ)
    (hU : Continuous (fun z : box b × Icc (0 : ℝ) T => U z.1 z.2))
    (hInit : ∀ x : box b, U x 0 = x.1)
    (hFace : ∀ (x : box b) (t : ℝ), t ∈ Ioo (0 : ℝ) T →
      (∀ s ∈ Icc (0 : ℝ) t, U x s ∈ box b) →
      ∀ (i : J) (sign : ℝ), (sign = 1 ∨ sign = -1) → U x t i = sign * b i →
      ∃ v : ℝ, HasDerivAt (fun s => U x s i) v t ∧ 0 < sign * v)
    (hInitialFace : ∀ (x : box b) (i : J) (sign : ℝ),
      (sign = 1 ∨ sign = -1) → x.1 i = sign * b i →
      ∃ v : ℝ, HasDerivWithinAt (fun s => U x s i) v (Ici 0) 0 ∧ 0 < sign * v)
    (hLeave : ∀ x : box b, ∃ t ∈ Ioo (0 : ℝ) T, U x t ∉ box b) :
    ∃ tau : box b → ℝ, Continuous tau ∧
      (∀ x : box b, tau x ∈ Ico (0 : ℝ) T ∧ U x (tau x) ∈ frontier (box b) ∧
        ∀ s ∈ Ico (0 : ℝ) (tau x), U x s ∈ interior (box b)) ∧
      (∀ (x : box b) (e : ℝ), 0 < e →
        ∃ s ∈ Ioo (tau x) T, s < tau x + e ∧ U x s ∉ box b) ∧
      Continuous (fun x : box b => U x (tau x)) ∧
      ∀ x : box b, x.1 ∈ frontier (box b) → tau x = 0 ∧ U x (tau x) = x.1 := by
  have hG : Continuous (fun z : box b × Icc (0 : ℝ) T => gauge b (U z.1 z.2)) :=
    (continuous_gauge b).comp hU
  have hPath (x : box b) : ContinuousOn (fun t => gauge b (U x t)) (Icc (0 : ℝ) T) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hG.comp (continuous_const.prodMk continuous_id)
  have hStart (x : box b) : gauge b (U x 0) ≤ 1 := by
    rw [hInit x]
    exact (gauge_le hb x.1).mpr x.2
  have hex (x : box b) : ∃ t : ℝ, t ∈ Ico (0 : ℝ) T ∧ gauge b (U x t) = 1 ∧
      ∀ s ∈ Ico (0 : ℝ) t, gauge b (U x s) < 1 := by
    by_cases he : gauge b (U x 0) = 1
    · refine ⟨0, ⟨le_rfl, hT⟩, he, ?_⟩
      intro s hs
      exact False.elim ((not_lt_of_ge hs.1) hs.2)
    have h0 : gauge b (U x 0) < 1 := lt_of_le_of_ne (hStart x) he
    obtain ⟨t, ht, hbad⟩ := hLeave x
    have hbadG : 1 < gauge b (U x t) := lt_of_not_ge (fun h => hbad ((gauge_le hb _).mp h))
    obtain ⟨a, ha, hga, hprior⟩ := ContinuousSupportStop.exists_first_contact ht.1.le
      ((hPath x).mono (Icc_subset_Icc le_rfl ht.2.le)) h0
      ⟨t, right_mem_Icc.mpr ht.1.le, hbadG.le⟩
    exact ⟨a, ⟨ha.1.le, ha.2.trans_lt ht.2⟩, hga, hprior⟩
  choose tau htau using hex
  have hSafe (x : box b) : ∀ s ∈ Icc (0 : ℝ) (tau x), U x s ∈ box b := by
    intro s hs
    apply (gauge_le hb _).mp
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · exact (htau x).2.2 s ⟨hs.1, hlt⟩ |>.le
    · exact (htau x).2.1.le
  have hRight (x : box b) : ∀ᶠ s in 𝓝[>] (tau x), U x s ∉ box b := by
    obtain ⟨i, sign, hsign, hvalue⟩ := active_face hb (htau x).2.1
    have hD : ∃ v : ℝ, HasDerivWithinAt (fun s => U x s i) v (Ici (tau x)) (tau x) ∧
        0 < sign * v := by
      by_cases hz : tau x = 0
      · have he : x.1 i = sign * b i := by
          rw [← hInit x]
          simpa only [hz] using hvalue
        simpa only [hz] using hInitialFace x i sign hsign he
      · have hp : 0 < tau x := lt_of_le_of_ne (htau x).1.1 (Ne.symm hz)
        obtain ⟨v, hv, hpos⟩ := hFace x (tau x) ⟨hp, (htau x).1.2⟩ (hSafe x) i sign hsign hvalue
        exact ⟨v, hv.hasDerivWithinAt, hpos⟩
    obtain ⟨v, hv, hpos⟩ := hD
    have he : sign * U x (tau x) i = b i := by
      rw [hvalue]
      rcases hsign with rfl | rfl <;> ring
    filter_upwards [strict_right (hv.const_mul sign) hpos] with s hs
    have hg : b i < sign * U x s i := by simpa only [he] using hs
    have hle : sign * U x s i ≤ |U x s i| := by
      rcases hsign with rfl | rfl
      · simpa only [one_mul] using le_abs_self (U x s i)
      · simpa only [neg_one_mul] using neg_le_abs (U x s i)
    exact fun h => (not_lt_of_ge (h i)) (hg.trans_le hle)
  have hCont : Continuous tau := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_order.mpr
    constructor
    · intro l hl
      by_cases hl0 : l < 0
      · exact Eventually.of_forall (fun y => hl0.trans_le (htau y).1.1)
      let K : Set (Icc (0 : ℝ) T) := {t | (t : ℝ) ≤ l}
      have hK : IsCompact K := (isClosed_le continuous_subtype_val continuous_const).isCompact
      have hNear : ∀ᶠ y in 𝓝 x, ∀ t ∈ K, gauge b (U y t) < 1 :=
        hK.eventually_forall_of_forall_eventually (fun t ht =>
          hG.continuousAt.eventually (gt_mem_nhds ((htau x).2.2 t
            ⟨t.2.1, (show (t : ℝ) ≤ l from ht).trans_lt hl⟩)))
      filter_upwards [hNear] with y hy
      by_contra hn
      have hyK : (⟨tau y, (htau y).1.1, (htau y).1.2.le⟩ : Icc (0 : ℝ) T) ∈ K := not_lt.mp hn
      have hh := hy _ hyK
      change gauge b (U y (tau y)) < 1 at hh
      rw [(htau y).2.1] at hh
      exact (lt_irrefl (1 : ℝ)) hh
    · intro u hu
      have hLT : ∀ᶠ s in 𝓝[>] (tau x), s < min T u :=
        (eventually_lt_nhds (lt_min (htau x).1.2 hu)).filter_mono nhdsWithin_le_nhds
      obtain ⟨s, hsBad, hsLT, hsGT⟩ := ((hRight x).and (hLT.and self_mem_nhdsWithin)).exists
      have hsT : s ∈ Icc (0 : ℝ) T :=
        ⟨(htau x).1.1.trans hsGT.le, (lt_min_iff.mp hsLT).1.le⟩
      have hbadG : 1 < gauge b (U x s) := lt_of_not_ge (fun h => hsBad ((gauge_le hb _).mp h))
      have hFixed : Continuous (fun y : box b => gauge b (U y s)) :=
        hG.comp (continuous_id.prodMk (continuous_const (y := (⟨s, hsT⟩ : Icc (0 : ℝ) T))))
      filter_upwards [hFixed.continuousAt.eventually (lt_mem_nhds hbadG)] with y hy
      have hle : tau y ≤ s := by
        by_contra hn
        have hh := (htau y).2.2 s ⟨hsT.1, lt_of_not_ge hn⟩
        exact (not_lt_of_gt hy) hh
      exact hle.trans_lt (lt_min_iff.mp hsLT).2
  have hExitC : Continuous (fun x : box b => U x (tau x)) :=
    hU.comp (continuous_id.prodMk (hCont.subtype_mk (fun x =>
      ⟨(htau x).1.1, (htau x).1.2.le⟩)))
  refine ⟨tau, hCont, ?_, ?_, hExitC, ?_⟩
  · intro x
    refine ⟨(htau x).1, (frontier_box hb _).mpr (htau x).2.1, ?_⟩
    intro s hs
    rw [interior_box]
    exact (gauge_lt hb _).mp ((htau x).2.2 s hs)
  · intro x e he
    have hLT : ∀ᶠ s in 𝓝[>] (tau x), s < min T (tau x + e) :=
      (eventually_lt_nhds (lt_min (htau x).1.2 (by linarith only [he]))).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hsBad, hsLT, hsGT⟩ := ((hRight x).and (hLT.and self_mem_nhdsWithin)).exists
    exact ⟨s, ⟨hsGT, (lt_min_iff.mp hsLT).1⟩, (lt_min_iff.mp hsLT).2, hsBad⟩
  · intro x hx
    have hg : gauge b (U x 0) = 1 := by rw [hInit x]; exact (frontier_box hb x.1).mp hx
    have hz : tau x = 0 := by
      by_contra hn
      have hp : 0 < tau x := lt_of_le_of_ne (htau x).1.1 (Ne.symm hn)
      have hh := (htau x).2.2 0 ⟨le_rfl, hp⟩
      exact (lt_irrefl (1 : ℝ)) (hg ▸ hh)
    exact ⟨hz, by rw [hz, hInit x]⟩

end EulerLean.OutwardBoxFirstExit

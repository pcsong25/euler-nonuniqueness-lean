import EulerLean.Patch.MaterialCombinedGeometricStop
import EulerLean.Patch.ReceiverMaterialSupremum
import EulerLean.Patch.OriginalSectionTimeContinuity
import EulerLean.Patch.BootstrapPatchQuantity

/-!
# Physical first sections for Definition 4.1

Only actual hits on the current closed prefix introduce section times.
The radius section is sought after the positive difference crossing.
The prescribed finest triggered configuration has its outgoing section at
zero. The quiet history remains in the chart throughout.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSectionTimes
open Set Euler Vortex Scales HierarchySourceCurrentWeightedDefectC1
open MaterialCombinedGeometricStop

def hits (F : ℝ → ℝ) (a H level : ℝ) : Set ℝ := {t ∈ Icc a H | F t = level}

def first (F : ℝ → ℝ) (a H level : ℝ) : Option ℝ := by
  classical
  exact if (hits F a H level).Nonempty then some (sInf (hits F a H level)) else none

theorem first_eq_none {F : ℝ → ℝ} {a H level : ℝ} :
    first F a H level = none ↔ ∀ t ∈ Icc a H, F t ≠ level := by
  classical
  by_cases h : (hits F a H level).Nonempty
  · obtain ⟨t, ht, he⟩ := h
    simp only [first, if_pos (show (hits F a H level).Nonempty from ⟨t, ht, he⟩),
      Option.some_ne_none, false_iff]
    exact fun h => h t ht he
  · exact ⟨fun _ t ht he => h ⟨t, ht, he⟩, fun _ => if_neg h⟩

theorem first_spec {F : ℝ → ℝ} {a H level t : ℝ} (hc : ContinuousOn F (Icc a H)) :
    first F a H level = some t ↔ t ∈ Icc a H ∧ F t = level ∧
      ∀ s ∈ Ico a t, F s ≠ level := by
  classical
  let E := hits F a H level
  have hcompact : IsCompact E := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := level))) (fun _ h => h.1)
  by_cases hE : E.Nonempty
  · have hmin : IsLeast E (sInf E) := hcompact.isLeast_sInf hE
    have he : first F a H level = some (sInf E) := if_pos hE
    rw [he, Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨hmin.1.1, hmin.1.2, ?_⟩
      intro s hs hval
      exact hs.2.not_ge (hmin.2 ⟨⟨hs.1, hs.2.le.trans hmin.1.1.2⟩, hval⟩)
    · rintro ⟨ht, hval, hprev⟩
      apply le_antisymm (hmin.2 ⟨ht, hval⟩)
      exact le_of_not_gt fun h => hprev _ ⟨hmin.1.1.1, h⟩ hmin.1.2
  · have he : first F a H level = none := if_neg hE
    rw [he]
    constructor
    · intro h
      cases h
    · intro h
      exact (hE ⟨t, h.1, h.2.1⟩).elim

theorem first_mem {F : ℝ → ℝ} {a H level t : ℝ} (hf : first F a H level = some t) :
    t ∈ Icc a H := by
  classical
  by_cases hh : (hits F a H level).Nonempty
  · rw [first, if_pos hh, Option.some.injEq] at hf
    subst t
    obtain ⟨u, hu⟩ := hh
    have hlo : ∀ x ∈ hits F a H level, a ≤ x := fun _ hx => hx.1.1
    exact ⟨le_csInf ⟨u, hu⟩ hlo, (csInf_le ⟨a, hlo⟩ hu).trans hu.1.2⟩
  · simp [first, hh] at hf

abbrev Tags := Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ

def shapeRadius (q L : ℝ) (n : ℕ) (μ : Tags) (t : ℝ) : ℝ :=
  let z := (axes q L n (μ 1) t).1
  Intrinsic.R z.1 z.2

def sections (q L : ℝ) (N : ℕ) (H hStar Rout : ℝ) (μ : Tags) : ℕ → Option ℝ × Option ℝ
  | 0 => (none, some 0)
  | k+1 =>
    let n := N-(k+1)
    let donor := (sections q L N H hStar Rout μ k).2
    let pos := donor.bind fun te => first (physicalDifference q L n μ) te H hStar
    (pos, pos.bind fun te => first (shapeRadius q L n μ) te H Rout)

def positive (q L : ℝ) (N n : ℕ) (H hStar Rout : ℝ) (μ : Tags) : Option ℝ :=
  if n ≤ N then (sections q L N H hStar Rout μ (N-n)).1 else none

def outgoing (q L : ℝ) (N n : ℕ) (H hStar Rout : ℝ) (μ : Tags) : Option ℝ :=
  if n ≤ N then (sections q L N H hStar Rout μ (N-n)).2 else none

theorem section_mem {q L H hStar Rout : ℝ} {N : ℕ} (hH : 0 ≤ H) (μ : Tags) (k : ℕ) :
    let p := sections q L N H hStar Rout μ k
    (∀ t, p.1 = some t → t ∈ Icc 0 H) ∧ (∀ t, p.2 = some t → t ∈ Icc 0 H) := by
  induction k with
  | zero => simpa [sections] using hH
  | succ k ih =>
    dsimp only [sections]
    cases he : (sections q L N H hStar Rout μ k).2 with
    | none => simp
    | some te =>
      simp only [Option.bind_some]
      have hte := ih.2 te he
      have hp {t} (hh : first (physicalDifference q L (N-(k+1)) μ) te H hStar = some t) :
          t ∈ Icc 0 H :=
        ⟨hte.1.trans (first_mem hh).1, (first_mem hh).2⟩
      refine ⟨fun _ => hp, ?_⟩
      cases hs : first (physicalDifference q L (N-(k+1)) μ) te H hStar with
      | none => simp
      | some ts =>
        intro t hh
        have ht := first_mem (show first (shapeRadius q L (N-(k+1)) μ) ts H Rout = some t from hh)
        exact ⟨(hp hs).1.trans ht.1, ht.2⟩

theorem ordinary_sections {q L H hStar Rout : ℝ} {N n : ℕ} (hn : n < N) (μ : Tags) :
    positive q L N n H hStar Rout μ =
      (outgoing q L N (n+1) H hStar Rout μ).bind (fun te => first (physicalDifference q L n μ) te H hStar) ∧
    outgoing q L N n H hStar Rout μ =
      (positive q L N n H hStar Rout μ).bind (fun t => first (shapeRadius q L n μ) t H Rout) := by
  have hsucc : n+1 ≤ N := hn
  have hdepth : N-n = (N-(n+1))+1 := by omega
  have hindex : N-((N-(n+1))+1) = n := by omega
  simp only [positive, outgoing, if_pos hn.le, if_pos hsucc, hdepth, sections, hindex, and_self]

inductive Stage where
  | chart | arc | pair
  deriving DecidableEq

/-- Both adjacent stage estimates can be applied at a transition time. -/
def inStage (q L : ℝ) (N n : ℕ) (H hStar Rout : ℝ) (μ : Tags) (mode : Fin 2)
    (stage : Stage) (t : ℝ) : Prop :=
  let pos := positive q L N n H hStar Rout μ
  let out := outgoing q L N n H hStar Rout μ
  match stage with
  | .chart => mode = 0 ∨ (n < N ∧ ∀ te, pos = some te → t ≤ te)
  | .arc => mode = 1 ∧ n < N ∧ (∃ te ≤ t, pos = some te) ∧ ∀ to_, out = some to_ → t ≤ to_
  | .pair => mode = 1 ∧ ∃ to_ ≤ t, out = some to_

theorem top_pair {q L H hStar Rout t : ℝ} (N : ℕ) (μ : Tags) (ht : 0 ≤ t) :
    positive q L N N H hStar Rout μ = none ∧ outgoing q L N N H hStar Rout μ = some 0 ∧
    inStage q L N N H hStar Rout μ 1 .pair t ∧
    ¬inStage q L N N H hStar Rout μ 1 .arc t ∧ ¬inStage q L N N H hStar Rout μ 1 .chart t := by
  simp [positive, outgoing, inStage, sections, ht]

theorem covers {q L H hStar Rout t : ℝ} {N n : ℕ} (hn : n ≤ N) (μ : Tags)
    (mode : Fin 2) (ht : 0 ≤ t) : ∃ stage, inStage q L N n H hStar Rout μ mode stage t := by
  fin_cases mode
  · exact ⟨.chart, Or.inl rfl⟩
  rcases lt_or_eq_of_le hn with hlt | rfl
  · by_cases hpre : ∀ te, positive q L N n H hStar Rout μ = some te → t ≤ te
    · exact ⟨.chart, Or.inr ⟨hlt, hpre⟩⟩
    push Not at hpre
    obtain ⟨te, hte, he⟩ := hpre
    by_cases harc : ∀ to_, outgoing q L N n H hStar Rout μ = some to_ → t ≤ to_
    · exact ⟨.arc, rfl, hlt, ⟨te, he.le, hte⟩, harc⟩
    push Not at harc
    obtain ⟨to_, hout, hlt'⟩ := harc
    exact ⟨.pair, rfl, to_, hlt'.le, hout⟩
  · exact ⟨.pair, (top_pair _ μ ht).2.2.1⟩

end EulerLean.Patch.BootstrapSectionTimes

import EulerLean.Euler.BoundedEulerWindowPressure
import Mathlib.MeasureTheory.Function.Floor

/-!
# A single bounded Euler history on all nonnegative times

Every finite scaled datum has a canonical unit solution. After returning
to physical variables, uniqueness identifies the fields on all overlaps.
One countable choice of covering windows supplies a jointly measurable
pressure, with the correct spatial pressure class on every other window.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.BoundedEulerGlobalFields
open Set MeasureTheory BoundedEulerCanonicalWindow
open scoped ENNReal

structure Family (p : ℝ) (hp : 1 < p) (f : Plane → ℝ) where
  chart : ∀ s : ℝ, LagrangianEulerEvolution p hp (fun x => s * f x)
  regular : ∀ s, Regular (chart s)
  conclusions : ∀ s, Theorem12EvolutionConclusions (chart s)

theorem exists_family (p : ℝ) (hp : 1 < p) {f : Plane → ℝ}
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume) (hc : HasCompactSupport f) :
    Nonempty (Family p hp f) := by
  have h (s : ℝ) := exists_regular p hp (f := fun x => s * f x)
    (h1.const_smul s) (hTop.const_smul s) (scaled_datum_compact hc s)
  exact ⟨⟨fun s => (h s).choose, fun s => (h s).choose_spec.1, fun s => (h s).choose_spec.2⟩⟩

structure Slice where
  vorticity : Plane → ℝ
  velocity : Plane → Plane
  pressure : Plane → ℝ
  flow : Plane → Plane
  inverse : Plane → Plane

structure Agree (x y : Slice) : Prop where
  vorticity : x.vorticity = y.vorticity
  velocity : x.velocity = y.velocity
  pressure : x.pressure =ᵐ[volume] y.pressure
  flow : x.flow = y.flow
  inverse : x.inverse = y.inverse

theorem Agree.symm {x y : Slice} (h : Agree x y) : Agree y x :=
  ⟨h.vorticity.symm, h.velocity.symm, h.pressure.symm, h.flow.symm, h.inverse.symm⟩

variable {p : ℝ} {hp : 1 < p} {f : Plane → ℝ}

def physical (A : Family p hp f) (s t : ℝ) : Slice where
  vorticity := s⁻¹ • (A.chart s).vorticity (t / s)
  velocity := s⁻¹ • (A.chart s).velocity (t / s)
  pressure := (s⁻¹) ^ 2 • (A.chart s).pressure (t / s)
  flow := (A.chart s).flow (t / s)
  inverse := (A.chart s).inverseFlow (t / s)

theorem agrees_of_le (A : Family p hp f)
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume) (hc : HasCompactSupport f)
    {s S t : ℝ} (hs : 0 < s) (hle : s ≤ S) (ht : t ∈ Icc 0 s) :
    Agree (physical A s t) (physical A S t) := by
  have hS := hs.trans_le hle
  have ht' : t / s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hs.le, (div_le_one hs).mpr ht.2⟩
  obtain ⟨hX, hY, hu, hw⟩ := overlap hs hle h1 hTop hc (A.regular s) (A.regular S) ht'
  have hP := pressure_overlap hs hle h1 hTop hc (A.regular s) (A.regular S) ht'
  have hclock : s / S * (t / s) = t / S := by field_simp
  have hscale : s⁻¹ * (s / S) = S⁻¹ := by field_simp
  rw [hclock] at hX hY hu hw hP
  refine ⟨?_, ?_, ?_, hX, hY⟩
  · change s⁻¹ • (A.chart s).vorticity (t / s) = _
    rw [hw, smul_smul, hscale]
    rfl
  · change s⁻¹ • (A.chart s).velocity (t / s) = _
    rw [hu, smul_smul, hscale]
    rfl
  · filter_upwards [hP] with x hx
    change (s⁻¹) ^ 2 * (A.chart s).pressure (t / s) x =
      (S⁻¹) ^ 2 * (A.chart S).pressure (t / S) x
    rw [hx]
    change (s⁻¹) ^ 2 * ((s / S) ^ 2 * (A.chart S).pressure (t / S) x) = _
    rw [← mul_assoc, ← mul_pow, hscale]

def horizon (n : ℕ) : ℝ := (n : ℝ) + 1

theorem horizon_pos (n : ℕ) : 0 < horizon n := by unfold horizon; positivity

def global (A : Family p hp f) (t : ℝ) : Slice := physical A (horizon ⌈t⌉₊) t

theorem window (A : Family p hp f)
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume) (hc : HasCompactSupport f)
    {s t : ℝ} (hs : 0 < s) (ht : t ∈ Icc 0 s) : Agree (global A t) (physical A s t) := by
  have hcover : t ≤ horizon ⌈t⌉₊ := (Nat.le_ceil t).trans (by unfold horizon; linarith)
  rcases le_total (horizon ⌈t⌉₊) s with h | h
  · exact agrees_of_le A h1 hTop hc (horizon_pos _) h ⟨ht.1, hcover⟩
  · exact (agrees_of_le A h1 hTop hc hs h ht).symm

theorem measurable_pressure_on_window (A : Family p hp f) (s : ℝ) :
    Measurable (fun z : ℝ × Plane => (physical A s z.1).pressure z.2) := by
  have hP := (A.regular s).pressure.1.measurable
  have hcoord : Measurable (fun z : ℝ × Plane => (z.1 / s, z.2)) :=
    (measurable_fst.div_const s).prodMk measurable_snd
  change Measurable (fun z : ℝ × Plane => (s⁻¹) ^ 2 *
    Function.uncurry (A.chart s).pressure (z.1 / s, z.2))
  exact measurable_const.mul (hP.comp hcoord)

theorem measurable_pressure (A : Family p hp f) :
    Measurable (fun z : ℝ × Plane => (global A z.1).pressure z.2) := by
  let F (z : ℕ × (ℝ × Plane)) := (physical A (horizon z.1) z.2.1).pressure z.2.2
  have hall : Measurable F := measurable_from_prod_countable_right
    (fun n => measurable_pressure_on_window A (horizon n))
  have ht : Measurable (fun z : ℝ × Plane => (⌈z.1⌉₊, z)) :=
    (Nat.measurable_ceil.comp measurable_fst).prodMk measurable_id
  change Measurable (F ∘ (fun z : ℝ × Plane => (⌈z.1⌉₊, z)))
  exact hall.comp ht

end EulerLean.Euler.BoundedEulerGlobalFields

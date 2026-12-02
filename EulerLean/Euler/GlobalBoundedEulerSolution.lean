import EulerLean.Euler.BoundedEulerGlobalEvolution

/-!
# Existence and uniqueness of the global forward bounded Euler evolution

For each horizon T > 0 the time change t ↦ Tt gives a full Euler evolution
from T times the initial vorticity, with all five fields prescribed by the
same physical history. In particular one pressure works on every window.
Uniqueness of the forward maps holds for a common conull set of labels on
the entire half-line, by intersecting the exceptional sets at integer horizons.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.GlobalBoundedEulerSolution
open Set MeasureTheory BoundedEulerCanonicalWindow BoundedEulerGlobalFields

variable {p : ℝ} {hp : 1 < p} {f : Plane → ℝ}

structure Window (g : ℝ → Slice) (T : ℝ)
    (e : LagrangianEulerEvolution p hp (fun x => T * f x)) : Prop where
  vorticity : e.vorticity = fun t => T • (g (T*t)).vorticity
  velocity : e.velocity = fun t => T • (g (T*t)).velocity
  pressure : e.pressure = fun t => T ^ 2 • (g (T*t)).pressure
  flow : e.flow = fun t => (g (T*t)).flow
  inverse : e.inverseFlow = fun t => (g (T*t)).inverse

def IsSolution (p : ℝ) (hp : 1 < p) (f : Plane → ℝ) (g : ℝ → Slice) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ e : LagrangianEulerEvolution p hp (fun x => T * f x), Window g T e

def SameFields (g G : ℝ → Slice) : Prop :=
  (∀ t : ℝ, 0 ≤ t → (g t).vorticity =ᵐ[volume] (G t).vorticity ∧
    (g t).velocity =ᵐ[volume] (G t).velocity ∧ (g t).inverse =ᵐ[volume] (G t).inverse) ∧
  ∀ᵐ x ∂(volume : Measure Plane), ∀ t : ℝ, 0 ≤ t → (g t).flow x = (G t).flow x

theorem uniqueness_on_window {g G : ℝ → Slice} (hg : IsSolution p hp f g)
    (hG : IsSolution p hp f G) (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume)
    (hc : HasCompactSupport f) {T : ℝ} (hT : 0 < T) :
    (∀ t ∈ Icc (0 : ℝ) T, (g t).vorticity =ᵐ[volume] (G t).vorticity ∧
      (g t).velocity =ᵐ[volume] (G t).velocity ∧ (g t).inverse =ᵐ[volume] (G t).inverse) ∧
    ∀ᵐ x ∂(volume : Measure Plane), ∀ t ∈ Icc (0 : ℝ) T, (g t).flow x = (G t).flow x := by
  obtain ⟨e, he⟩ := hg T hT
  obtain ⟨E, hE⟩ := hG T hT
  obtain ⟨hw, hu, hX, hY⟩ := BoundedEulerClassUniqueness.uniqueness e E
    (h1.const_smul T) (hTop.const_smul T) (scaled_datum_compact hc T)
  have j {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : t/T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have clock (t : ℝ) : T * (t/T) = t := by field_simp
  constructor
  · intro t ht
    have hw' := hw _ (j ht)
    have hu' := hu _ (j ht)
    have hY' := hY _ (j ht)
    simp only [he.vorticity, hE.vorticity, clock] at hw'
    simp only [he.velocity, hE.velocity, clock] at hu'
    simp only [he.inverse, hE.inverse, clock] at hY'
    refine ⟨?_, ?_, hY'⟩
    · exact hw'.mono fun x hx => mul_left_cancel₀ hT.ne' hx
    · filter_upwards [hu'] with x hx
      have h := congrArg (fun z : Plane => T⁻¹ • z) hx
      simpa only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hT.ne', one_smul] using h
  · filter_upwards [hX] with x hx
    intro t ht
    simpa only [he.flow, hE.flow, clock] using hx _ (j ht)

theorem uniqueness {g G : ℝ → Slice} (hg : IsSolution p hp f g)
    (hG : IsSolution p hp f G) (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume)
    (hc : HasCompactSupport f) : SameFields g G := by
  have h (n : ℕ) := uniqueness_on_window hg hG h1 hTop hc (horizon_pos n)
  have hcover (t : ℝ) (ht : 0 ≤ t) : t ∈ Icc 0 (horizon ⌈t⌉₊) :=
    ⟨ht, (Nat.le_ceil t).trans (by unfold horizon; linarith)⟩
  refine ⟨fun t ht => (h _).1 t (hcover t ht), ?_⟩
  have hall := ae_all_iff.mpr (fun n : ℕ => (h n).2)
  filter_upwards [hall] with x hx
  exact fun t ht => hx _ t (hcover t ht)

theorem exists_unique_global (p : ℝ) (hp : 1 < p) {f : Plane → ℝ}
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume) (hc : HasCompactSupport f) :
    ∃ g : ℝ → Slice, IsSolution p hp f g ∧
      (∀ T : ℝ, 0 < T → ∃ e : LagrangianEulerEvolution p hp (fun x => T * f x),
        Window g T e ∧ Theorem12EvolutionConclusions e) ∧
      (∀ t : ℝ, 0 ≤ t →
        (∃ Φ : Plane ≃ₜ Plane, ⇑Φ = (g t).flow ∧ ⇑Φ.symm = (g t).inverse ∧
          MeasurePreserving Φ volume volume) ∧ ∀ x, (g t).vorticity x = f ((g t).inverse x)) ∧
      ∀ G : ℝ → Slice, IsSolution p hp f G → SameFields g G := by
  obtain ⟨A⟩ := exists_family p hp h1 hTop hc
  have he (T : ℝ) (hT : 0 < T) : Window (global A) T (normalizedEvolution A h1 hTop hc hT) :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hsol : IsSolution p hp f (global A) :=
    fun T hT => ⟨normalizedEvolution A h1 hTop hc hT, he T hT⟩
  exact ⟨global A, hsol, fun T hT => ⟨_, he T hT, normalized_conclusions A h1 hTop hc hT⟩,
    fun _ ht => physical_transport A h1 hTop hc ht,
    fun _ hG => uniqueness hsol hG h1 hTop hc⟩

end EulerLean.Euler.GlobalBoundedEulerSolution

import EulerLean.Euler.BoundedEulerGlobalFields
import EulerLean.Euler.ClosedSlabWindowTransfer

/-!
# Every finite window of the same global bounded Euler solution

For each real horizon T > 0 the normalization of one history on [0,T]
is an actual unforced Euler evolution on [0,1] from T times the original
datum. The five global fields, including one pressure, precede the
quantifier over horizons. The transported vorticity is the literal
inverse composition. The maps are measure-preserving homeomorphisms.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.BoundedEulerGlobalFields
open Set MeasureTheory WeakEquation BoundedEulerCanonicalWindow
open scoped ENNReal

def scale (s : ℝ) (x : Slice) : Slice where
  vorticity := s • x.vorticity
  velocity := s • x.velocity
  pressure := s ^ 2 • x.pressure
  flow := x.flow
  inverse := x.inverse

theorem Agree.scale {x y : Slice} (h : Agree x y) (s : ℝ) :
    Agree (scale s x) (scale s y) :=
  ⟨congrArg (s • ·) h.vorticity, congrArg (s • ·) h.velocity,
    h.pressure.mono (fun _ hx => congrArg (s ^ 2 * ·) hx), h.flow, h.inverse⟩

variable {p : ℝ} {hp : 1 < p} {f : Plane → ℝ}

def atTime {g : Plane → ℝ} (e : LagrangianEulerEvolution p hp g) (t : ℝ) : Slice :=
  ⟨e.vorticity t, e.velocity t, e.pressure t, e.flow t, e.inverseFlow t⟩

theorem normalized (A : Family p hp f)
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume) (hc : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Agree (scale s (global A (s*t))) (atTime (A.chart s) t) := by
  have h := (window A h1 hTop hc hs
    (show s*t ∈ Icc 0 s from ⟨mul_nonneg hs.le ht.1, mul_le_of_le_one_right hs.le ht.2⟩)).scale s
  have hclock : s*t/s = t := by field_simp
  have hscaled : scale s (physical A s (s*t)) = atTime (A.chart s) t := by
    simp only [scale, physical, atTime, hclock, smul_smul, ← mul_pow,
      mul_inv_cancel₀ hs.ne', one_smul, one_pow]
  rwa [hscaled] at h

private theorem measurable_dilated_pressure (P : ℝ × Plane → ℝ) (h : Measurable P) (s : ℝ) :
    Measurable (fun z : ℝ × Plane => s ^ 2 * P (s * z.1, z.2)) := by
  have hcoord : Measurable (fun z : ℝ × Plane => (s*z.1, z.2)) :=
    (measurable_const.mul measurable_fst).prodMk measurable_snd
  exact measurable_const.mul (h.comp hcoord)

private theorem product_eq {P Q : ℝ × Plane → ℝ} (hP : Measurable P) (hQ : Measurable Q)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane), P (t,x) = Q (t,x)) :
    P =ᵐ[spacetimeVolume] Q := by
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hP hQ)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact h t (Ioo_subset_Icc_self ht)

theorem normalized_pressure (A : Family p hp f)
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume) (hc : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) :
    Function.uncurry (A.chart s).pressure =ᵐ[spacetimeVolume]
      (fun z : ℝ × Plane => (scale s (global A (s*z.1))).pressure z.2) := by
  exact product_eq (A.regular s).pressure.1.measurable
    (measurable_dilated_pressure (fun z => (global A z.1).pressure z.2) (measurable_pressure A) s)
    (fun _ ht => (normalized A h1 hTop hc hs ht).pressure.symm)

def normalizedEvolution (A : Family p hp f)
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume) (hc : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) : LagrangianEulerEvolution p hp (fun x => s * f x) := by
  let z (t : ℝ) := scale s (global A (s*t))
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := normalized A h1 hTop hc hs ht
  exact ClosedSlabWindowTransfer.evolution (A.chart s)
    (fun t => (z t).vorticity) (fun t => (z t).velocity) (fun t => (z t).pressure)
    (fun t => (z t).flow) (fun t => (z t).inverse)
    (fun t ht => (hz t ht).vorticity) (fun t ht => (hz t ht).velocity)
    (normalized_pressure A h1 hTop hc hs) (fun t ht => (hz t ht).flow)
    (fun t ht => (hz t ht).inverse)

theorem normalized_conclusions (A : Family p hp f)
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume) (hc : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) :
    Theorem12EvolutionConclusions (normalizedEvolution A h1 hTop hc hs) := by
  have h := ClosedSlabEvolution.conclusions (A.chart s) (A.conclusions s)
    (fun t => (scale s (global A (s*t))).vorticity)
    (fun t => (scale s (global A (s*t))).velocity)
    (fun _ ht => (normalized A h1 hTop hc hs ht).vorticity)
    (fun _ ht => (normalized A h1 hTop hc hs ht).velocity)
  exact ⟨h.velocity_local_l2, h.vorticity_transport, h.renormalized_transport,
    h.finite_norms, h.casimirs⟩

private theorem homeomorph_functions {g : Plane → ℝ} {e : LagrangianEulerEvolution p hp g}
    (h : Regular e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ⇑(homeomorph h ht) = e.flow t ∧ ⇑(homeomorph h ht).symm = e.inverseFlow t := by
  unfold homeomorph
  generalize continuous_slices h ht = hx
  rcases hx with ⟨_, _, _⟩
  exact ⟨rfl, rfl⟩

theorem physical_transport (A : Family p hp f)
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume) (hc : HasCompactSupport f)
    {t : ℝ} (ht : 0 ≤ t) :
    (∃ Φ : Plane ≃ₜ Plane, ⇑Φ = (global A t).flow ∧ ⇑Φ.symm = (global A t).inverse ∧
      MeasurePreserving Φ volume volume) ∧
    (∀ x, (global A t).vorticity x = f ((global A t).inverse x)) := by
  let s := horizon ⌈t⌉₊
  have hs : 0 < s := horizon_pos _
  have hts : t ≤ s := (Nat.le_ceil t).trans (by dsimp [s, horizon]; linarith)
  have hj : t / s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht hs.le, (div_le_one hs).mpr hts⟩
  have hw := window A h1 hTop hc hs (show t ∈ Icc 0 s from ⟨ht, hts⟩)
  have hmap := homeomorph_functions (A.regular s) hj
  refine ⟨⟨homeomorph (A.regular s) hj, hmap.1.trans hw.flow.symm, hmap.2.trans hw.inverse.symm,
    hmap.1.symm ▸ ((A.chart s).regularLagrangianFlow.inverse_at _ hj).measurePreserving⟩, ?_⟩
  intro x
  rw [hw.vorticity, hw.inverse]
  change s⁻¹ * (A.chart s).vorticity (t/s) x = f ((A.chart s).inverseFlow (t/s) x)
  rw [(A.regular s).pullback _ hj, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

end EulerLean.Euler.BoundedEulerGlobalFields

import EulerLean.Euler.Definition

/-!
# Genuine interior transport tests from initial-boundary transport

The actual compact test is supported strictly inside the physical time
slab, so both endpoint values vanish. The already proved initial-boundary
equation therefore supplies the interior equation, retaining its genuine
tested integrability and removing the actual zero boundary integral.
-/

namespace EulerLean.Euler

open Set MeasureTheory

theorem _root_.EulerLean.WeakEquation.IsInteriorTest.zero_at_time
    {ψ : ℝ × Plane → ℝ} (hψ : WeakEquation.IsInteriorTest ψ)
    {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) (x : Plane) : ψ (t, x) = 0 := by
  by_contra hne
  exact ht (hψ.support_subset (subset_tsupport ψ hne)).1

theorem _root_.EulerLean.WeakEquation.IsInteriorTest.toInitialTransportTest
    {ψ : ℝ × Plane → ℝ} (hψ : WeakEquation.IsInteriorTest ψ) : IsInitialTransportTest ψ :=
  ⟨hψ.smooth, hψ.compactSupport, fun x => hψ.zero_at_time (by simp) x⟩

theorem HasWeakTransportWithInitial.interior_eq {a : ℝ → Plane → ℝ} {a₀ : Plane → ℝ}
    {u : ℝ → Plane → Plane} (htransport : HasWeakTransportWithInitial a a₀ u)
    {ψ : ℝ × Plane → ℝ} (hψ : WeakEquation.IsInteriorTest ψ) :
    Integrable (transportDensity a u ψ) WeakEquation.spacetimeVolume ∧
      (∫ z, transportDensity a u ψ z ∂WeakEquation.spacetimeVolume) = 0 := by
  obtain ⟨hi, _, heq⟩ := htransport ψ hψ.toInitialTransportTest
  have hzero : (fun x : Plane => a₀ x * ψ (0, x)) = (fun _ => (0 : ℝ)) := by
    funext x
    simp only [hψ.zero_at_time (by simp : (0 : ℝ) ∉ Ioo (0 : ℝ) 1) x, mul_zero]
  rw [hzero, integral_zero, add_zero] at heq
  exact ⟨hi, heq⟩

end EulerLean.Euler

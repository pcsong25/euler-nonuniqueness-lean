import EulerLean.Euler.DistributionPressureReconstruction

/-!
# Definition 1.1 with an arbitrary distributional pressure

The paper requires a suitable pressure for the unforced Euler equation.
This equivalence keeps the velocity and both flow maps fixed and identifies
the vorticity class at each closed time. The pressure on the source side is
a continuous functional on compact smooth scalar tests in the open slab.
-/

set_option autoImplicit false
namespace EulerLean.Euler
open Set MeasureTheory

theorem definition11_iff_distribution_momentum {p : ℝ} (hp : 1 < p)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} {u X Y : ℝ → Plane → Plane} :
    (∃ e : LagrangianEulerEvolution p hp ω₀,
      e.velocity = u ∧ e.flow = X ∧ e.inverseFlow = Y ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ω t =ᵐ[volume] e.vorticity t) ↔
    StrongLpPath ω 1 le_rfl volume ∧
      StrongLpPath ω (ENNReal.ofReal p) (one_le_ofReal_of_one_lt hp) volume ∧
      IsCanonicalVelocity ω u ∧ Flow.IsInvertibleRegularLagrangianFlow u X Y ∧
      Flow.ExactTransport ω ω₀ X ∧
      ∃ pressureDist : Distribution DistributionPressureSource.slab ℝ ⊤,
        DistributionPressureSource.HasMomentum u pressureDist := by
  constructor
  · rintro ⟨e, hu, hX, hY, hω⟩
    obtain ⟨h1, hLp, hc, hf, ht, hl, hm⟩ :=
      (exists_evolution_iff_source_momentum hp).mp ⟨e, hu, rfl, hX, hY, hω⟩
    exact ⟨h1, hLp, hc, hf, ht,
      (DistributionPressureReconstruction.exists_function_pressure_iff_distribution hp h1 hLp hc).mp
        ⟨e.pressure, WeakEquation.hasWeakEulerMomentum_iff_local_and_tests.mpr ⟨hl, hm⟩⟩⟩
  · rintro ⟨h1, hLp, hc, hf, ht, pressureDist, hm⟩
    exact DistributionPressureReconstruction.exists_evolution_of_distribution_momentum hp
      h1 hLp hc hf ht hm

end EulerLean.Euler

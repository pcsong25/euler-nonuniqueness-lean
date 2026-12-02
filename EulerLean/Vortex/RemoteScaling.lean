import EulerLean.Vortex.ReceiverForcing
import EulerLean.Vortex.RefinedRemoteGradient

/-!
# Exact circulation, length and remote-distance scaling

Source: Proposition 2.4, (2.17)–(2.22), PDF pp.17–19. The time ratio is
literally σ²/γ. The physical signed moment is γ² times the normalized one.
-/

noncomputable section

namespace EulerLean.Vortex.ReceiverCoefficient

open SignedMoment RemoteGradient KernelGradient ConfigurationField

theorem physical_moment_identity (σ γ : ℝ) (hγ : γ ≠ 0) (y : Configuration) :
    γ • secondMoment (fun i => σ • y i) =
      γ ^ 2 • ((σ ^ 2 / γ) • secondMoment y) := by
  rw [secondMoment_smul, smul_smul, smul_smul]
  congr 1
  field_simp

/-- The actual third derivative has degree minus four along the real
center line. This holds for every real tensor, without a symmetry shortcut. -/
theorem thirdContraction_real_distance (D : ℝ) (hD : D ≠ 0)
    (T : Plane →L[ℝ] Plane) :
    thirdContraction (D : Plane) T = (D ^ 4)⁻¹ • B T := by
  have hx : (D : Plane) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  ext v
  simp [thirdContraction, B, fderiv_secondKernel hx,
    fderiv_secondKernel (by norm_num : (1 : Plane) ≠ 0), Complex.real_smul]
  ring

/-- The precise physical moment from the scaled and rotated actual source
positions. It retains both independent positive source parameters. -/
theorem physical_actualMoment (u : ℝ → VortexState) (σ γ ψ s : ℝ) (hγ : γ ≠ 0) :
    γ • secondMoment (fun i => σ • rotation (Circle.exp ψ)
      (centralState (u (s / (σ ^ 2 / γ))).1 (u (s / (σ ^ 2 / γ))).2 i)) =
      γ ^ 2 • actualMoment u (σ ^ 2 / γ) ψ s := by
  exact physical_moment_identity σ γ hγ _

/-- The source leading remote strain is exactly ε B(P), with ε=γ²D⁻⁴. -/
theorem physical_leading_actualMoment (u : ℝ → VortexState) (σ γ ψ s D : ℝ)
    (hγ : γ ≠ 0) (hD : D ≠ 0) :
    thirdContraction (D : Plane)
      (γ • secondMoment (fun i => σ • rotation (Circle.exp ψ)
        (centralState (u (s / (σ ^ 2 / γ))).1 (u (s / (σ ^ 2 / γ))).2 i))) =
      (γ ^ 2 / D ^ 4) • B (actualMoment u (σ ^ 2 / γ) ψ s) := by
  rw [physical_actualMoment u σ γ ψ s hγ, thirdContraction_real_distance D hD,
    B_smul, smul_smul]
  congr 1
  ring

end EulerLean.Vortex.ReceiverCoefficient

import EulerLean.Vortex.ReceiverLeading

/-!
# Uniform receiver forcing error for the actual normalized orbit

Source: Proposition 2.4, (2.17),(2.20),(2.25), original PDF pp.17–19.
The moment and forcing are evaluated on the actual point-vortex positions.
-/

noncomputable section

namespace EulerLean.Vortex.ReceiverCoefficient

open Set MeasureTheory SignedMoment Intrinsic

def actualMoment (u : ℝ → VortexState) (r ψ s : ℝ) : Plane →L[ℝ] Plane :=
  r • secondMoment (fun i => rotation (Circle.exp ψ)
    (ConfigurationField.centralState (u (s / r)).1 (u (s / r)).2 i))

def actualForcing (u : ℝ → VortexState) (r ψ s : ℝ) : ℝ :=
  projection (isometryConjugate (rotation (Circle.exp s)) (B (actualMoment u r ψ s)))

/-- The normalized outgoing direction is fixed once, before all phases,
scales and times. The error comes from the actual ODE-derived moment bound. -/
theorem actual_forcing_error {u : ℝ → VortexState} {a K : ℝ}
    (ha : a < 0) (hK : 16 ≤ K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ collisionFree)
    (hA₀ : A (u 0).1 (u 0).2 = 1) (hV₀ : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC₀ : 0 < C (u 0).1 (u 0).2)
    (hR₀ : R (u 0).1 (u 0).2 = 8 * K ^ 2)
    (hdir : OutgoingAsymptotics.outDirection u = 1) :
    ∀ ψ r : ℝ, 0 < r → ∀ s ∈ Ici 0,
      |actualForcing u r ψ s - SignedCoefficient.leadingForcing ψ s| ≤
        36 * r * (4 * ‖OutgoingAsymptotics.midpointLimit u‖ + 4224 / K) := by
  intro ψ r hr s hs
  have hm := actual_scaled_rotated_moment_remainder_bound ha hK hu hfree
    hA₀ hV₀ hU₀ hC₀ hR₀ ψ r hr s hs
  rw [hdir] at hm
  unfold actualForcing
  rw [← projection_leading_moment ψ s]
  exact (forcing_difference_le s _ _).trans
    ((mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 36)).trans_eq (by ring))

theorem abs_leadingForcing_le (ψ s : ℝ) (hs : 0 ≤ s) :
    |SignedCoefficient.leadingForcing ψ s| ≤ 24 * (Real.sqrt 2 + 1) * s := by
  rw [SignedCoefficient.leadingForcing, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 24 * s)]
  exact (mul_le_mul_of_nonneg_left (SignedCoefficient.trig_factor_bound ψ s)
    (by positivity : 0 ≤ 24 * s)).trans_eq (by ring)

theorem actual_forcing_growth {u : ℝ → VortexState} {a K : ℝ}
    (ha : a < 0) (hK : 16 ≤ K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ collisionFree)
    (hA₀ : A (u 0).1 (u 0).2 = 1) (hV₀ : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC₀ : 0 < C (u 0).1 (u 0).2)
    (hR₀ : R (u 0).1 (u 0).2 = 8 * K ^ 2)
    (hdir : OutgoingAsymptotics.outDirection u = 1) :
    ∀ ψ r : ℝ, 0 < r → ∀ s ∈ Ici 0,
      |actualForcing u r ψ s| ≤ 24 * (Real.sqrt 2 + 1) * s +
        36 * r * (4 * ‖OutgoingAsymptotics.midpointLimit u‖ + 4224 / K) := by
  intro ψ r hr s hs
  have he := actual_forcing_error ha hK hu hfree hA₀ hV₀ hU₀ hC₀ hR₀ hdir ψ r hr s hs
  have ht := abs_add_le (actualForcing u r ψ s - SignedCoefficient.leadingForcing ψ s)
    (SignedCoefficient.leadingForcing ψ s)
  rw [sub_add_cancel] at ht
  linarith [abs_leadingForcing_le ψ s hs]

end EulerLean.Vortex.ReceiverCoefficient

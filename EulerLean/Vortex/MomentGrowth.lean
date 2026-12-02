import EulerLean.Vortex.SignedMoment
import EulerLean.Vortex.OutgoingAsymptotics

/-!
# Uniform signed second-moment remainder of the actual outgoing orbit

Source: Proposition2.4, equation(2.17), PDF p.18. The leading direction is
the actual limiting velocity of the fixed orbit. Spatial Taylor expansion and
receiver projection are separate obligations.
-/

noncomputable section

namespace EulerLean.Vortex.SignedMoment

open Set Intrinsic

/-- The symmetric tensor e⊗e⊥+e⊥⊗e in the source leading moment. -/
def modeTensor (e : Plane) : Plane →L[ℝ] Plane := tensor e (perp e) + tensor (perp e) e

theorem central_moment_error_decomposition (z w e : Plane) (t : ℝ) :
    secondMoment (ConfigurationField.centralState z w) - (2 * t) • modeTensor e =
      (2 : ℝ) • (tensor (Outgoing.pairMidpoint z w) (Outgoing.pairVector z w - perp e) +
        tensor (Outgoing.pairVector z w - perp e) (Outgoing.pairMidpoint z w) +
        tensor (Outgoing.pairMidpoint z w - t • e) (perp e) +
        tensor (perp e) (Outgoing.pairMidpoint z w - t • e)) := by
  rw [central_moment_pair_identity]
  simp only [modeTensor, tensor_sub_left, tensor_sub_right, tensor_smul_left, tensor_smul_right]
  module

/-- Genuine operator norms turn the pair remainder into a moment remainder. -/
theorem norm_central_moment_error_le (z w e : Plane) (t : ℝ) :
    ‖secondMoment (ConfigurationField.centralState z w) - (2 * t) • modeTensor e‖ ≤
      4 * ‖Outgoing.pairMidpoint z w‖ * ‖Outgoing.pairVector z w - perp e‖ +
        4 * ‖Outgoing.pairMidpoint z w - t • e‖ * ‖perp e‖ := by
  rw [central_moment_error_decomposition, norm_smul, Real.norm_eq_abs]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h₁ := norm_add_le
    (tensor (Outgoing.pairMidpoint z w) (Outgoing.pairVector z w - perp e) +
      tensor (Outgoing.pairVector z w - perp e) (Outgoing.pairMidpoint z w) +
      tensor (Outgoing.pairMidpoint z w - t • e) (perp e))
    (tensor (perp e) (Outgoing.pairMidpoint z w - t • e))
  have h₂ := norm_add_le
    (tensor (Outgoing.pairMidpoint z w) (Outgoing.pairVector z w - perp e) +
      tensor (Outgoing.pairVector z w - perp e) (Outgoing.pairMidpoint z w))
    (tensor (Outgoing.pairMidpoint z w - t • e) (perp e))
  have h₃ := norm_add_le
    (tensor (Outgoing.pairMidpoint z w) (Outgoing.pairVector z w - perp e))
    (tensor (Outgoing.pairVector z w - perp e) (Outgoing.pairMidpoint z w))
  simp only [norm_tensor] at h₁ h₂ h₃
  nlinarith

/-- The actual field and initial branch/section data give a uniform-in-time
second-moment remainder. No asymptotic estimate is supplied as a hypothesis. -/
theorem actual_moment_remainder_bound {u : ℝ → VortexState} {a K : ℝ}
    (ha : a < 0) (hK : 16 ≤ K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ collisionFree)
    (hA₀ : A (u 0).1 (u 0).2 = 1) (hV₀ : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC₀ : 0 < C (u 0).1 (u 0).2)
    (hR₀ : R (u 0).1 (u 0).2 = 8 * K ^ 2) :
    ∀ t ∈ Ici 0,
      ‖secondMoment (ConfigurationField.centralState (u t).1 (u t).2) -
        (2 * t) • modeTensor (OutgoingAsymptotics.outDirection u)‖ ≤
          4 * ‖OutgoingAsymptotics.midpointLimit u‖ + 4224 / K := by
  have hK0 : 0 < K := by linarith
  have he := OutgoingAsymptotics.time_estimates ha hK hu hfree hA₀ hV₀ hU₀ hC₀ hR₀
  obtain ⟨_, _, _, _, _, hunit, _, htail⟩ :=
    OutgoingAsymptotics.outgoing_asymptotics ha hK hu hfree hA₀ hV₀ hU₀ hC₀ hR₀
  have hperp : ‖perp (OutgoingAsymptotics.outDirection u)‖ = 1 := by simpa [perp] using hunit
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hQ : 0 < K + t := by linarith
  have hm := (he t ht).2.2.2.1
  have hd := (htail t ht).1
  have hmerr := (htail t ht).2
  have hmerr' : ‖OutgoingAsymptotics.midpoint u t - t • OutgoingAsymptotics.outDirection u‖ ≤
      ‖OutgoingAsymptotics.midpointLimit u‖ + 288 / (K + t) := by
    have h := norm_add_le
      (OutgoingAsymptotics.midpoint u t - t • OutgoingAsymptotics.outDirection u - OutgoingAsymptotics.midpointLimit u)
      (OutgoingAsymptotics.midpointLimit u)
    rw [sub_add_cancel] at h
    linarith
  have h := norm_central_moment_error_le (u t).1 (u t).2 (OutgoingAsymptotics.outDirection u) t
  rw [hperp, mul_one] at h
  change ‖secondMoment (ConfigurationField.centralState (u t).1 (u t).2) -
    (2 * t) • modeTensor (OutgoingAsymptotics.outDirection u)‖ ≤ _
  apply h.trans
  change 4 * ‖OutgoingAsymptotics.midpoint u t‖ *
      ‖OutgoingAsymptotics.vector u t - perp (OutgoingAsymptotics.outDirection u)‖ +
      4 * ‖OutgoingAsymptotics.midpoint u t - t • OutgoingAsymptotics.outDirection u‖ ≤
      4 * ‖OutgoingAsymptotics.midpointLimit u‖ + 4224 / K
  have hprod := mul_le_mul hm hd (norm_nonneg _) (by positivity : 0 ≤ 3 * (K + t))
  have hinv : 4224 / (K + t) ≤ 4224 / K :=
    div_le_div_of_nonneg_left (by norm_num) hK0 (by linarith)
  have halg : 4 * (3 * (K + t) * (256 / (K + t) ^ 2)) +
      4 * (‖OutgoingAsymptotics.midpointLimit u‖ + 288 / (K + t)) =
      4 * ‖OutgoingAsymptotics.midpointLimit u‖ + 4224 / (K + t) := by
    field_simp
    ring
  change ‖OutgoingAsymptotics.midpoint u t‖ * _ ≤ _ at hprod
  nlinarith

end EulerLean.Vortex.SignedMoment

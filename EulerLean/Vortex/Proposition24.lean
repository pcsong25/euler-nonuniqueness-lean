import EulerLean.Vortex.NormalizedSourceOrbit
import EulerLean.Vortex.ReceiverTail
import EulerLean.Vortex.RemoteScaling
import EulerLean.Vortex.ReceiverStrain
import EulerLean.Vortex.MovingFrame
import EulerLean.Vortex.PhaseCovariance

/-!
# A transparent package of the source Proposition 2.4 conclusions

Source: Proposition 2.4, (2.17)–(2.25), PDF pp.17–20. This file assembles
actual constructed source positions, their physical signed moments and
remote gradients, the receiver differential, and the weighted forcing.
One orbit and one positive constant are chosen before all source parameters.
The complete tensor also has the proved effective-phase covariance for
arbitrary center-line and receiver angles. Independent source review is
required before the named result is marked audited.
-/

noncomputable section

namespace EulerLean.Vortex

open Set MeasureTheory Intrinsic SignedMoment ConfigurationField GeneralPairs
open KernelGradient RemoteGradient ReceiverCoefficient

/-- The literal physical source positions with time ratio σ²/γ. -/
def sourcePositions (u : ℝ → VortexState) (σ γ ψ s : ℝ) : Configuration :=
  fun i => σ • rotation (Circle.exp ψ)
    (centralState (u (s / (σ ^ 2 / γ))).1 (u (s / (σ ^ 2 / γ))).2 i)

/-- The actual signed sum of the four real kernel derivatives. -/
def sourceGradient (x : Plane) (y : Configuration) : Plane →L[ℝ] Plane :=
  fderiv ℝ kernel (x - y 0) + fderiv ℝ kernel (x - y 1) -
    fderiv ℝ kernel (x - y 2) - fderiv ℝ kernel (x - y 3)

/-- The actual difference from the genuine third-derivative contraction. -/
def sourceRemainder (x : Plane) (γ : ℝ) (y : Configuration) : Plane →L[ℝ] Plane :=
  γ • sourceGradient x y - thirdContraction x (γ • secondMoment y)

theorem sourcePositions_zero_impulse (u : ℝ → VortexState) (σ γ ψ s : ℝ) :
    signedImpulse (sourcePositions u σ γ ψ s) = 0 := by
  simp only [signedImpulse_eq, sourcePositions, centralState_zero, centralState_one,
    centralState_two, centralState_three, map_neg, smul_neg]
  module

/-- The physical circulation factor in the cubic Taylor bound is proved
from the actual unweighted estimate and real-linearity of the contraction. -/
theorem norm_sourceRemainder_le_cubic {x : Plane} {D γ : ℝ}
    (hD : 0 < D) (hx : ‖x‖ = D) (hγ : 0 ≤ γ) (y : Configuration)
    (hI : signedImpulse y = 0) (hsize : ∀ i, ‖y i‖ ≤ D / 2) :
    ‖sourceRemainder x γ y‖ ≤ 24 * γ / D ^ 5 *
      (‖y 0‖ ^ 3 + ‖y 1‖ ^ 3 + ‖y 2‖ ^ 3 + ‖y 3‖ ^ 3) := by
  rw [sourceRemainder, thirdContraction_real_smul,
    ← smul_sub γ (sourceGradient x y) (thirdContraction x (secondMoment y)), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hγ]
  exact (mul_le_mul_of_nonneg_left
    (norm_signed_gradient_sub_thirdContraction_le hD hx y hI hsize) hγ).trans_eq (by ring)

theorem B_symmetric_entries (T : Plane →L[ℝ] Plane)
    (hSym : (T Complex.I).re = (T 1).im) :
    (B T 1).re = -6 * (T Complex.I).re ∧
      (B T Complex.I).re = 3 * ((T Complex.I).im - (T 1).re) ∧
      (B T 1).im = 3 * ((T Complex.I).im - (T 1).re) ∧
      (B T Complex.I).im = 6 * (T Complex.I).re := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [B_eq_antiLinear, antiLinear_apply, Complex.mul_re, Complex.mul_im, hSym] <;> ring

theorem B_leading_mode_entries (θ s : ℝ) :
    (B ((2 * s) • modeTensor (rotation (Circle.exp θ) 1)) 1).re = -12 * s * Real.cos (2 * θ) ∧
      (B ((2 * s) • modeTensor (rotation (Circle.exp θ) 1)) Complex.I).re = 12 * s * Real.sin (2 * θ) ∧
      (B ((2 * s) • modeTensor (rotation (Circle.exp θ) 1)) 1).im = 12 * s * Real.sin (2 * θ) ∧
      (B ((2 * s) • modeTensor (rotation (Circle.exp θ) 1)) Complex.I).im = 12 * s * Real.cos (2 * θ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [B_smul, B_modeTensor] <;>
    simp [antiLinear_apply, rotation_apply, Circle.coe_exp, Complex.exp_mul_I,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, pow_two,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_two_mul', Real.sin_two_mul] <;> ring

/-- Concrete source claims (2.17)–(2.25), with the actual tail used later in
the proof. The source field, moment, forcing and projection are the actual
definitions above and in the imported derivative modules. -/
def Proposition24Conclusion (K : ℝ) : Prop :=
  (∃ a < 0, ∃ u : ℝ → VortexState,
    (∀ t ∈ Ioi a, u t ∈ EulerLean.Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t) ∧
    A (u 0).1 (u 0).2 = 1 ∧ ActualSaddle.V (u 0).1 (u 0).2 = 0 ∧
    0 < ActualSaddle.U (u 0).1 (u 0).2 ∧ 0 < C (u 0).1 (u 0).2 ∧
    R (u 0).1 (u 0).2 = 8 * K ^ 2 ∧ OutgoingAsymptotics.outDirection u = 1 ∧
    ∃ C₀ > 0, ∀ σ γ : ℝ, 0 < σ → 0 < γ → ∀ ψ : ℝ,
      let r := σ ^ 2 / γ
      0 < r ∧
      (∑ i : Fin 4, γ * strength i) = 0 ∧
      IntegrableOn (fun s => Real.exp (-lambda * s) * actualForcing u r ψ s) (Ioi 0) ∧
      |(∫ s in Ioi 0, Real.exp (-lambda * s) * actualForcing u r ψ s) -
        SignedCoefficient.H ψ| ≤ C₀ * r ∧
      (∀ S ≥ 0, IntegrableOn (fun s => Real.exp (-lambda * s) * actualForcing u r ψ s) (Ioi S) ∧
        |∫ s in Ioi S, Real.exp (-lambda * s) * actualForcing u r ψ s| ≤
          C₀ * (1 + S + r) * Real.exp (-lambda * S)) ∧
      ∀ s ≥ 0,
        let y := sourcePositions u σ γ ψ s
        signedImpulse y = 0 ∧
        γ • secondMoment y = γ ^ 2 • actualMoment u r ψ s ∧
        ‖actualMoment u r ψ s - (2 * s) • modeTensor (rotation (Circle.exp ψ) 1)‖ ≤ C₀ * r ∧
        |actualForcing u r ψ s - SignedCoefficient.leadingForcing ψ s| ≤ C₀ * r ∧
        |actualForcing u r ψ s| ≤ C₀ * (s + r) ∧
        ∀ D > 0, (∀ i : Fin 4, ‖y i‖ ≤ D / 2) →
          γ • sourceGradient (D : Plane) y =
            thirdContraction (D : Plane) (γ • secondMoment y) + sourceRemainder (D : Plane) γ y ∧
          ‖sourceRemainder (D : Plane) γ y‖ ≤ C₀ * γ / D ^ 5 *
            (‖y 0‖ ^ 3 + ‖y 1‖ ^ 3 + ‖y 2‖ ^ 3 + ‖y 3‖ ^ 3) ∧
          ‖sourceRemainder (D : Plane) γ y‖ ≤ C₀ * γ / D ^ 5 *
            (‖d₁ y‖ * (‖m₁ y‖ + ‖d₁ y‖) ^ 2 + ‖d₂ y‖ * (‖m₂ y‖ + ‖d₂ y‖) ^ 2) ∧
          thirdContraction (D : Plane) (γ • secondMoment y) =
            (γ ^ 2 / D ^ 4) • B (actualMoment u r ψ s)) ∧
  (∀ T : Plane →L[ℝ] Plane, (T Complex.I).re = (T 1).im →
    (B T 1).re = -6 * (T Complex.I).re ∧
    (B T Complex.I).re = 3 * ((T Complex.I).im - (T 1).re) ∧
    (B T 1).im = 3 * ((T Complex.I).im - (T 1).re) ∧
    (B T Complex.I).im = 6 * (T Complex.I).re) ∧
  (∀ θ s : ℝ,
    (B ((2 * s) • modeTensor (rotation (Circle.exp θ) 1)) 1).re = -12 * s * Real.cos (2 * θ) ∧
    (B ((2 * s) • modeTensor (rotation (Circle.exp θ) 1)) Complex.I).re = 12 * s * Real.sin (2 * θ) ∧
    (B ((2 * s) • modeTensor (rotation (Circle.exp θ) 1)) 1).im = 12 * s * Real.sin (2 * θ) ∧
    (B ((2 * s) • modeTensor (rotation (Circle.exp θ) 1)) Complex.I).im = 12 * s * Real.cos (2 * θ)) ∧
  (∀ (T : Plane →L[ℝ] Plane) (z w : Plane),
    (T Complex.I).re = (T 1).im → (T 1).re + (T Complex.I).im = 0 →
    z.im = 0 → w.re = 0 → A z w = 1 → R z w = 1 → C z w = 1 →
    fderiv ℝ (fun p : VortexState => ActualSaddle.U p.1 p.2) (z, w) (T z, T w) = projection T) ∧
  (∀ D θ θrec θline : ℝ, D ≠ 0 → ∀ T : Plane →L[ℝ] Plane,
    isometryConjugate (rotation (Circle.exp (-θrec)))
      (thirdContraction (rotation (Circle.exp θline) (D : Plane))
        (isometryConjugate (rotation (Circle.exp θ)) T)) =
      (D ^ 4)⁻¹ • B
        (isometryConjugate (rotation (Circle.exp (θ + θrec - 2 * θline))) T)) ∧
  (∀ (θ : ℝ → ℝ) (x c : ℝ → Plane) (s θ' d tin τ : ℝ) (v w : Plane),
    HasDerivAt θ θ' s → HasDerivAt x v (tin + τ * s) → HasDerivAt c w (tin + τ * s) →
    HasDerivAt (fun t => MovingFrame.coordinates d (θ t) (x (tin + τ * t) - c (tin + τ * t)))
      (-θ' • perp (MovingFrame.coordinates d (θ s) (x (tin + τ * s) - c (tin + τ * s))) +
        (τ / d) • rotation (Circle.exp (-θ s)) (v - w)) s) ∧
  (∀ (T : Plane →L[ℝ] Plane) (b x y : Plane),
    (1 / 2 : ℝ) • ((b + T x) - (b + T y)) = T ((1 / 2 : ℝ) • (x - y))) ∧
  (∀ (T : Plane →L[ℝ] Plane) (d τ θ : ℝ), d ≠ 0 → ∀ y : Plane,
    (τ / d) • rotation (Circle.exp (-θ)) (T (d • rotation (Circle.exp θ) y)) =
      τ • isometryConjugate (rotation (Circle.exp (-θ))) T y)

/-- Assemble the concrete source conclusions from an orbit constructed before
all source parameters. This named package awaits independent semantic review. -/
theorem proposition_2_4 (K : ℝ) (hK : 16 ≤ K) : Proposition24Conclusion K := by
  refine ⟨?_, B_symmetric_entries, B_leading_mode_entries, ?_, remote_receiver_phase, ?_,
    MovingFrame.affine_half_separation, MovingFrame.transformed_affine_gradient⟩
  · obtain ⟨a, ha, u, hu, hA, hV, hU, hC, hR, _, hdir⟩ :=
      NormalizedSourceOrbit.exists_normalized_outgoing K hK
    have hode := fun t ht => (hu t ht).2
    have hfree := fun t ht => (hu t ht).1
    obtain ⟨Cw, hCw, hweighted⟩ :=
      actual_weighted_coefficient ha hK hode hfree hA hV hU hC hR hdir
    obtain ⟨G, hG, htail⟩ := actual_forcing_tail ha hK hode hfree hA hV hU hC hR hdir
    let Q : ℝ := 4 * ‖OutgoingAsymptotics.midpointLimit u‖ + 4224 / K
    let L : ℝ := 24 * (Real.sqrt 2 + 1)
    have hKpos : 0 < K := by linarith
    have hQ : 0 < Q := by dsimp only [Q]; positivity
    have hL : 0 < L := by dsimp only [L]; positivity
    let Cstar : ℝ := 192 + Q + 36 * Q + L + Cw + G
    have hCstar : 0 < Cstar := by dsimp only [Cstar]; positivity
    have hCQ : Q ≤ Cstar := by dsimp only [Cstar]; linarith
    have hCB : 36 * Q ≤ Cstar := by dsimp only [Cstar]; linarith
    have hCL : L ≤ Cstar := by dsimp only [Cstar]; linarith
    have hCw' : Cw ≤ Cstar := by dsimp only [Cstar]; linarith
    have hCG : G ≤ Cstar := by dsimp only [Cstar]; linarith
    have hC192 : 192 ≤ Cstar := by dsimp only [Cstar]; linarith
    have hC24 : 24 ≤ Cstar := by linarith
    refine ⟨a, ha, u, hu, hA, hV, hU, hC, hR, hdir, Cstar, hCstar, ?_⟩
    intro σ γ hσ hγ ψ
    let r : ℝ := σ ^ 2 / γ
    have hr : 0 < r := div_pos (sq_pos_of_pos hσ) hγ
    have hmass : (∑ i : Fin 4, γ * strength i) = 0 := by
      simp [strength, Fin.sum_univ_succ]
    obtain ⟨hint, hweightedBound⟩ := hweighted ψ r hr
    refine ⟨hr, hmass, hint, hweightedBound.trans (mul_le_mul_of_nonneg_right hCw' hr.le), ?_, ?_⟩
    · intro S hS
      obtain ⟨hints, hb⟩ := htail ψ r hr S hS
      refine ⟨hints, hb.trans ?_⟩
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCG (by positivity)) (Real.exp_pos _).le
    · intro s hs
      let y := sourcePositions u σ γ ψ s
      have hI : signedImpulse y = 0 := sourcePositions_zero_impulse u σ γ ψ s
      have hphysical : γ • secondMoment y = γ ^ 2 • actualMoment u r ψ s :=
        physical_actualMoment u σ γ ψ s hγ.ne'
      have hm := actual_scaled_rotated_moment_remainder_bound ha hK hode hfree
        hA hV hU hC hR ψ r hr s hs
      rw [hdir] at hm
      change ‖actualMoment u r ψ s - (2 * s) • modeTensor (rotation (Circle.exp ψ) 1)‖ ≤ r * Q at hm
      have hmbound := hm.trans ((mul_le_mul_of_nonneg_left hCQ hr.le).trans_eq (mul_comm _ _))
      have he := actual_forcing_error ha hK hode hfree hA hV hU hC hR hdir ψ r hr s hs
      have hebound : |actualForcing u r ψ s - SignedCoefficient.leadingForcing ψ s| ≤ Cstar * r := by
        calc
          _ ≤ 36 * r * Q := he
          _ = (36 * Q) * r := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hCB hr.le
      have hg := actual_forcing_growth ha hK hode hfree hA hV hU hC hR hdir ψ r hr s hs
      have hgbound : |actualForcing u r ψ s| ≤ Cstar * (s + r) := by
        calc
          _ ≤ L * s + (36 * Q) * r := hg.trans_eq (by dsimp only [L, Q]; ring)
          _ ≤ Cstar * s + Cstar * r := add_le_add
            (mul_le_mul_of_nonneg_right hCL hs) (mul_le_mul_of_nonneg_right hCB hr.le)
          _ = _ := by ring
      refine ⟨hI, hphysical, hmbound, hebound, hgbound, ?_⟩
      intro D hD hsize
      have hx : ‖(D : Plane)‖ = D := by simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
      have hcubic := norm_sourceRemainder_le_cubic hD hx hγ.le y hI hsize
      have hpair := norm_physical_signed_gradient_sub_le_pair hD hx hγ.le y hI hsize
      change ‖sourceRemainder (D : Plane) γ y‖ ≤ _ at hpair
      refine ⟨?_, hcubic.trans ?_, hpair.trans ?_, ?_⟩
      · unfold sourceRemainder
        abel
      · exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC24 hγ.le) (by positivity))
          (by positivity)
      · exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC192 hγ.le) (by positivity))
          (by positivity)
      · exact physical_leading_actualMoment u σ γ ψ s D hγ.ne' hD.ne'
  · intro T z w hsym htrace hzim hwre hA hR hC
    exact ReceiverStrain.fderiv_actualU_strain_reference T z w hsym htrace hzim hwre hA hR hC
  · intro θ x c s θ' d tin τ v w hθ hx hc
    exact MovingFrame.hasDerivAt_physical_coordinates hθ hx hc

end EulerLean.Vortex

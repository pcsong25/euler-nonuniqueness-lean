import EulerLean.Patch.BootstrapOutgoingPairReference
import EulerLean.Patch.TriggeredHierarchyTopInitializationUniformC1

/-! The fixed native normalized orbit supplies the weighted forcing,
signed moment and auxiliary finite-datum package of Proposition 2.4.
Its full source data can be consumed at its own section for every angle. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNormalizedSourceData
open Set MeasureTheory Euler Vortex Intrinsic SignedMoment ConfigurationField GeneralPairs
open KernelGradient RemoteGradient ReceiverCoefficient BootstrapOutgoingPairReference
open TriggeredHierarchyInitialData

theorem exists_bound {K a : ℝ} {u : ℝ → VortexState} (hK : 16 ≤ K) (hn : NormalizedOrbit K a u) :
    ∃ C₀ > 0, TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u := by
  obtain ⟨ha,hu,hA,hV,hU,hC,hR,hdir⟩ := hn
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
  refine ⟨Cstar,hCstar,hu,hA,hV,hU,hC,hR,hdir,?_,?_⟩
  · intro σ γ hσ hγ ψ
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
  · intro q L B N p
    refine ⟨continuous_centers p (u 0),common_initial_carrier p (u 0),fun ψ => ?_⟩
    refine ⟨fun n hn i => lower_initial_eq p (u 0) ψ n hn i,
      fun j => disk_moments p (u 0) ψ j,
      fun n => ⟨impulse_zero p (u 0) ψ n,disk_impulse_zero p (u 0) ψ n⟩,?_⟩
    rw [top_axes]
    simp only [RotationNormalization.A_rotation,RotationNormalization.V_rotation,
      RotationNormalization.U_rotation,RotationNormalization.C_rotation]
    exact ⟨hA,hV,hU,hC,by rw [top_radius,hR]⟩

end EulerLean.Patch.BootstrapNormalizedSourceData

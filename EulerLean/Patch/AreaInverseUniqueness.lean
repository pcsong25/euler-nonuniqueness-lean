/-
W1-only uniqueness of the actual small root of h=r+r²/2, source PDF84.
A genuinely W2 area variable and an actual W1 small graph with that area
force the graph to equal the proved inverse series. Consequently the SAME
graph gains W2 without any higher regularity assumption on that graph.
-/
import EulerLean.Patch.AreaInverseEvaluation

noncomputable section
namespace EulerLean.Patch.AreaInverseUniqueness
open CircularMultiplier WienerNormalRemainder FourierReconstruction AreaInverseSeries
open AreaInverseEvaluation
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

theorem candidate_eq_of_area {ρ : ℝ} (hρ : 0 ≤ ρ) {f H : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖))
    (hH : Summable (fun m => weight ρ 2 m * ‖H m‖))
    (hsH : wienerNorm ρ 1 H ≤ 1/8) (hsf : wienerNorm ρ 1 f ≤ 1/2)
    (harea : AreaLinearCommutator.area f = H) : candidate H = f := by
  have hn := (CircularLogSeriesVelocity.summability_of_weighted hρ hf).1
  have hr := (CircularLogSeriesVelocity.summability_of_weighted hρ (candidate_bounds hρ hH hsH).1).1
  have he : reconstruct (candidate H) = reconstruct f := by
    ext θ
    have hb : ‖reconstruct f θ‖ < 1 := by
      have hbound := Summable.tsum_le_tsum (fun m => le_mul_of_one_le_left (norm_nonneg _)
        (WienerProjections.one_le_weight hρ 1 m)) hn hf
      exact ((norm_apply_le hn θ).trans (hbound.trans hsf)).trans_lt (by norm_num)
    have hroot : reconstruct f θ + (1/2 : ℂ)*(reconstruct f θ)^2 = reconstruct H θ := by
      rw [← harea, reconstruct_area hn]
    exact (reconstruct_candidate hρ hH hsH θ).trans (AreaInverseScalar.of_small_root hb hroot)
  funext m
  have hcoef := congrArg (fun G : C(𝕋,ℂ) => fourierCoeff G m) he
  rwa [fourierCoeff_reconstruct hr, fourierCoeff_reconstruct hn] at hcoef

theorem regularity_of_area {ρ : ℝ} (hρ : 0 ≤ ρ) {f H : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m * ‖f m‖))
    (hH : Summable (fun m => weight ρ 2 m * ‖H m‖))
    (hsH : wienerNorm ρ 1 H ≤ 1/8) (hsf : wienerNorm ρ 1 f ≤ 1/2)
    (harea : AreaLinearCommutator.area f = H) :
    Summable (fun m => weight ρ 2 m * ‖f m‖) ∧ wienerNorm ρ 2 f ≤ 3*wienerNorm ρ 2 H := by
  have he := candidate_eq_of_area hρ hf hH hsH hsf harea
  rw [← he]
  exact ⟨(candidate_bounds hρ hH hsH).2.1,(candidate_bounds hρ hH hsH).2.2.2⟩

end EulerLean.Patch.AreaInverseUniqueness

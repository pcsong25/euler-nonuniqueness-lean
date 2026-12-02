import EulerLean.Patch.WienerGalerkinClosedGrowth

/-!
# Actual finite moving-radius growth from a nonzero initial graph

Source PDF86--87, the local analytic restart ingredient. The SAME actual
finite real Galerkin trajectory supplies coefficient jets and genuine
absolute continuity. The certified closed norm rate, true first contact
and scalar AC FTC give E(t) <= E(0) + 2000 A eta^2 t. Its initial value is
the literal weighted norm of the original finite graph, not a prescribed
zero shape or an assigned energy bound. Only the explicit initial norm
plus forcing budget is required to lie below 1/128.

No energy differential inequality or future smallness is supplied. The
finite path and its actual original ODE remain honest inputs; their
cutoff-independent construction from general analytic data is separate.
This does not construct a trajectory or prove a source-uniform lifetime
or infinite-cutoff continuation.
No frozen proof or private library is modified.
-/

noncomputable section
namespace EulerLean.Patch.WienerGalerkinInitialGrowth
open Set Filter Metric MeasureTheory Euler CircularMultiplier WeightedWienerSpace WienerFiniteHighBand
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift WienerGalerkinCoefficientPath
open WienerMovingRadiusRate WienerGalerkinMovingRadiusBootstrap WienerGalerkinClosedNormRate
local notation "E" => Space ℤ

theorem actual_closed_growth (ε : ℝ) (N : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {γ : ℝ → states N} (hγC : ContDiffOn ℝ 1 γ (Icc (0 : ℝ) T))
    {η : ℝ} {V : ℝ → Plane → Plane}
    (hγ : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt γ (realField (by norm_num : (0 : ℝ) ≤ 0) η ε V N t (γ t)) t)
    {S : Set Plane} (hS : IsOpen S)
    (hV : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableOn ℝ (V (η^2*t)) S)
    (hdiv : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ S,
      PlanarDivCurl.divergenceMap (fderiv ℝ (V (η^2*t)) x) = 0)
    (hcurl : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ S,
      PlanarConvection.curlMap (fderiv ℝ (V (η^2*t)) x) = 0)
    {R A ρ₀ v : ℝ} (hR : 0 < R) (hA : 0 ≤ A) (hη : 0 < η) (hηR : η ≤ R/4)
    (hball : ∀ t ∈ Icc (0 : ℝ) T, closedBall (γ t : State N).1 R ⊆ S)
    (hBound : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ sphere (γ t : State N).1 R,
      ‖fderiv ℝ (V (η^2*t)) x‖ ≤ A)
    (hv : 0 ≤ v) (hρ : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ ρ₀-v*t ∧ ρ₀-v*t ≤ 1/4)
    (habs : 512*|ε|+2000*A*η^2 ≤ (2/3 : ℝ)*v)
    (hBudget : ‖lift ρ₀ N ((γ 0 : State N).2 : E)‖+2000*A*η^2*T ≤ 1/128) :
    AbsolutelyContinuousOnInterval
      (fun t => energy (band N) (ρ₀-v*t) (fun m => coefficientPath γ m t)) 0 T ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        ‖lift (ρ₀-v*t) N ((γ t : State N).2 : E)‖ ≤
          ‖lift ρ₀ N ((γ 0 : State N).2 : E)‖+2000*A*η^2*t ∧
        ‖lift (ρ₀-v*t) N ((γ t : State N).2 : E)‖ < 1/64 := by
  let F (t : ℝ) := energy (band N) (ρ₀-v*t) (fun m => coefficientPath γ m t)
  let B := 2000*A*η^2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hcoeff (m : ℤ) (_hm : m ∈ band N) :
      ContDiffOn ℝ 1 (coefficientPath γ m) (uIcc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT] using coefficientPath_contDiffOn hγC m
  have hAC : AbsolutelyContinuousOnInterval F 0 T := energy_ac (band N) ρ₀ v 0 T hcoeff
  have hlift (t : ℝ) : ‖lift (ρ₀-v*t) N ((γ t : State N).2 : E)‖ = F t := norm_lift _ _ _
  have hF0 : F 0 = ‖lift ρ₀ N ((γ 0 : State N).2 : E)‖ := by
    simpa only [mul_zero,sub_zero] using (hlift 0).symm
  have hbudget : F 0+B*T ≤ 1/128 := by simpa only [hF0,B] using hBudget
  have hderiv (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) T)
      (hstop : ∀ t ∈ Icc (0 : ℝ) τ, F t ≤ 1/64) :
      ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) τ → deriv F t ≤ B := by
    have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl hτ.2
    have hr := actual_closed_rate ε N hτ.1 (hγC.mono hsub) (fun t ht => hγ t (hsub ht)) hS
      (fun t ht => hV t (hsub ht)) (fun t ht => hdiv t (hsub ht))
      (fun t ht => hcurl t (hsub ht)) hR hη hηR
      (fun t ht => hball t (hsub ht)) (fun t ht => hBound t (hsub ht)) hv
      (fun t ht => hρ t (hsub ht)) (fun t ht => by rw [hlift]; exact hstop t ht)
    filter_upwards [hr.2] with t ht
    intro htt
    apply absorbed_rate (ε := ε) (e := F t)
      (D := ∑ m ∈ band N, weight (ρ₀-v*t) 2 m*‖coefficientPath γ m t‖)
      (v := v) (B := B) (hstop t htt)
    · exact Finset.sum_nonneg (fun m _ => mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))
    · exact habs
    · exact ht htt
  have hstrict : ∀ t ∈ Icc (0 : ℝ) T, F t < 1/64 := by
    apply ContinuousSupportStop.lt_of_stopped_improvement hT (by norm_num : (0 : ℝ) < 1/64)
      (by simpa only [uIcc_of_le hT] using hAC.continuousOn)
      ((le_add_of_nonneg_right (mul_nonneg hB hT)).trans hbudget |>.trans_lt (by norm_num))
    intro τ hτ hstop
    have hsub : uIcc (0 : ℝ) τ ⊆ uIcc (0 : ℝ) T := by
      simpa only [uIcc_of_le hτ.1.le,uIcc_of_le hT] using Icc_subset_Icc le_rfl hτ.2
    have hl := ac_linear_bound hτ.1.le (hAC.mono hsub)
      (hderiv τ ⟨hτ.1.le,hτ.2⟩ hstop) τ ⟨hτ.1.le,le_rfl⟩
    have hh := mul_le_mul_of_nonneg_left hτ.2 hB
    nlinarith only [hl,hh,hbudget]
  have hlin := ac_linear_bound hT hAC (hderiv T ⟨hT,le_rfl⟩ (fun t ht => (hstrict t ht).le))
  refine ⟨hAC,?_⟩
  intro t ht
  rw [hlift]
  have hh := hlin t ht
  rw [hF0] at hh
  exact ⟨by simpa only [B] using hh,hstrict t ht⟩

end EulerLean.Patch.WienerGalerkinInitialGrowth

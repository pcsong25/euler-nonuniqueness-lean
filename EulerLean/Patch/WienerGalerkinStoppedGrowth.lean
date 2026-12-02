/-
Actual finite moving-strip growth at an arbitrary SMALL stop threshold,
source PDF86--87 analytic continuation prerequisite. The SAME finite
coupled curve supplies closed C1 regularity and its original coefficient
ODE. Genuine AC norm differentiation precedes the bound, with the true
absorption coefficient32768*|epsilon|*eStop+2000*A*eta^2.

A first contact is constructed by continuity; actual AC FTC then
contradicts E0+B*T<eStop, without demanding a factor-two improvement.
Thus the moving norm is <=E0+B*t and STRICTLY below eStop on the full
supplied interval. No future norm bound, energy inequality, disk initial
shape, endpoint extension of the ODE, or trajectory existence is assumed.
Only the instantaneous exterior gradient is used, never its material
derivative along Galerkin centers. This is not a uniform lifetime claim.
-/
import EulerLean.Patch.WienerGalerkinInitialGrowth

noncomputable section
namespace EulerLean.Patch.WienerGalerkinStoppedGrowth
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
    {R A ρ₀ v eStop : ℝ} (hR : 0 < R) (hA : 0 ≤ A) (hη : 0 < η) (hηR : η ≤ R/4)
    (hball : ∀ t ∈ Icc (0 : ℝ) T, closedBall (γ t : State N).1 R ⊆ S)
    (hBound : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ sphere (γ t : State N).1 R,
      ‖fderiv ℝ (V (η^2*t)) x‖ ≤ A)
    (hv : 0 ≤ v) (hρ : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ ρ₀-v*t ∧ ρ₀-v*t ≤ 1/4)
    (hStop : eStop ≤ 1/64) (habs : 32768*|ε| *eStop+2000*A*η^2 ≤ (2/3 : ℝ)*v)
    (hBudget : ‖lift ρ₀ N ((γ 0 : State N).2 : E)‖+2000*A*η^2*T < eStop) :
    AbsolutelyContinuousOnInterval
      (fun t => energy (band N) (ρ₀-v*t) (fun m => coefficientPath γ m t)) 0 T ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        ‖lift (ρ₀-v*t) N ((γ t : State N).2 : E)‖ ≤
          ‖lift ρ₀ N ((γ 0 : State N).2 : E)‖+2000*A*η^2*t ∧
        ‖lift (ρ₀-v*t) N ((γ t : State N).2 : E)‖ < eStop := by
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
  have hbudget : F 0+B*T < eStop := by simpa only [hF0,B] using hBudget
  have hderiv (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) T)
      (hstop : ∀ t ∈ Icc (0 : ℝ) τ, F t ≤ eStop) :
      ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) τ → deriv F t ≤ B := by
    have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl hτ.2
    have hr := actual_closed_rate ε N hτ.1 (hγC.mono hsub) (fun t ht => hγ t (hsub ht)) hS
      (fun t ht => hV t (hsub ht)) (fun t ht => hdiv t (hsub ht))
      (fun t ht => hcurl t (hsub ht)) hR hη hηR
      (fun t ht => hball t (hsub ht)) (fun t ht => hBound t (hsub ht)) hv
      (fun t ht => hρ t (hsub ht)) (fun t ht => by rw [hlift]; exact (hstop t ht).trans hStop)
    filter_upwards [hr.2] with t ht
    intro htt
    have hD : 0≤∑ m∈band N,weight (ρ₀-v*t) 2 m*‖coefficientPath γ m t‖ :=
      Finset.sum_nonneg (fun m _ => mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))
    have hm := mul_le_mul_of_nonneg_left (hstop t htt) (by positivity : (0:ℝ)≤32768*|ε|)
    have hc : -(2/3:ℝ)*v+32768*|ε| *F t+B≤0 := by
      change 32768*|ε| *eStop+B≤(2/3:ℝ)*v at habs
      linarith only [hm,habs]
    have hp := mul_nonpos_of_nonpos_of_nonneg hc hD
    have hd := ht htt
    change deriv F t≤(-(2/3:ℝ)*v+32768*|ε| *F t+B)*
      (∑ m∈band N,weight (ρ₀-v*t) 2 m*‖coefficientPath γ m t‖)+B at hd
    linarith only [hd,hp]
  have hstrict : ∀ t∈Icc (0:ℝ) T,F t<eStop := by
    have hCont : ContinuousOn F (Icc (0:ℝ) T) := by
      simpa only [uIcc_of_le hT] using hAC.continuousOn
    have h0 : F 0<eStop := (le_add_of_nonneg_right (mul_nonneg hB hT)).trans_lt hbudget
    intro t ht
    by_contra hn
    obtain ⟨τ,hτ,hEq,hPrior⟩ := ContinuousSupportStop.exists_first_contact hT hCont h0
      ⟨t,ht,le_of_not_gt hn⟩
    have hstop : ∀u∈Icc (0:ℝ) τ,F u≤eStop := by
      intro u hu
      rcases lt_or_eq_of_le hu.2 with hlt | heq
      · exact (hPrior u ⟨hu.1,hlt⟩).le
      · simpa only [heq] using hEq.le
    have hsub : uIcc (0:ℝ) τ⊆uIcc (0:ℝ) T := by
      simpa only [uIcc_of_le hτ.1.le,uIcc_of_le hT] using Icc_subset_Icc le_rfl hτ.2
    have hl := ac_linear_bound hτ.1.le (hAC.mono hsub)
      (hderiv τ ⟨hτ.1.le,hτ.2⟩ hstop) τ ⟨hτ.1.le,le_rfl⟩
    have hh := mul_le_mul_of_nonneg_left hτ.2 hB
    have hlt : F τ<eStop := (hl.trans (by linarith only [hh])).trans_lt hbudget
    exact (ne_of_lt hlt) hEq
  have hlin := ac_linear_bound hT hAC (hderiv T ⟨hT,le_rfl⟩ (fun t ht => (hstrict t ht).le))
  refine ⟨hAC,?_⟩
  intro t ht
  rw [hlift]
  have hh := hlin t ht
  rw [hF0] at hh
  exact ⟨by simpa only [B] using hh,hstrict t ht⟩

end EulerLean.Patch.WienerGalerkinStoppedGrowth

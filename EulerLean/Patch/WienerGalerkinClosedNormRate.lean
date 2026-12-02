/-
The actual moving Fourier norm rate on a CLOSED interval for an already
constructed coupled finite curve. Its genuine closed C1 regularity and
original ODE supply every coefficient jet; no open extension of that ODE
past the time endpoints is assumed. The positive-radius provisional norm
also DERIVES the needed radius-zero chart guard. This permits stronger
analytic margins on the SAME common Galerkin trajectories without any
new trajectory or subsequence choice. First-contact removal follows in
the next application; the provisional norm is explicit here.
-/
import EulerLean.Patch.WienerLocalCoefficientEvolution

noncomputable section
namespace EulerLean.Patch.WienerGalerkinClosedNormRate
open Set Filter Metric MeasureTheory Euler CircularMultiplier WeightedWienerSpace WienerFiniteHighBand
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift WienerGalerkinCoefficientPath
open WienerMovingRadiusRate WienerGalerkinMovingRadiusEstimate
local notation "E" => Space ℤ

theorem actual_closed_rate (ε : ℝ) (N : ℕ) {T : ℝ} (hT : 0≤T)
    {γ : ℝ → states N} (hγC : ContDiffOn ℝ 1 γ (Icc (0:ℝ) T))
    {η : ℝ} {V : ℝ → Plane → Plane}
    (hγ : ∀ t∈Icc (0:ℝ) T,HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t)
    {S : Set Plane} (hS : IsOpen S)
    (hV : ∀ t∈Icc (0:ℝ) T,DifferentiableOn ℝ (V (η^2*t)) S)
    (hdiv : ∀ t∈Icc (0:ℝ) T,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V (η^2*t)) x)=0)
    (hcurl : ∀ t∈Icc (0:ℝ) T,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V (η^2*t)) x)=0)
    {R A ρ₀ v : ℝ} (hR : 0<R) (hη : 0<η) (hηR : η≤R/4)
    (hball : ∀ t∈Icc (0:ℝ) T,closedBall (γ t:State N).1 R⊆S)
    (hA : ∀ t∈Icc (0:ℝ) T,∀ x∈sphere (γ t:State N).1 R,‖fderiv ℝ (V (η^2*t)) x‖≤A)
    (hv : 0≤v) (hρ : ∀ t∈Icc (0:ℝ) T,0≤ρ₀-v*t ∧ ρ₀-v*t≤1/4)
    (hsmall : ∀ t∈Icc (0:ℝ) T,‖lift (ρ₀-v*t) N ((γ t:State N).2:E)‖≤1/64) :
    AbsolutelyContinuousOnInterval
      (fun t => energy (band N) (ρ₀-v*t) (fun m => coefficientPath γ m t)) 0 T ∧
      ∀ᵐ t ∂volume,t∈Icc (0:ℝ) T →
        deriv (fun u => energy (band N) (ρ₀-v*u) (fun m => coefficientPath γ m u)) t≤
          (-(2/3:ℝ)*v+32768*|ε| *energy (band N) (ρ₀-v*t) (fun m => coefficientPath γ m t)+2000*A*η^2)*
            (∑ m∈band N,weight (ρ₀-v*t) 2 m*‖coefficientPath γ m t‖)+2000*A*η^2 := by
  have hbase (t : ℝ) (ht : t∈Icc (0:ℝ) T) : ‖((γ t:State N).2:E)‖≤1/64 := by
    have hh := WienerChartRadiusCompatibility.norm_radius_le (hρ t ht).1
      (lift (ρ₀-v*t) N ((γ t:State N).2:E))
    rw [restriction_lift,projection_eq_of_range] at hh
    exact hh.trans (hsmall t ht)
  have hcoeff (m : ℤ) (_hm : m∈band N) : ContDiffOn ℝ 1 (coefficientPath γ m) (uIcc (0:ℝ) T) := by
    simpa only [uIcc_of_le hT] using coefficientPath_contDiffOn hγC m
  have hjets (t : ℝ) (ht : t∈uIcc (0:ℝ) T) (m : ℤ) (_hm : m∈band N) :
      HasDerivAt (coefficientPath γ m)
        ((Complex.I*((-ε*((m:ℝ)-(m.sign:ℝ)):ℝ):ℂ))*coefficientPath γ m t+
          WienerGalerkinCoefficientPath.residual η ε V γ t m) t := by
    have ht' : t∈Icc (0:ℝ) T := by simpa only [uIcc_of_le hT] using ht
    exact hasDerivAt_coefficient_skew (hγ t ht') (hbase t ht') (hV t ht').continuousOn (hball t ht') hη hηR m
  have hrate := ae_energy_deriv_le (band N) (fun m hm => ((mem_band_iff N m).mp hm).1)
    (ρ₀:=ρ₀) (v:=v) hv hcoeff hjets
  refine ⟨energy_ac (band N) ρ₀ v 0 T hcoeff,?_⟩
  filter_upwards [hrate] with t ht
  intro htcc
  have hb := residual_bound γ η ε V t (hρ t htcc).1 (hρ t htcc).2 (hsmall t htcc)
    hS (hV t htcc) (hdiv t htcc) (hcurl t htcc) hR (hball t htcc) (hA t htcc) hη hηR
  have he : energy (band N) (ρ₀-v*t) (WienerGalerkinCoefficientPath.residual η ε V γ t)≤
      wienerNorm (ρ₀-v*t) 1 (WienerGalerkinCoefficientPath.residual η ε V γ t) :=
    hb.1.sum_le_tsum (band N) (fun m _ => mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))
  exact ((ht (by simpa only [uIcc_of_le hT] using htcc)).trans (add_le_add le_rfl (he.trans hb.2))).trans_eq (by ring)

end EulerLean.Patch.WienerGalerkinClosedNormRate

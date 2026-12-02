/-
Actual first-contact bootstrap for the source PDF86 moving Fourier norm.
The SAME coupled finite curve supplies every coefficient jet and the AE
weighted norm rate. The quantitative absorption and forcing horizon are
independent of N. A genuine first contact, constructed by continuity,
removes the provisional moving-norm bound; AC/FTC then proves the actual
linear forcing growth. The curve's existence interval is still explicit;
cutoff-independent continuation on that horizon is the next step.
-/
import EulerLean.Patch.WienerGalerkinMovingRadiusEstimate
import EulerLean.Foundation.ContinuousSupportStop

noncomputable section
namespace EulerLean.Patch.WienerGalerkinMovingRadiusBootstrap
open Set Filter Metric MeasureTheory Euler CircularMultiplier WeightedWienerSpace WienerFiniteHighBand
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift WienerGalerkinCoefficientPath
open WienerMovingRadiusRate WienerGalerkinMovingRadiusEstimate
local notation "E" => Space ℤ

theorem ac_linear_bound {f : ℝ → ℝ} {T B : ℝ} (hT : 0≤T)
    (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hbound : ∀ᵐ t ∂volume,t∈Icc (0:ℝ) T → deriv f t≤B) :
    ∀ t∈Icc (0:ℝ) T,f t≤f 0+B*t := by
  intro t ht
  have hsub : uIcc (0:ℝ) t⊆uIcc (0:ℝ) T := by
    simpa only [uIcc_of_le ht.1,uIcc_of_le hT] using Icc_subset_Icc le_rfl ht.2
  have hb : ∀ᵐ u ∂(volume:Measure ℝ).restrict (Icc (0:ℝ) t),deriv f u≤B := by
    filter_upwards [hbound.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Icc] with u hu hut
    exact hu ⟨hut.1,hut.2.trans ht.2⟩
  have hi := intervalIntegral.integral_mono_ae_restrict ht.1 (hf.mono hsub).intervalIntegrable_deriv
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => B) volume 0 t) hb
  rw [(hf.mono hsub).integral_deriv_eq_sub,intervalIntegral.integral_const] at hi
  simp only [sub_zero,smul_eq_mul] at hi
  nlinarith only [hi]

theorem absorbed_rate {ε e D v B d : ℝ} (he : e≤1/64) (hD : 0≤D)
    (habs : 512*|ε|+B≤(2/3:ℝ)*v)
    (hd : d≤(-(2/3:ℝ)*v+32768*|ε| *e+B)*D+B) : d≤B := by
  have hm := mul_le_mul_of_nonneg_left he (by positivity : 0≤32768*|ε|)
  have hc : -(2/3:ℝ)*v+32768*|ε| *e+B≤0 := by nlinarith only [hm,habs]
  have hp := mul_nonpos_of_nonpos_of_nonneg hc hD
  linarith only [hd,hp]

theorem actual_curve_growth (ε : ℝ) (N : ℕ)
    {I J : Set ℝ} (hJ : IsOpen J) {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S)
    {V : ℝ → Plane → Plane} (hV : ContinuousOn (Function.uncurry V) (I ×ˢ S))
    (hDV : ∀ t∈I,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈I,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈I,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈ball b r,closedBall c R⊆S)
    (hA : ∀ t∈I,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) (hclock : ∀ ζ∈J,η^2*ζ∈I)
    {γ : ℝ → states N} (hγD : ∀ t∈J,γ t∈neighborhood N b r)
    (hγ : ∀ t∈J,HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t)
    (hzero : ((γ 0:State N).2:E)=0)
    {T ρ₀ v : ℝ} (hT : 0≤T) (hsub : Icc (0:ℝ) T⊆J) (hv : 0≤v)
    (hρ : ∀ t∈Icc (0:ℝ) T,0≤ρ₀-v*t ∧ ρ₀-v*t≤1/4)
    (habs : 512*|ε|+2000*A*η^2≤(2/3:ℝ)*v) (hBT : 2000*A*η^2*T≤1/128) :
    AbsolutelyContinuousOnInterval
      (fun t => energy (band N) (ρ₀-v*t) (fun m => coefficientPath γ m t)) 0 T ∧
      ∀ t∈Icc (0:ℝ) T,
        ‖lift (ρ₀-v*t) N ((γ t:State N).2:E)‖≤2000*A*η^2*t ∧
        ‖lift (ρ₀-v*t) N ((γ t:State N).2:E)‖<1/64 := by
  let F (t : ℝ) := energy (band N) (ρ₀-v*t) (fun m => coefficientPath γ m t)
  let B : ℝ := 2000*A*η^2
  have hB : 0≤B := by dsimp only [B]; positivity
  have hc := WienerGalerkinCurveRegularity.coupled_curve_contDiffOn (by norm_num : (0:ℝ)≤0) ε N
    hJ hS hconv hV hDV hdiv hcurl hR hA0 hballs hA hη hηR hclock hγD hγ
  have hAC : AbsolutelyContinuousOnInterval F 0 T := energy_ac (band N) ρ₀ v 0 T
    (fun m _ => (coefficientPath_contDiffOn hc m).mono (by simpa only [uIcc_of_le hT] using hsub))
  have hF0 : F 0=0 := by
    dsimp only [F,energy]
    apply Finset.sum_eq_zero
    intro m hm
    simp [coefficientPath_eq,hzero,coefficients]
  have hlift (t : ℝ) : ‖lift (ρ₀-v*t) N ((γ t:State N).2:E)‖=F t := norm_lift _ _ _
  have hderiv (τ : ℝ) (hτ0 : 0≤τ) (hτT : τ≤T) (hstop : ∀ t∈Icc (0:ℝ) τ,F t≤1/64) :
      ∀ᵐ t ∂volume,t∈Icc (0:ℝ) τ → deriv F t≤B := by
    have hp : uIcc (0:ℝ) τ⊆Icc (0:ℝ) T := by
      simpa only [uIcc_of_le hτ0] using Icc_subset_Icc le_rfl hτT
    have hrate := actual_curve_estimate ε N hJ hS hconv hV hDV hdiv hcurl hR hA0 hballs hA hη hηR
      hclock hγD hγ (hp.trans hsub) hv (fun t ht => hρ t (hp ht))
      (fun t ht => by rw [hlift]; exact hstop t (by simpa only [uIcc_of_le hτ0] using ht))
    filter_upwards [hrate.2] with t ht
    intro htτ
    apply absorbed_rate (ε:=ε) (e:=F t) (D:=∑ m∈band N,weight (ρ₀-v*t) 2 m*‖coefficientPath γ m t‖)
      (v:=v) (B:=B) (hstop t htτ)
    · exact Finset.sum_nonneg (fun m _ => mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))
    · exact habs
    · exact ht (by simpa only [uIcc_of_le hτ0] using htτ)
  have hstrict : ∀ t∈Icc (0:ℝ) T,F t<1/64 := by
    apply ContinuousSupportStop.lt_of_stopped_improvement hT (by norm_num : (0:ℝ)<1/64)
      (by simpa only [uIcc_of_le hT] using hAC.continuousOn) (by rw [hF0]; norm_num)
    intro τ hτ hstop
    have hsubτ : uIcc (0:ℝ) τ⊆uIcc (0:ℝ) T := by
      simpa only [uIcc_of_le hτ.1.le,uIcc_of_le hT] using Icc_subset_Icc le_rfl hτ.2
    have hlin := ac_linear_bound hτ.1.le (hAC.mono hsubτ) (hderiv τ hτ.1.le hτ.2 hstop) τ ⟨hτ.1.le,le_rfl⟩
    have htime := mul_le_mul_of_nonneg_left hτ.2 hB
    have hbudget : B*T≤1/128 := hBT
    rw [hF0] at hlin
    nlinarith only [hlin,htime,hbudget]
  have hlin := ac_linear_bound hT hAC (hderiv T hT le_rfl (fun t ht => (hstrict t ht).le))
  refine ⟨hAC,?_⟩
  intro t ht
  rw [hlift]
  have hb := hlin t ht
  rw [hF0] at hb
  exact ⟨by simpa only [zero_add,B] using hb,hstrict t ht⟩

end EulerLean.Patch.WienerGalerkinMovingRadiusBootstrap

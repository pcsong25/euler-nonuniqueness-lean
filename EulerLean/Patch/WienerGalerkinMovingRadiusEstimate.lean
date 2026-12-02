/-
The source PDF86 moving-radius inequality for the SAME actual finite
coupled Galerkin curve. Coefficient jets and C1 regularity come from its
actual real-state ODE. The changing weighted lift preserves the physical
coefficients and the selected chart/RHS by proved radius compatibility.
All singular physical exterior identities and genuine coefficient sums
precede this estimate. The instantaneous stopped smallness of the moving
norm is explicit; it is removed by the following ODE comparison/continuation,
not assumed as a uniform lifetime certificate. No higher norm is small.
-/
import EulerLean.Patch.WienerGalerkinCoefficientPath

noncomputable section
namespace EulerLean.Patch.WienerGalerkinMovingRadiusEstimate
open Set Filter Metric MeasureTheory Euler CircularMultiplier WeightedWienerSpace WienerFiniteHighBand
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift WienerGalerkinCoefficientPath
open WienerMovingRadiusRate RadialExteriorMonomialBounds
local notation "E" => Space ℤ

theorem residual_bound {N : ℕ} (γ : ℝ → states N) (η ε : ℝ) (V : ℝ → Plane → Plane) (t : ℝ)
    {ρ : ℝ} (hρ : 0≤ρ) (hρq : ρ≤1/4)
    (hsmall : ‖lift ρ N ((γ t:State N).2:E)‖≤1/64)
    {S : Set Plane} (hS : IsOpen S) (hV : DifferentiableOn ℝ (V (η^2*t)) S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V (η^2*t)) x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V (η^2*t)) x)=0)
    {R A : ℝ} (hR : 0<R) (hball : closedBall (γ t:State N).1 R⊆S)
    (hA : ∀ x∈sphere (γ t:State N).1 R,‖fderiv ℝ (V (η^2*t)) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) :
    Summable (fun m => weight ρ 1 m*‖WienerGalerkinCoefficientPath.residual η ε V γ t m‖) ∧
      wienerNorm ρ 1 (WienerGalerkinCoefficientPath.residual η ε V γ t)≤
        (32768*|ε| *energy (band N) ρ (fun m => coefficientPath γ m t)+2000*A*η^2)*
          (∑ m∈band N,weight ρ 2 m*‖coefficientPath γ m t‖)+2000*A*η^2 := by
  let g : E := ((γ t:State N).2:E)
  let G := lift ρ N g
  have hPg : projection N g=g := projection_eq_of_range N (γ t:State N).2
  have hPG : projection N G=G := projection_lift ρ N g
  have hrestrict : WienerRadiusRestriction.radiusOperator hρ 1 G=g := (restriction_lift hρ N g).trans hPg
  have hc : coefficients (weight ρ 1) G=coefficients (weight 0 1) g := by
    rw [coefficients_lift,← coefficients_projection 0 1 N g,hPg]
  have hreal : WienerReality.reality G=G :=
    lift_reality ρ N g ((mem_states_iff N (γ t)).mp (γ t).property)
  have he := WienerGalerkinRadiusCompatibility.physical_shape_field (by norm_num : (0:ℝ)≤0) hρ hρ
    η ε (V (η^2*t)) N (γ t:State N).1 G hsmall
  rw [hrestrict] at he
  have hres : WienerGalerkinCoefficientPath.residual η ε V γ t=
      coefficients (weight ρ 1) (shapeField hρ η ε (V (η^2*t)) N (γ t:State N).1 G)-
        diagonal ε (coefficients (weight ρ 1) (projection N G)) := by
    funext m
    simp only [WienerGalerkinCoefficientPath.residual,Pi.sub_apply,CircularMultiplier.diagonal,coefficientPath_eq]
    rw [he,hPG,hc]
  have hb := WienerCoupledGalerkinBounds.nonlinear_forcing_bound hρ hρq N G hsmall hreal ε
    hS hV hdiv hcurl hR hball hA hη hηR
  dsimp only at hb
  rw [← hres,hPG] at hb
  have hD : 0≤wienerNorm ρ 2 (coefficients (weight ρ 1) G) := wienerNorm_nonneg _ _ _
  have hphase : RadialNormalRemainder.phase ρ^2≤16 := by
    have he := exponential_quarter hρq
    have he0 := Real.exp_pos ρ
    unfold RadialNormalRemainder.phase
    nlinarith only [he,he0]
  have hn := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hphase (by positivity : 0≤2048*|ε|))
    (mul_nonneg (norm_nonneg G) hD)
  have hnum : wienerNorm ρ 1 (WienerGalerkinCoefficientPath.residual η ε V γ t)≤
      (32768*|ε| *‖G‖+2000*A*η^2)*wienerNorm ρ 2 (coefficients (weight ρ 1) G)+2000*A*η^2 := by
    nlinarith only [hb.2,hn]
  have hnG : ‖G‖=energy (band N) ρ (fun m => coefficientPath γ m t) := norm_lift ρ N g
  have hDG : wienerNorm ρ 2 (coefficients (weight ρ 1) G)=
      ∑ m∈band N,weight ρ 2 m*‖coefficientPath γ m t‖ := (higher_lift ρ 2 N g).2
  rw [hnG,hDG] at hnum
  exact ⟨hb.1,hnum⟩


theorem actual_curve_estimate (ε : ℝ) (N : ℕ)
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
    {a d ρ₀ v : ℝ} (hsub : uIcc a d⊆J) (hv : 0≤v)
    (hρ : ∀ t∈uIcc a d,0≤ρ₀-v*t ∧ ρ₀-v*t≤1/4)
    (hsmall : ∀ t∈uIcc a d,‖lift (ρ₀-v*t) N ((γ t:State N).2:E)‖≤1/64) :
    AbsolutelyContinuousOnInterval
      (fun t => energy (band N) (ρ₀-v*t) (fun m => coefficientPath γ m t)) a d ∧
      ∀ᵐ t ∂volume,t∈uIcc a d →
        deriv (fun u => energy (band N) (ρ₀-v*u) (fun m => coefficientPath γ m u)) t≤
          (-(2/3:ℝ)*v+32768*|ε| *energy (band N) (ρ₀-v*t) (fun m => coefficientPath γ m t)+2000*A*η^2)*
            (∑ m∈band N,weight (ρ₀-v*t) 2 m*‖coefficientPath γ m t‖)+2000*A*η^2 := by
  have hc := WienerGalerkinCurveRegularity.coupled_curve_contDiffOn (by norm_num : (0:ℝ)≤0) ε N
    hJ hS hconv hV hDV hdiv hcurl hR hA0 hballs hA hη hηR hclock hγD hγ
  have hcoeff (m : ℤ) (_hm : m∈band N) : ContDiffOn ℝ 1 (coefficientPath γ m) (uIcc a d) :=
    (coefficientPath_contDiffOn hc m).mono hsub
  have hjets (t : ℝ) (ht : t∈uIcc a d) (m : ℤ) (_hm : m∈band N) :
      HasDerivAt (coefficientPath γ m)
        ((Complex.I*((-ε*((m:ℝ)-(m.sign:ℝ)):ℝ):ℂ))*coefficientPath γ m t+
          WienerGalerkinCoefficientPath.residual η ε V γ t m) t :=
    hasDerivAt_coefficient_skew (hγ t (hsub ht)) (hγD t (hsub ht)).1.le
      (hDV _ (hclock t (hsub ht))).continuousOn (hballs _ (hγD t (hsub ht)).2) hη hηR m
  have hrate := ae_energy_deriv_le (band N) (fun m hm => ((mem_band_iff N m).mp hm).1)
    (ρ₀:=ρ₀) (v:=v) hv hcoeff hjets
  refine ⟨energy_ac (band N) ρ₀ v a d hcoeff,?_⟩
  filter_upwards [hrate] with t ht
  intro htd
  have hb := residual_bound γ η ε V t (hρ t htd).1 (hρ t htd).2 (hsmall t htd)
    hS (hDV _ (hclock t (hsub htd))) (hdiv _ (hclock t (hsub htd))) (hcurl _ (hclock t (hsub htd)))
    hR (hballs _ (hγD t (hsub htd)).2)
    (fun x hx => hA _ (hclock t (hsub htd)) x ((hballs _ (hγD t (hsub htd)).2) (sphere_subset_closedBall hx))) hη hηR
  have he : energy (band N) (ρ₀-v*t) (WienerGalerkinCoefficientPath.residual η ε V γ t)≤
      wienerNorm (ρ₀-v*t) 1 (WienerGalerkinCoefficientPath.residual η ε V γ t) :=
    hb.1.sum_le_tsum (band N) (fun m _ => mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))
  exact ((ht htd).trans (add_le_add le_rfl (he.trans hb.2))).trans_eq (by ring)

end EulerLean.Patch.WienerGalerkinMovingRadiusEstimate

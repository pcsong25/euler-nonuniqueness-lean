/-
Actual Galerkin jets and a cutoff-independent derivative bound at a fixed
smaller analytic radius. A larger-radius first norm supplies the second
norm by the genuine exponential gain. The exact imaginary self spectrum
and the already proved actual nonlinear/exterior residual bound then
control the original field. Genuine weighted summability precedes each
norm estimate. No stronger trajectory bound, derivative oracle or limit
equation is assumed; the following compactness application discharges
the first-norm bound from the constructed curves.
-/
import EulerLean.Patch.WienerFiniteRadiusLinear
import EulerLean.Patch.WienerDerivativeGain

noncomputable section
namespace EulerLean.Patch.WienerGalerkinFixedRadiusRate
open Set Metric Euler CircularMultiplier WeightedWienerSpace WeightedWienerAlgebra WienerFiniteHighBand
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift WienerFiniteRadiusLinear
open WienerGalerkinCoefficientPath WienerGalerkinMovingRadiusEstimate WienerLogDifference
local notation "E" => Space ℤ

theorem field_bound {σ θ : ℝ} (hσ : 0≤σ) (hσq : σ≤1/4) (hst : σ<θ)
    (N : ℕ) (a : states N) (η ε t : ℝ) (V : ℝ → Plane → Plane)
    {M : ℝ} (hM : M≤1/64) (ha : ‖lift θ N ((a:State N).2:E)‖≤M)
    {S : Set Plane} (hS : IsOpen S) (hV : DifferentiableOn ℝ (V (η^2*t)) S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V (η^2*t)) x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V (η^2*t)) x)=0)
    {R A : ℝ} (hR : 0<R) (hA0 : 0≤A) (hball : closedBall (a:State N).1 R⊆S)
    (hA : ∀ x∈sphere (a:State N).1 R,‖fderiv ℝ (V (η^2*t)) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) :
    ‖stateOperator σ N (realField (by norm_num : (0:ℝ)≤0) η ε V N t a)‖≤
      (513*|ε|+2000*A*η^2)*WienerDerivativeGain.gainConstant σ θ*M+2000*A*η^2 := by
  let g : E := ((a:State N).2:E)
  let G := lift σ N g
  have hG : ‖G‖≤M := (norm_lift_mono hst.le N g).trans ha
  have hsmall : ‖G‖≤1/64 := hG.trans hM
  have hPg : projection N g=g := projection_eq_of_range N (a:State N).2
  have hc : coefficients (weight σ 1) G=coefficients (weight θ 1) (lift θ N g) := by
    rw [coefficients_lift,coefficients_lift]
  have hgain := WienerDerivativeGain.weighted_bound hst 1 (higher_lift θ 1 N g).1
  rw [← norm_eq_wienerNorm θ 1 (lift θ N g),← hc] at hgain
  have hD := hgain.2.trans (mul_le_mul_of_nonneg_left ha (WienerDerivativeGain.gainConstant_pos hst).le)
  have hRemainder := residual_bound (fun _ => a) η ε V t hσ hσq hsmall
    hS hV hdiv hcurl hR hball hA hη hηR
  have he : WienerMovingRadiusRate.energy (band N) σ (fun m => coefficientPath (fun _ => a) m t)=‖G‖ :=
    (norm_lift σ N g).symm
  have hdf : (∑ m∈band N,weight σ 2 m*‖coefficientPath (fun _ => a) m t‖)=
      wienerNorm σ 2 (coefficients (weight σ 1) G) := (higher_lift σ 2 N g).2.symm
  rw [he,hdf] at hRemainder
  have hdiag := WienerSelfGalerkin.diagonal_weighted σ ε hgain.1
  have hsum := weighted_add (weight σ 1) (fun m => (weight_pos σ 1 m).le)
    (diagonal ε (coefficients (weight σ 1) G)) (residual η ε V (fun _ => a) t)
    hdiag.1 hRemainder.1
  have hbase : ‖g‖≤1/64 := by
    have hh := WienerChartRadiusCompatibility.norm_radius_le hσ G
    rw [restriction_lift,hPg] at hh
    exact hh.trans hsmall
  have hphysical : coefficients (weight σ 1) G=coefficients (weight 0 1) g := by
    rw [coefficients_lift,← coefficients_projection 0 1 N g,hPg]
  have hout : coefficients (weight σ 1)
      (stateOperator σ N (realField (by norm_num : (0:ℝ)≤0) η ε V N t a))=
        diagonal ε (coefficients (weight σ 1) G)+residual η ε V (fun _ => a) t := by
    rw [stateOperator_eq,coefficients_lift,← coefficients_projection 0 1 N
      (((realField (by norm_num : (0:ℝ)≤0) η ε V N t a):State N).2:E),projection_eq_of_range]
    rw [realField_eq (by norm_num : (0:ℝ)≤0) η ε V N t a hbase hV.continuousOn hball hη hηR]
    funext m
    simp only [Pi.add_apply,WienerGalerkinCoefficientPath.residual,coefficientPath_eq,
      CircularMultiplier.diagonal,hphysical]
    change coefficients (weight 0 1) (shapeField (by norm_num : (0:ℝ)≤0) η ε (V (η^2*t)) N
      (a:State N).1 g) m = _
    ring
  rw [norm_eq_wienerNorm σ 1,hout]
  have hD0 : 0≤wienerNorm σ 2 (coefficients (weight σ 1) G) :=
    tsum_nonneg (fun m => mul_nonneg (weight_pos σ 2 m).le (norm_nonneg _))
  have hcoef : 32768*|ε| *‖G‖+|ε|+2000*A*η^2≤513*|ε|+2000*A*η^2 := by
    have hh := mul_le_mul_of_nonneg_left hsmall (by positivity : 0≤32768*|ε|)
    nlinarith only [hh]
  have hh := hsum.2.trans (add_le_add hdiag.2 hRemainder.2)
  calc
    _ ≤ (32768*|ε| *‖G‖+|ε|+2000*A*η^2)*wienerNorm σ 2 (coefficients (weight σ 1) G)+2000*A*η^2 :=
      hh.trans_eq (by ring)
    _ ≤ (513*|ε|+2000*A*η^2)*wienerNorm σ 2 (coefficients (weight σ 1) G)+2000*A*η^2 :=
      add_le_add (mul_le_mul_of_nonneg_right hcoef hD0) le_rfl
    _ ≤ _ := by
      have hhD := mul_le_mul_of_nonneg_left hD (by positivity : 0≤513*|ε|+2000*A*η^2)
      exact (add_le_add hhD le_rfl).trans_eq (by ring)

end EulerLean.Patch.WienerGalerkinFixedRadiusRate

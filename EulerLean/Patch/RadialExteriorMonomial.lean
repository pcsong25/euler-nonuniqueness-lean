/-
Actual anti-holomorphic monomial exterior coefficients, source PDF85.
The mean is the literal pi^-1 radial-domain integral, with coefficient Cn
derived by the genuine polar identity. Generic profiles need not have mass1.
Actual weighted coefficient powers, shifts and products are summable before
reconstruction. The normal uses the full factor R+i*r_theta and subtracts
the actual mean before applying the common circle phase.
This is a static monomial ingredient for cutoff-uniform exterior estimates;
no infinite exterior-series bound, evolution or patch identification is assumed.
-/
import EulerLean.Patch.WienerGalerkinLocalExistence
import EulerLean.Patch.WienerAngularEvaluation

noncomputable section
namespace EulerLean.Patch.RadialExteriorMonomial
open Set Filter MeasureTheory Euler RadialExteriorOperator RadialMonomialMean FourierRadialConstraints
open CircularMultiplier FourierReconstruction FourierAngularDerivative WienerConvolution WienerLogSeries
open WienerLogDifference WienerProjections WienerNormalRemainder
private local instance twoPiPositive : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2*Real.pi)

def radiusCoefficients (f : ℤ → ℂ) : ℤ → ℂ := Pi.single 0 1+f
def tangent (f : ℤ → ℂ) : ℤ → ℂ := radiusCoefficients f+Complex.I • derivativeCoefficients f
def difference (f : ℤ → ℂ) (n : ℕ) : ℤ → ℂ :=
  WienerRadialProjection.shift (-(n:ℤ)-1) (coefficientPower (radiusCoefficients f) n)-
    momentCoefficient f n • Pi.single (-1) 1
def normalCoefficients (c : ℂ) (f : ℤ → ℂ) (n : ℕ) : ℤ → ℂ :=
  WienerRadialProjection.realPart (convolution (tangent f) (c • difference f n))

theorem weighted_smul {ρ : ℝ} {k : ℕ} {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m*‖f m‖)) (c : ℂ) :
    Summable (fun m => weight ρ k m*‖(c • f) m‖) := by
  simpa only [Pi.smul_apply,norm_smul,mul_left_comm] using hf.mul_left ‖c‖

theorem weighted_radius {ρ : ℝ} {k : ℕ} {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m*‖f m‖)) :
    Summable (fun m => weight ρ k m*‖radiusCoefficients f m‖) :=
  (weighted_add (weight ρ k) (fun m => (weight_pos ρ k m).le) _ _
    (WienerRadialProjection.single_weighted ρ k 0).1 hf).1

theorem weighted_power {ρ : ℝ} (hρ : 0≤ρ) {k : ℕ} {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m*‖f m‖)) (n : ℕ) :
    Summable (fun m => weight ρ k m*‖coefficientPower f n m‖) := by
  have hprod (a b : ℤ) : weight ρ k (a+b)≤weight ρ k a*weight ρ k b+weight ρ k a*weight ρ k b :=
    (weight_submultiplicative hρ k a b).trans (le_add_of_nonneg_right
      (mul_nonneg (weight_pos ρ k a).le (weight_pos ρ k b).le))
  exact (zero_order_power_bound (weight ρ k) (weight ρ k) (one_le_weight hρ k) (fun _ => le_rfl)
    (by simp [weight]) (weight_submultiplicative hρ k) hprod f hf n).1

theorem weighted_difference {ρ : ℝ} (hρ : 0≤ρ) {k : ℕ} {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m*‖f m‖)) (n : ℕ) :
    Summable (fun m => weight ρ k m*‖difference f n m‖) :=
  weighted_sub (weight ρ k) (fun m => (weight_pos ρ k m).le) _ _
    (WienerRadialProjection.shift_weighted hρ k _ (weighted_power hρ (weighted_radius hf) n)).1
    (weighted_smul (WienerRadialProjection.single_weighted ρ k (-1)).1 _)

theorem weighted_normal {ρ : ℝ} (hρ : 0≤ρ) (k : ℕ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ (k+1) m*‖f m‖)) (c : ℂ) (n : ℕ) :
    Summable (fun m => weight ρ k m*‖normalCoefficients c f n m‖) := by
  have hf0 := (summable_lower hf).1
  have hT := (weighted_add (weight ρ k) (fun m => (weight_pos ρ k m).le) _ _
    (weighted_radius hf0) (weighted_smul (derivative_weighted k hf).1 Complex.I)).1
  have hB := weighted_smul (weighted_difference hρ hf0 n) c
  have hconv := (weighted_algebra_bound (weight ρ k) (one_le_weight hρ k)
    (weight_submultiplicative hρ k) (tangent f) (c • difference f n) hT hB).2.1
  exact (WienerRadialProjection.realPart_weighted ρ k hconv).1

theorem actual_mean {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hr : ∀ m,f (-m)=star (f m)) (hs : (∑' m,‖f m‖)<1) (c : ℂ) (n : ℕ) :
    Integrable (fun y:Plane => RadialAreaCentroid.density (profile f) y • (c*(star y)^n)) volume ∧
      mean 1 (fun y:Plane => c*(star y)^n) 0 f=c*momentCoefficient f n := by
  have hm := profile_monomial_integral hf hr hs n
  have he (y : Plane) : RadialAreaCentroid.density (profile f) y • (c*(star y)^n)=
      c*(RadialAreaCentroid.density (profile f) y • (star y)^n) := by
    simp only [Complex.real_smul]
    ring
  refine ⟨(hm.1.const_mul c).congr (Eventually.of_forall (fun y => (he y).symm)),?_⟩
  change (∫ y:Plane,RadialAreaCentroid.density (profile f) y • (1 • (c*(star (0+1 • y))^n)))=_
  simp only [one_smul,zero_add]
  simp_rw [he]
  rw [integral_const_mul,hm.2]

theorem reconstruct_radius {ρ : ℝ} (hρ : 0≤ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m*‖f m‖)) (θ : 𝕋) :
    reconstruct (radiusCoefficients f) θ=1+reconstruct f θ := by
  have hδ := (CircularLogSeriesVelocity.summability_of_weighted hρ (WienerRadialProjection.single_weighted ρ 1 0).1).1
  have hplain := (CircularLogSeriesVelocity.summability_of_weighted hρ hf).1
  rw [radiusCoefficients,reconstruct_add hδ hplain,WienerRadialProjection.reconstruct_single]
  simp only [ContinuousMap.add_apply,one_smul,fourier_zero]

theorem radius_complex {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hr : ∀ m,f (-m)=star (f m)) (θ : 𝕋) : (radius f θ:ℂ)=1+reconstruct f θ := by
  have hh := real_reconstruct hf hr θ
  change ((1+(reconstruct f θ).re:ℝ):ℂ)=1+reconstruct f θ
  push_cast
  rw [hh]

theorem reconstruct_tangent {ρ : ℝ} (hρ : 0≤ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m*‖f m‖)) (hr : ∀ m,f (-m)=star (f m)) (θ : 𝕋) :
    reconstruct (tangent f) θ=(radius f θ:ℂ)+Complex.I*(slope f θ:ℂ) := by
  have hf1 := (summable_lower (k:=1) hf).1
  have hplain := (CircularLogSeriesVelocity.summability_of_weighted hρ hf1).1
  have hD := (CircularLogSeriesVelocity.summability_of_weighted hρ hf1).2
  have hdplain := summable_derivativeCoefficients hD
  have hrplain := (CircularLogSeriesVelocity.summability_of_weighted hρ (weighted_radius hf1)).1
  have hiplain : Summable (fun m => ‖(Complex.I • derivativeCoefficients f) m‖) := by
    simpa only [Pi.smul_apply,norm_smul,Complex.norm_I,one_mul] using hdplain
  have hdr := real_reconstruct hdplain (RadialNormalQuotientReality.derivative_reality hr) θ
  rw [tangent,reconstruct_add hrplain hiplain,reconstruct_smul hdplain]
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  rw [reconstruct_radius hρ hf1 θ,← radius_complex hplain hr θ,← hdr]
  rfl

theorem reconstruct_difference {ρ : ℝ} (hρ : 0≤ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m*‖f m‖)) (n : ℕ) (θ : 𝕋) :
    reconstruct (difference f n) θ=fourier (-(n:ℤ)-1) θ*(1+reconstruct f θ)^n-
      momentCoefficient f n*fourier (-1) θ := by
  have hR := weighted_radius hf
  have hRp := (CircularLogSeriesVelocity.summability_of_weighted hρ hR).1
  have hP := weighted_power hρ hR n
  have hPp := (CircularLogSeriesVelocity.summability_of_weighted hρ hP).1
  have hS := (WienerRadialProjection.shift_weighted hρ 1 (-(n:ℤ)-1) hP).1
  have hSp := (CircularLogSeriesVelocity.summability_of_weighted hρ hS).1
  have hδ := (CircularLogSeriesVelocity.summability_of_weighted hρ (WienerRadialProjection.single_weighted ρ 1 (-1)).1).1
  have hC := (CircularLogSeriesVelocity.summability_of_weighted hρ
    (weighted_smul (WienerRadialProjection.single_weighted ρ 1 (-1)).1 (momentCoefficient f n))).1
  rw [difference,WienerTimeFourierLimit.reconstruct_sub hSp hC,WienerRadialProjection.reconstruct_shift _ hPp,
    WienerAngularEvaluation.reconstruct_power hRp n,reconstruct_smul hδ,WienerRadialProjection.reconstruct_single]
  simp only [ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
    ContinuousMap.smul_apply,one_smul,smul_eq_mul,reconstruct_radius hρ hf θ]

theorem conjugate_character_power (n : ℕ) (θ : 𝕋) :
    (star (fourier 1 θ))^n=fourier (-(n:ℤ)) θ := by
  induction n with
  | zero => simp only [pow_zero,Nat.cast_zero,neg_zero,fourier_zero]
  | succ n ih =>
    rw [pow_succ,ih]
    have hh : star (fourier 1 θ)=fourier (-1) θ := by simp only [fourier_neg,Complex.star_def]
    rw [hh,← fourier_add]
    have hi : -(n:ℤ)+(-1)= -((n+1:ℕ):ℤ) := by push_cast; ring
    rw [hi]

theorem actual_difference {ρ : ℝ} (hρ : 0≤ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m*‖f m‖))
    (hr : ∀ m,f (-m)=star (f m)) (hs : (∑' m,‖f m‖)<1) (c : ℂ) (n : ℕ) (θ : 𝕋) :
    reconstruct (c • difference f n) θ=deRotated 1 (fun y:Plane => c*(star y)^n) 0 f θ := by
  have hplain := (CircularLogSeriesVelocity.summability_of_weighted hρ hf).1
  have hD := (CircularLogSeriesVelocity.summability_of_weighted hρ (weighted_difference hρ hf n)).1
  have hboundary : (star (boundary 1 0 f θ))^n=(radius f θ:ℂ)^n*fourier (-(n:ℤ)) θ := by
    have he : star (boundary 1 0 f θ)=(radius f θ:ℂ)*star (fourier 1 θ) := by
      simp only [boundary,one_smul,zero_add,Complex.real_smul,Complex.star_def,map_mul,Complex.conj_ofReal]
    rw [he,mul_pow,conjugate_character_power]
  have hc : fourier (-1) θ*fourier (-(n:ℤ)) θ=fourier (-(n:ℤ)-1) θ := by
    have hi : (-1:ℤ)+ -(n:ℤ)= -(n:ℤ)-1 := by ring
    simpa only [hi] using (fourier_add (m := -1) (n := -(n:ℤ)) (x := θ)).symm
  rw [reconstruct_smul hD]
  simp only [ContinuousMap.smul_apply,smul_eq_mul]
  rw [reconstruct_difference hρ hf n θ,deRotated,(actual_mean hplain hr hs c n).2,hboundary,
    ← radius_complex hplain hr θ,← hc]
  simp only [one_smul]
  ring

theorem reconstruct_normal {ρ : ℝ} (hρ : 0≤ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m*‖f m‖))
    (hr : ∀ m,f (-m)=star (f m)) (hs : (∑' m,‖f m‖)<1) (c : ℂ) (n : ℕ) (θ : 𝕋) :
    reconstruct (normalCoefficients c f n) θ=(areaNormal 1 (fun y:Plane => c*(star y)^n) 0 f θ:ℂ) := by
  have hf1 := (summable_lower (k:=1) hf).1
  have hT := (weighted_add (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _
    (weighted_radius hf1) (weighted_smul (derivative_weighted 1 hf).1 Complex.I)).1
  have hB := weighted_smul (weighted_difference hρ hf1 n) c
  have hTp : Summable (fun m => ‖tangent f m‖) :=
    (CircularLogSeriesVelocity.summability_of_weighted hρ hT).1
  have hBp := (CircularLogSeriesVelocity.summability_of_weighted hρ hB).1
  have hconv : Summable (fun m => ‖convolution (tangent f) (c • difference f n) m‖) :=
    (FourierReconstructionProduct.summable_norm_convolution hTp hBp).1
  rw [normalCoefficients,WienerRadialProjection.reconstruct_realPart hconv θ,
    FourierReconstructionProduct.reconstruct_convolution hTp hBp,ContinuousMap.mul_apply,
    reconstruct_tangent hρ hf hr θ,actual_difference hρ hf1 hr hs c n θ]
  simp [areaNormal,Complex.mul_re,Complex.mul_im]

theorem difference_constant_eq_zero (f : ℤ → ℂ) (hC : momentCoefficient f 0=1) :
    difference f 0=0 := by
  funext m
  by_cases hm : m= -1
  · subst m
    simp [difference,coefficientPower,WienerRadialProjection.shift,hC]
  · have hz : m+1≠0 := by omega
    simp [difference,coefficientPower,WienerRadialProjection.shift,hC,hm,hz]

theorem normal_constant_eq_zero (c : ℂ) (f : ℤ → ℂ) (hC : momentCoefficient f 0=1) :
    normalCoefficients c f 0=0 := by
  rw [normalCoefficients,difference_constant_eq_zero f hC,smul_zero]
  funext m
  simp [WienerRadialProjection.realPart,WienerReality.coefficientReflection,convolution_eq_tsum_sub]

theorem chart_constant_eq_zero {ρ : ℝ} (hρ : 0≤ρ) (g : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (hgl : low g=0) (hr : WienerReality.reality g=g) (c : ℂ) :
    normalCoefficients c (WienerAreaChartGeometry.radialCoefficients hρ g) 0=0 :=
  normal_constant_eq_zero c _ (chart_moment_zero hρ g hg hgl hr)

end EulerLean.Patch.RadialExteriorMonomial

/-
Actual weighted coefficients of the full physical radial normal velocity.
The self contribution is the proved canonical-patch linear spectrum and
normal remainder. The exterior area forcing is divided by the actual
radius using the genuine reciprocal series. All weighted sums precede
products/reconstruction. The final real-part projection is the physical
real-linear operation, not a complex analytic extension. No normal-rate,
coefficient summability or contour evolution oracle is supplied.
The generic value lemma explicitly identifies the exterior area array;
the actual source Taylor series discharges this in the chart application.
-/
import EulerLean.Patch.WienerReciprocalOneAngle
import EulerLean.Patch.RadialExteriorSeriesValue

noncomputable section
namespace EulerLean.Patch.WienerNormalRateCoefficients
open Set MeasureTheory Euler CircularMultiplier WienerProjections FourierReconstruction FourierAngularDerivative
open FourierReconstructionProduct FourierRadialConstraints WienerConvolution WienerNormalRemainder
open WienerLogDifference WeightedWienerSpace
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

def exterior (f F : ℤ→ℂ) : ℤ→ℂ := F+convolution (WienerReciprocalSeries.remainder f) F
def coefficients (ε : ℝ) (f F : ℤ→ℂ) : ℤ→ℂ :=
  WienerRadialProjection.realPart (diagonal ε f+RadialNormalRemainder.coefficients ε f+exterior f F)

theorem exterior_summable {ρ : ℝ} (hρ : 0≤ρ) {f F : ℤ→ℂ}
    (hf : Summable (fun m=>weight ρ 1 m*‖f m‖)) (hs : wienerNorm ρ 1 f≤1/2)
    (hF : Summable (fun m=>weight ρ 1 m*‖F m‖)) :
    Summable (fun m=>weight ρ 1 m*‖exterior f F m‖) := by
  have hR := (WienerReciprocalOneAngle.actual_reciprocal hρ hf hs).1
  have hC := (weighted_algebra_bound (weight ρ 1) (one_le_weight hρ 1)
    (weight_submultiplicative hρ 1) _ _ hR hF).2.1
  exact (weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) _ _ hF hC).1

theorem summable_coefficients {ρ : ℝ} (hρ : 0≤ρ) {f F : ℤ→ℂ}
    (hf : Summable (fun m=>weight ρ 2 m*‖f m‖)) (hs : wienerNorm ρ 1 f≤1/2)
    (hF : Summable (fun m=>weight ρ 1 m*‖F m‖)) (ε : ℝ) :
    Summable (fun m=>weight ρ 1 m*‖coefficients ε f F m‖) := by
  have hf1 := (summable_lower (k:=1) hf).1
  have hL := (WienerSelfGalerkin.diagonal_weighted ρ ε hf).1
  have hN := (RadialNormalRemainder.weighted_bound hρ hf hs ε).1
  have hE := exterior_summable hρ hf1 hs hF
  have hLN := (weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) _ _ hL hN).1
  have hA := (weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) _ _ hLN hE).1
  exact (WienerRadialProjection.realPart_weighted ρ 1 hA).1

theorem reality (ε : ℝ) (f F : ℤ→ℂ) (m : ℤ) :
    coefficients ε f F (-m)=star (coefficients ε f F m) := by
  simp only [coefficients,WienerRadialProjection.realPart,WienerReality.coefficientReflection,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul,neg_neg,star_mul,star_add,star_star]
  norm_num
  ring

theorem exterior_value {ρ : ℝ} (hρ : 0≤ρ) {f F : ℤ→ℂ}
    (hf : Summable (fun m=>weight ρ 1 m*‖f m‖)) (hs : wienerNorm ρ 1 f≤1/2)
    (hF : Summable (fun m=>weight ρ 1 m*‖F m‖)) (θ : ℝ) :
    angular (exterior f F) θ=(1+angular f θ)⁻¹*angular F θ := by
  have hR := WienerReciprocalOneAngle.actual_reciprocal hρ hf hs
  have hrn := (CircularLogSeriesVelocity.summability_of_weighted hρ hR.1).1
  have hFn := (CircularLogSeriesVelocity.summability_of_weighted hρ hF).1
  have hCn := (summable_norm_convolution hrn hFn).1
  change reconstruct (_+_) (θ:𝕋)=_
  rw [reconstruct_add hFn hCn,reconstruct_convolution hrn hFn]
  change angular F θ+reconstruct (WienerReciprocalSeries.remainder f) (θ:𝕋)*angular F θ=_
  rw [(hR.2 (θ:𝕋)).2]
  change angular F θ+((1+angular f θ)⁻¹-1)*angular F θ=_
  ring

theorem actual_normal_value {ρ : ℝ} (hρ : 0≤ρ) {f F : ℤ→ℂ}
    (hf : Summable (fun m=>weight ρ 2 m*‖f m‖)) (hs : wienerNorm ρ 1 f≤1/2)
    (hr : ∀m,f (-m)=star (f m)) (hF : Summable (fun m=>weight ρ 1 m*‖F m‖))
    (η ε : ℝ) (V : Plane→Plane) (b : Plane)
    (hvalue : ∀θ:𝕋,reconstruct F θ=(RadialExteriorOperator.areaNormal η V b f θ:ℂ)) (θ : ℝ) :
    angular (coefficients ε f F) θ=((inner ℝ
      (RadialNormalProjection.normal (profile f θ) (deriv (profile f) θ) (kernelCircle 1 θ))
      (RadialCanonicalFlux.velocity ε (profile f) (RadialDomain.contour (profile f) θ)+
        η • V (b+η • RadialDomain.contour (profile f) θ)-RadialExteriorOperator.mean η V b f):ℝ):ℂ) := by
  have hf1 := (summable_lower (k:=1) hf).1
  have hfn := (CircularLogSeriesVelocity.summability_of_weighted hρ hf1).1
  have hdf := (CircularLogSeriesVelocity.summability_of_weighted hρ hf1).2
  have hsum : (∑' m,‖f m‖)<1 := by
    have hb := Summable.tsum_le_tsum (fun m=>le_mul_of_one_le_left (norm_nonneg _) (one_le_weight hρ 1 m)) hfn hf1
    exact (hb.trans hs).trans_lt (by norm_num)
  have hE := exterior_summable hρ hf1 hs hF
  have hL := (WienerSelfGalerkin.diagonal_weighted ρ ε hf).1
  have hN := (RadialNormalRemainder.weighted_bound hρ hf hs ε).1
  have hLn := (CircularLogSeriesVelocity.summability_of_weighted hρ hL).1
  have hNn := (CircularLogSeriesVelocity.summability_of_weighted hρ hN).1
  have hEn := (CircularLogSeriesVelocity.summability_of_weighted hρ hE).1
  have hAdd : Summable (fun m=>‖(diagonal ε f+RadialNormalRemainder.coefficients ε f) m‖) := by
    simpa only [one_mul] using
      (WienerLogDifference.weighted_add (fun _=>1) (by intro; norm_num) _ _
        (by simpa only [one_mul] using hLn) (by simpa only [one_mul] using hNn)).1
  have hω : ((RadialDomain.domain (profile f)).indicator (fun _=>ε/Real.pi):Plane→ℝ)=
      fun y=>ε*RadialAreaCentroid.density (profile f) y := by
    funext y
    by_cases hy:y∈RadialDomain.domain (profile f) <;> simp [RadialAreaCentroid.density,hy,div_eq_mul_inv]
  have hSelf := RadialNormalRemainderValue.actual_normal_velocity hρ hf hs hr ε θ
  rw [hω] at hSelf
  have hExt : angular (exterior f F) θ=((inner ℝ
      (RadialNormalProjection.normal (profile f θ) (deriv (profile f) θ) (kernelCircle 1 θ))
      (η • V (b+η • RadialDomain.contour (profile f) θ)-RadialExteriorOperator.mean η V b f):ℝ):ℂ) := by
    rw [exterior_value hρ hf1 hs hF,show angular F θ=reconstruct F (θ:𝕋) from rfl,hvalue,
      RadialExteriorOperator.physical_areaNormal hfn hdf hsum]
    change (1+reconstruct f (θ:𝕋))⁻¹*(_)=_
    rw [← profile_complex hfn hr]
    rw [Complex.ofReal_mul]
    have hp : (profile f θ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (profile_positive hfn hsum θ).ne'
    rw [← mul_assoc,inv_mul_cancel₀ hp,one_mul]
  change reconstruct (WienerRadialProjection.realPart _) (θ:𝕋)=_
  rw [WienerRadialProjection.reconstruct_realPart (by
    have hA := weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) _ _
      (weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) _ _ hL hN).1 hE
    exact (CircularLogSeriesVelocity.summability_of_weighted hρ hA.1).1),
    reconstruct_add hAdd hEn,reconstruct_add hLn hNn]
  change (((angular (diagonal ε f) θ+angular (RadialNormalRemainder.coefficients ε f) θ)+
    angular (exterior f F) θ).re:ℂ)=_
  rw [hExt]
  simp only [Complex.add_re,Complex.ofReal_re,inner_sub_right,inner_add_right]
  congr 1
  change _=inner ℝ _ (RadialCanonicalFlux.velocity ε (profile f) (RadialDomain.contour (profile f) θ))+
    inner ℝ _ (η • V (b+η • RadialDomain.contour (profile f) θ))-inner ℝ _ (RadialExteriorOperator.mean η V b f)
  dsimp only [RadialCanonicalFlux.velocity] at hSelf ⊢
  linarith only [hSelf]

end EulerLean.Patch.WienerNormalRateCoefficients

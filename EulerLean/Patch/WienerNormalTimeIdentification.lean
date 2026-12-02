/-
Infinitesimal identification of the actual reduced area equation with the
FULL physical normal contour equation. The genuine high area jet and the
derived physical low tangency determine the complete radial jet uniquely.
The actual chart/radius chain then gives the original canonical normal
velocity at EVERY angle. The reduced coefficient jet is explicit here;
its actual Galerkin-limit/radius-compatible application is separate.
No normal representation, low-mode jet or contour transport is assumed.
-/
import EulerLean.Patch.WienerPhysicalHighRate

noncomputable section
namespace EulerLean.Patch.WienerNormalTimeIdentification
open Set MeasureTheory Euler WeightedWienerSpace CircularMultiplier WienerProjections
open WienerAreaChartGeometry WienerAreaChartRegularity WienerChartProfileConvergence
open WienerAreaChartAnalytic WienerAreaTangentUniqueness FourierAngularDerivative FourierRadialConstraints
local notation "E" => Space ℤ

theorem hasDerivAt_normal_velocity {ρ : ℝ} (hρ : 0≤ρ) (hρmax : ρ≤1/4)
    {g : ℝ→E} {g' : E} {t : ℝ} (hD : HasDerivAt g g' t) (hg : ‖g t‖<1/64)
    (hgl : ∀s,low (g s)=0) (hgr : WienerReality.reality (g t)=g t)
    (hg2 : Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g t) m‖))
    {S : Set Plane} (hS : IsOpen S) {V : Plane→Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : Metric.closedBall b R⊆S)
    (hA : ∀x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (ε : ℝ)
    (hRHS : ∀m:ℤ,coefficients (weight ρ 1) g' m=
      if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g t)) m+
        ChartAreaNormalRemainder.reducedCoefficients hρ ε (g t) m+
        WienerSourceNormalRate.forcing hρ η V b (g t) m else 0) (θ : ℝ) :
    HasDerivAt (fun s=>WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ (g s)) θ)
      (inner ℝ
        (RadialNormalProjection.normal (profile (radialCoefficients hρ (g t)) θ)
          (deriv (profile (radialCoefficients hρ (g t))) θ) (kernelCircle 1 θ))
        (RadialCanonicalFlux.velocity ε (profile (radialCoefficients hρ (g t)))
          (RadialDomain.contour (profile (radialCoefficients hρ (g t))) θ)+
          η • V (b+η • RadialDomain.contour (profile (radialCoefficients hρ (g t))) θ)-
          RadialExteriorOperator.mean η V b (radialCoefficients hρ (g t)))) t := by
  obtain ⟨k,hk,hTang,hHigh⟩ := WienerPhysicalHighRate.source_high_rate hρ hρmax (g t) hg.le
    (hgl t) hgr hg2 hS hV hdiv hcurl hR hball hA hη hηR ε
  let r := radialState hρ (g t)
  let a := shapeDifferential hρ (WienerAreaChart.coordinate hρ (g t))
    (fderiv ℂ (WienerAreaChart.coordinate hρ) (g t) g')
  have hChart : constraintDifferential hρ r a=0 ∧ high (areaDifferential hρ r a)=g' :=
    actual_chart_tangent hρ hD hg hgl
  have hHighK : high (areaDifferential hρ r k)=g' := by
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
    funext m
    exact (hHigh m).trans (hRHS m).symm
  have hnorm : ‖r‖≤1/8 := by
    have hb := (radial_first_order hρ (g t) hg.le).2.1
    have he : ‖r‖=wienerNorm ρ 1 (radialCoefficients hρ (g t)) := norm_eq_wienerNorm ρ 1 r
    rw [he]
    nlinarith only [hb,hg.le]
  have ha : a=k := tangent_unique hρ r a k hnorm (hChart.1.trans hTang.symm)
    (hChart.2.trans hHighK.symm)
  have hRadius := WienerRadialTimeChain.hasDerivAt_physical_radius hρ hD hg θ
  apply hRadius.congr_deriv
  change (angular (coefficients (weight ρ 1) a) θ).re=_
  rw [ha,hk]
  have hv := (WienerSourceNormalRate.source_properties hρ hρmax (g t) hg.le (hgl t) hgr hg2
    hS hV hdiv hcurl hR hball hA hη hηR ε).2.2 θ
  simpa only [Complex.ofReal_re] using congrArg Complex.re hv

end EulerLean.Patch.WienerNormalTimeIdentification

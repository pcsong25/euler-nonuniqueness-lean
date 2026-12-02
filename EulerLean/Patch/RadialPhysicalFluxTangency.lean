/-
Actual outward conormal flux equals radius times the physical radial
normal velocity, with the manuscript's original J and orientation.
The real reconstructed normal rate of a canonical patch plus a genuine
centered C1 stream therefore satisfies the actual low constraint
differential. All boundary integrabilities and cancellations come from
the proved stream/Green and singular self-centroid identities. A function
equality identifying a supplied coefficient representation is explicit;
no contour evolution or physical velocity tangency is an input oracle.
-/
import EulerLean.Patch.WienerFluxTangency

noncomputable section
namespace EulerLean.Patch.RadialPhysicalFluxTangency
open Set MeasureTheory Euler WeightedWienerSpace FourierAngularDerivative FourierRadialConstraints
open WienerAreaTangentUniqueness

theorem conormal_eq {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R) (θ : ℝ) (hp : R θ≠0) :
    -perp (deriv (RadialDomain.contour R) θ)=R θ •
      RadialNormalProjection.normal (R θ) (deriv R θ) (kernelCircle 1 θ) := by
  rw [(RadialDomain.hasDerivAt_contour hR θ).deriv,AdaptedRadius.perp_add,
    AdaptedRadius.perp_smul,AdaptedRadius.perp_smul,perp_perp]
  simp only [RadialNormalProjection.normal,smul_sub,smul_smul]
  rw [mul_div_cancel₀ _ hp]
  module

theorem flux_eq_radius_normal {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R) (θ : ℝ) (hp : R θ≠0)
    (U : Plane) :
    inner ℝ U (-perp (deriv (RadialDomain.contour R) θ))=R θ*inner ℝ
      (RadialNormalProjection.normal (R θ) (deriv R θ) (kernelCircle 1 θ)) U := by
  rw [conormal_eq hR θ hp,real_inner_smul_right,real_inner_comm U]

theorem actual_full_fluxes (ε : ℝ) {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R)
    (hp : ∀ θ,0<R θ) (hc : R Real.pi=R (-Real.pi)) {P : Plane → ℝ} (hP : ContDiff ℝ 1 P)
    (hMass : (∫ y:Plane,RadialAreaCentroid.density R y)=1) {q : ℝ → ℝ}
    (hq : ∀ θ,q θ=inner ℝ
      (RadialNormalProjection.normal (R θ) (deriv R θ) (kernelCircle 1 θ))
      (RadialCanonicalFlux.velocity ε R (RadialDomain.contour R θ)+
        perp (gradient P (RadialDomain.contour R θ))-RadialCenteredStreamFlux.mean R P)) :
    IntervalIntegrable (fun θ=>R θ*q θ) volume (-Real.pi) Real.pi ∧
      (∫ θ in -Real.pi..Real.pi,R θ*q θ)=0 ∧
      IntervalIntegrable (fun θ=>(R θ^2*q θ) • kernelCircle 1 θ) volume (-Real.pi) Real.pi ∧
      (∫ θ in -Real.pi..Real.pi,(R θ^2*q θ) • kernelCircle 1 θ)=0 := by
  have hF := RadialCenteredStreamFlux.full_boundary_cancellations ε hR hp hc hP hMass
  have he (θ:ℝ) : RadialCenteredStreamFlux.fullFlux ε R P θ=R θ*q θ := by
    rw [RadialCenteredStreamFlux.fullFlux,flux_eq_radius_normal hR θ (hp θ).ne',hq]
  have hev (θ:ℝ) : RadialCenteredStreamFlux.fullFlux ε R P θ • RadialDomain.contour R θ=
      (R θ^2*q θ) • kernelCircle 1 θ := by
    rw [he,RadialDomain.contour,smul_smul]
    congr 1
    ring
  have hf : RadialCenteredStreamFlux.fullFlux ε R P=(fun θ=>R θ*q θ) := funext he
  have hfv : (fun θ=>RadialCenteredStreamFlux.fullFlux ε R P θ • RadialDomain.contour R θ)=
      (fun θ=>(R θ^2*q θ) • kernelCircle 1 θ) := funext hev
  rw [hfv,hf] at hF
  exact hF

theorem actual_low_tangency {ρ : ℝ} (hρ : 0≤ρ) (r k : Space ℤ)
    (hr : ∀m,coefficients (CircularMultiplier.weight ρ 1) r (-m)=
      star (coefficients (CircularMultiplier.weight ρ 1) r m))
    (hk : ∀m,coefficients (CircularMultiplier.weight ρ 1) k (-m)=
      star (coefficients (CircularMultiplier.weight ρ 1) k m))
    (hR : ContDiff ℝ 1 (profile (coefficients (CircularMultiplier.weight ρ 1) r)))
    (hp : ∀ θ,0<profile (coefficients (CircularMultiplier.weight ρ 1) r) θ)
    {P : Plane → ℝ} (hP : ContDiff ℝ 1 P) (ε : ℝ)
    (hMass : (∫ y:Plane,RadialAreaCentroid.density
      (profile (coefficients (CircularMultiplier.weight ρ 1) r)) y)=1)
    (hq : ∀ θ,(angular (coefficients (CircularMultiplier.weight ρ 1) k) θ).re=inner ℝ
      (RadialNormalProjection.normal (profile (coefficients (CircularMultiplier.weight ρ 1) r) θ)
        (deriv (profile (coefficients (CircularMultiplier.weight ρ 1) r)) θ) (kernelCircle 1 θ))
      (RadialCanonicalFlux.velocity ε (profile (coefficients (CircularMultiplier.weight ρ 1) r))
        (RadialDomain.contour (profile (coefficients (CircularMultiplier.weight ρ 1) r)) θ)+
        perp (gradient P (RadialDomain.contour (profile (coefficients (CircularMultiplier.weight ρ 1) r)) θ))-
        RadialCenteredStreamFlux.mean (profile (coefficients (CircularMultiplier.weight ρ 1) r)) P)) :
    constraintDifferential hρ r k=0 := by
  have hc : profile (coefficients (CircularMultiplier.weight ρ 1) r) Real.pi=
      profile (coefficients (CircularMultiplier.weight ρ 1) r) (-Real.pi) := by
    have hh := periodic_profile (coefficients (CircularMultiplier.weight ρ 1) r) (-Real.pi)
    rwa [show -Real.pi+2*Real.pi=Real.pi by ring] at hh
  have hF := actual_full_fluxes ε hR hp hc hP hMass hq
  exact WienerFluxTangency.actual_flux_tangency hρ r k hr hk hF.2.1 hF.2.2.2

end EulerLean.Patch.RadialPhysicalFluxTangency

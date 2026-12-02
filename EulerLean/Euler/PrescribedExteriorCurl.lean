import EulerLean.Euler.PlanarVorticityConvection

/-!
# Actual smooth prescribed-exterior relative curl algebra

Source PDF p.86, the curl calculation before projecting the relative
velocity equation. Every input is an actual C2 plane field. The relative
convection is literally `conv(V+u1)-conv(V+u2)` and the difference w is
literally u1-u2. Product expansion and the already proved physical
convection-curl identity give the actual flux

`curl(V) w + (curl(u1)-curl(u2)) V + curl(u1) u1 - curl(u2) u2`.

The source cross-advection expression `Dw[u1+V]+D(u2+V)[w]` is proved equal
to this relative convection using genuine derivatives. With true zero
divergence of V,u1,u2, its curl becomes the two vorticity transport terms
PLUS `div(curl(V) w)`. The exterior curl is retained with its POSITIVE sign;
no global curl-free extension is assumed. All curls are physical curls,
so no normalization factor is inserted in these identities.

This module is classical spatial algebra only. It supplies no time jet,
rough limiting argument, solenoidal projection, pressure equation, energy
identity or prescribed-exterior uniqueness conclusion.
-/

noncomputable section
namespace EulerLean.Euler.PrescribedExteriorCurl
open ContinuousLinearMap PlanarConvection PlanarVorticityConvection

def relativeConvection (V u₁ u₂ : Plane → Plane) : Plane → Plane :=
  convection (V + u₁) - convection (V + u₂)

def relativeFlux (V u₁ u₂ : Plane → Plane) : Plane → Plane :=
  (vorticity V) • (u₁ - u₂) + (vorticity u₁ - vorticity u₂) • V +
    (vorticity u₁) • u₁ - (vorticity u₂) • u₂

def crossAdvection (V u₁ u₂ : Plane → Plane) (x : Plane) : Plane :=
  fderiv ℝ (u₁ - u₂) x ((u₁ + V) x) + fderiv ℝ (u₂ + V) x ((u₁ - u₂) x)

theorem vorticity_add {u v : Plane → Plane} {x : Plane}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    vorticity (u + v) x = vorticity u x + vorticity v x := by
  rw [vorticity, fderiv_add hu hv, map_add]
  rfl

theorem divergence_add {u v : Plane → Plane} {x : Plane}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    divergence (u + v) x = divergence u x + divergence v x := by
  rw [divergence, fderiv_add hu hv, map_add]
  rfl

theorem divergence_sub {u v : Plane → Plane} {x : Plane}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    divergence (u - v) x = divergence u x - divergence v x := by
  rw [divergence, fderiv_sub hu hv, map_sub]
  rfl

theorem flux_difference {V u₁ u₂ : Plane → Plane}
    (hV : Differentiable ℝ V) (h₁ : Differentiable ℝ u₁) (h₂ : Differentiable ℝ u₂) :
    (vorticity (V + u₁)) • (V + u₁) - (vorticity (V + u₂)) • (V + u₂) = relativeFlux V u₁ u₂ := by
  funext x
  change vorticity (V + u₁) x • (V x + u₁ x) - vorticity (V + u₂) x • (V x + u₂ x) =
    vorticity V x • (u₁ x - u₂ x) + (vorticity u₁ x - vorticity u₂ x) • V x +
      vorticity u₁ x • u₁ x - vorticity u₂ x • u₂ x
  rw [vorticity_add (hV x) (h₁ x), vorticity_add (hV x) (h₂ x)]
  module

theorem curl_relativeConvection {V u₁ u₂ : Plane → Plane}
    (hV : ContDiff ℝ 2 V) (h₁ : ContDiff ℝ 2 u₁) (h₂ : ContDiff ℝ 2 u₂) (x : Plane) :
    curlMap (fderiv ℝ (relativeConvection V u₁ u₂) x) = divergence (relativeFlux V u₁ u₂) x := by
  have hA : ContDiff ℝ 2 (V + u₁) := hV.add h₁
  have hB : ContDiff ℝ 2 (V + u₂) := hV.add h₂
  have hconvA : DifferentiableAt ℝ (convection (V + u₁)) x := (hasFDerivAt_convection hA x).differentiableAt
  have hconvB : DifferentiableAt ℝ (convection (V + u₂)) x := (hasFDerivAt_convection hB x).differentiableAt
  have hfluxA := (hasFDerivAt_vorticity hA x).differentiableAt.smul
    ((hA.differentiable (by norm_num)) x)
  have hfluxB := (hasFDerivAt_vorticity hB x).differentiableAt.smul
    ((hB.differentiable (by norm_num)) x)
  unfold relativeConvection
  rw [fderiv_sub hconvA hconvB, map_sub, curl_convection_eq_divergence hA,
    curl_convection_eq_divergence hB, ← divergence_sub hfluxA hfluxB,
    flux_difference (hV.differentiable (by norm_num)) (h₁.differentiable (by norm_num))
      (h₂.differentiable (by norm_num))]

theorem crossAdvection_eq_relativeConvection {V u₁ u₂ : Plane → Plane} {x : Plane}
    (hV : DifferentiableAt ℝ V x) (h₁ : DifferentiableAt ℝ u₁ x) (h₂ : DifferentiableAt ℝ u₂ x) :
    crossAdvection V u₁ u₂ x = relativeConvection V u₁ u₂ x := by
  unfold crossAdvection relativeConvection convection
  change fderiv ℝ (u₁ - u₂) x (u₁ x + V x) + fderiv ℝ (u₂ + V) x (u₁ x - u₂ x) =
    fderiv ℝ (V + u₁) x (V x + u₁ x) - fderiv ℝ (V + u₂) x (V x + u₂ x)
  rw [fderiv_sub h₁ h₂, fderiv_add h₂ hV, fderiv_add hV h₁, fderiv_add hV h₂]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.map_add, _root_.map_sub]
  module

theorem curl_crossAdvection {V u₁ u₂ : Plane → Plane}
    (hV : ContDiff ℝ 2 V) (h₁ : ContDiff ℝ 2 u₁) (h₂ : ContDiff ℝ 2 u₂) (x : Plane) :
    curlMap (fderiv ℝ (crossAdvection V u₁ u₂) x) = divergence (relativeFlux V u₁ u₂) x := by
  have he : crossAdvection V u₁ u₂ = relativeConvection V u₁ u₂ := by
    funext y
    exact crossAdvection_eq_relativeConvection ((hV.differentiable (by norm_num)) y)
      ((h₁.differentiable (by norm_num)) y) ((h₂.differentiable (by norm_num)) y)
  rw [he]
  exact curl_relativeConvection hV h₁ h₂ x

theorem relativeFlux_eq_transport (V u₁ u₂ : Plane → Plane) :
    relativeFlux V u₁ u₂ =
      (vorticity V) • (u₁ - u₂) + (vorticity u₁ - vorticity u₂) • (u₁ + V) +
        (vorticity u₂) • (u₁ - u₂) := by
  funext x
  change vorticity V x • (u₁ x - u₂ x) + (vorticity u₁ x - vorticity u₂ x) • V x +
    vorticity u₁ x • u₁ x - vorticity u₂ x • u₂ x =
      vorticity V x • (u₁ x - u₂ x) + (vorticity u₁ x - vorticity u₂ x) • (u₁ x + V x) +
        vorticity u₂ x • (u₁ x - u₂ x)
  module

theorem curl_crossAdvection_transport {V u₁ u₂ : Plane → Plane}
    (hV : ContDiff ℝ 2 V) (h₁ : ContDiff ℝ 2 u₁) (h₂ : ContDiff ℝ 2 u₂)
    (hdivV : ∀ x, divergence V x = 0) (hdiv₁ : ∀ x, divergence u₁ x = 0)
    (hdiv₂ : ∀ x, divergence u₂ x = 0) (x : Plane) :
    curlMap (fderiv ℝ (crossAdvection V u₁ u₂) x) =
      fderiv ℝ (vorticity u₁ - vorticity u₂) x ((u₁ + V) x) +
        fderiv ℝ (vorticity u₂) x ((u₁ - u₂) x) +
          divergence ((vorticity V) • (u₁ - u₂)) x := by
  have hVx := (hV.differentiable (by norm_num)) x
  have h₁x := (h₁.differentiable (by norm_num)) x
  have h₂x := (h₂.differentiable (by norm_num)) x
  have hζV := (hasFDerivAt_vorticity hV x).differentiableAt
  have hζ₁ := (hasFDerivAt_vorticity h₁ x).differentiableAt
  have hζ₂ := (hasFDerivAt_vorticity h₂ x).differentiableAt
  have hdivw : divergence (u₁ - u₂) x = 0 := by
    rw [divergence_sub h₁x h₂x, hdiv₁ x, hdiv₂ x, sub_zero]
  have hdivA : divergence (u₁ + V) x = 0 := by
    rw [divergence_add h₁x hVx, hdiv₁ x, hdivV x, add_zero]
  rw [curl_crossAdvection hV h₁ h₂, relativeFlux_eq_transport,
    divergence_add ((hζV.smul (h₁x.sub h₂x)).add ((hζ₁.sub hζ₂).smul (h₁x.add hVx)))
      (hζ₂.smul (h₁x.sub h₂x)),
    divergence_add (hζV.smul (h₁x.sub h₂x)) ((hζ₁.sub hζ₂).smul (h₁x.add hVx)),
    divergence_smul (hζ₁.sub hζ₂) (h₁x.add hVx), divergence_smul hζ₂ (h₁x.sub h₂x),
    hdivA, hdivw, mul_zero, add_zero, mul_zero, add_zero]
  ring

end EulerLean.Euler.PrescribedExteriorCurl

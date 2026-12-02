import EulerLean.Foundation.Plane
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Actual real-planar convection and the Lamb identity

The kinetic-energy derivative is derived from a genuine real Fréchet derivative
of the velocity. The antisymmetric part of that operator is its physical planar
curl times the counterclockwise quarter turn. Thus the Lamb identity concerns
actual derivatives, including at zeros of the velocity, and uses no totalized
derivative as a regularity substitute.

The source normalization curl u=2π omega is separate. This module does not
assert a weak momentum equation, pressure, or singular-integral bound. The
classical coordinate identity was located in the pinned private
`PDE/Fluid/Incompressible/EnergyIdentities.lean`; the short plane proof below
uses only mathlib real-adjoint and norm-square calculus and imports no private
library code.
-/

noncomputable section

namespace EulerLean.Euler.PlanarConvection

open ContinuousLinearMap

/-- Physical counterclockwise planar curl, as a genuine real CLM on actual
spatial derivative operators. -/
def curlMap : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.apply ℝ Plane (1 : Plane)) -
    Complex.reCLM.comp (ContinuousLinearMap.apply ℝ Plane Complex.I)

@[simp] theorem curlMap_apply (T : Plane →L[ℝ] Plane) :
    curlMap T = (T 1).im - (T Complex.I).re := rfl

def kineticEnergy (u : Plane → Plane) (x : Plane) : ℝ := ‖u x‖ ^ 2 / 2

/-- The actual derivative of kinetic energy; norm-square calculus is valid
also when the velocity vanishes. -/
theorem hasFDerivAt_kineticEnergy {u : Plane → Plane} {Du : Plane →L[ℝ] Plane} {x : Plane}
    (hu : HasFDerivAt u Du x) :
    HasFDerivAt (kineticEnergy u) ((innerSL ℝ (u x)).comp Du) x := by
  have hd := hu.norm_sq.const_mul (1 / 2 : ℝ)
  convert! hd using 1
  · funext z
    simp only [kineticEnergy]
    ring
  · ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    ring

theorem gradient_kineticEnergy {u : Plane → Plane} {Du : Plane →L[ℝ] Plane} {x : Plane}
    (hu : HasFDerivAt u Du x) : gradient (kineticEnergy u) x = Du.adjoint (u x) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! hasFDerivAt_kineticEnergy hu using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left]

/-- The exact skew part of a real operator on the physical plane. -/
theorem apply_eq_adjoint_add_curl_perp (T : Plane →L[ℝ] Plane) (v : Plane) :
    T v = T.adjoint v + curlMap T • perp v := by
  have hv : v = v.re • (1 : Plane) + v.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hTv : T v = v.re • T 1 + v.im • T Complex.I := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  have hre : (T.adjoint v).re = v.re * (T 1).re + v.im * (T 1).im := by
    simpa [Complex.inner, mul_comm] using T.adjoint_inner_left (1 : Plane) v
  have him : (T.adjoint v).im = v.re * (T Complex.I).re + v.im * (T Complex.I).im := by
    simpa [Complex.inner, mul_comm] using T.adjoint_inner_left Complex.I v
  rw [hTv]
  apply Complex.ext <;> simp [Complex.real_smul, curlMap_apply, perp_re, perp_im, hre, him] <;> ring

/-- The actual Lamb identity, with physical curl and the paper's positive
counterclockwise perpendicular operation. No divergence hypothesis is needed. -/
theorem lamb_identity {u : Plane → Plane} {Du : Plane →L[ℝ] Plane} {x : Plane}
    (hu : HasFDerivAt u Du x) :
    Du (u x) = gradient (kineticEnergy u) x + curlMap Du • perp (u x) := by
  rw [gradient_kineticEnergy hu]
  exact apply_eq_adjoint_add_curl_perp Du (u x)

/-- Testing the genuine identity against a rotated scalar gradient gives
the nonlinear vorticity pairing with its exact physical sign. -/
theorem lamb_identity_stream_test {u : Plane → Plane} {Du : Plane →L[ℝ] Plane}
    {ψ : Plane → ℝ} {x : Plane} (hu : HasFDerivAt u Du x)
    (_hψ : DifferentiableAt ℝ ψ x) :
    inner ℝ (Du (u x)) (perp (gradient ψ x)) =
      fderiv ℝ (kineticEnergy u) x (perp (gradient ψ x)) + curlMap Du * fderiv ℝ ψ x (u x) := by
  rw [lamb_identity hu, inner_add_left, real_inner_smul_left]
  have hperp (a b : Plane) : inner ℝ (perp a) (perp b) = inner ℝ a b := by
    simp [Complex.inner, perp_re, perp_im]
    ring
  rw [hperp]
  rw [← toDual_gradient (f := kineticEnergy u), ← toDual_gradient (f := ψ)]
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm (u x) (gradient ψ x)]

end EulerLean.Euler.PlanarConvection

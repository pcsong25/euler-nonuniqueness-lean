import EulerLean.Vortex.RemoteGradient
import EulerLean.Foundation.KernelThirdDerivative

/-!
# Identification of the actual third-derivative moment contraction

Source: Proposition 2.4, (2.18), PDF pp.17–18. The two moment indices are
contracted in the Euclidean basis (1,i); the free input is the gradient
index. The one-half factor is exactly the quadratic Taylor factor.
-/

noncomputable section

namespace EulerLean.Vortex.RemoteGradient

open ConfigurationField SignedMoment KernelGradient

/-- Half the actual third derivative of K contracted over its two moment
indices. All four entries use nested real Fréchet derivatives of K. -/
def thirdContraction (x : Plane) (T : Plane →L[ℝ] Plane) : Plane →L[ℝ] Plane :=
  (1 / 2 : ℝ) •
    ((T 1).re • fderiv ℝ (fun z => secondKernel z 1 1) x +
     (T Complex.I).re • fderiv ℝ (fun z => secondKernel z 1 Complex.I) x +
     (T 1).im • fderiv ℝ (fun z => secondKernel z Complex.I 1) x +
     (T Complex.I).im • fderiv ℝ (fun z => secondKernel z Complex.I Complex.I) x)

theorem thirdContraction_eq_leading {x : Plane} (hx : x ≠ 0)
    (T : Plane →L[ℝ] Plane) (hSym : (T Complex.I).re = (T 1).im) :
    thirdContraction x T = leading x T := by
  ext v
  simp [thirdContraction, fderiv_secondKernel hx, leading, momentCoefficient,
    Complex.real_smul, hSym]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc
      _ = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  ring_nf
  rw [hI3]
  ring

theorem secondMoment_symmetric (y : Configuration) :
    (secondMoment y Complex.I).re = (secondMoment y 1).im := by
  rw [secondMoment_eq]
  simp [tensor_apply, Complex.inner, Complex.mul_re, Complex.mul_im, Complex.real_smul]
  ring

theorem thirdContraction_secondMoment {x : Plane} (hx : x ≠ 0) (y : Configuration) :
    thirdContraction x (secondMoment y) = leading x (secondMoment y) :=
  thirdContraction_eq_leading hx _ (secondMoment_symmetric y)

/-- The actual source (2.18) cubic remainder, with genuine third derivatives
and operator norm. The sharper neutral-pair estimate remains separate. -/
theorem norm_signed_gradient_sub_thirdContraction_le {x : Plane} {D : ℝ}
    (hD : 0 < D) (hx : ‖x‖ = D) (y : Configuration) (hI : signedImpulse y = 0)
    (hsize : ∀ i, ‖y i‖ ≤ D / 2) :
    ‖(fderiv ℝ kernel (x - y 0) + fderiv ℝ kernel (x - y 1) -
        fderiv ℝ kernel (x - y 2) - fderiv ℝ kernel (x - y 3)) -
        thirdContraction x (secondMoment y)‖ ≤
      24 / D ^ 5 * (‖y 0‖ ^ 3 + ‖y 1‖ ^ 3 + ‖y 2‖ ^ 3 + ‖y 3‖ ^ 3) := by
  rw [thirdContraction_secondMoment (norm_pos_iff.mp (hx ▸ hD))]
  exact norm_signed_gradient_sub_le hD hx y hI hsize

end EulerLean.Vortex.RemoteGradient

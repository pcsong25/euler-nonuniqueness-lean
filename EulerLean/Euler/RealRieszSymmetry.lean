/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import EulerLean.Euler.RieszGradientL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Symmetry of the actual physical real double-Riesz maps

The Plancherel/real-symbol argument is adapted from the READ-ONLY LeanPDE
revision `188c7213dc6d05ac2eb37bfaa612fac638d51d4e`:
* `PDE/Analysis/Fourier/L2Multiplier.lean`, lines93--103, full source SHA256
  `973ba1d5dad15bd0a9a20f4f9607b5a58123ea6ed2d23430a44c51bbcb26fc64`;
* `PDE/Analysis/MeasureTheory/Lp/MultiplierPairing.lean`, lines63--70,
  full source SHA256
  `23e717292578cea62854f67b10f707a0bc8556e95268a90f2ff1629a404d0c5f`.
The Apache-2.0 license is reproduced in `LICENSES/LeanPDE-Apache-2.0.txt`.

Unlike the original generic multiplier theorem, the first statement here
specializes directly to the already constructed double-Riesz symbol and
uses its proved a.e. Fourier identity. No additional private dependency is
imported. The physical real pairing is then transported through the actual
measure-preserving Euclidean coordinates, complex embedding and real part.
The complex output is NEVER assumed real. Both inner-product integrands
are genuinely integrable by actual L2 membership before change of variables.

This proves L2 symmetry, not a finite-q or pressure estimate.
-/

noncomputable section
namespace EulerLean.Euler.RealRieszSymmetry
open Set Filter MeasureTheory PlaneMeasure PDE.Analysis.Fourier
open RieszGradientL2
open scoped ENNReal InnerProductSpace ComplexConjugate

theorem doubleRiesz_inner_symm (i j : Fin 2) (f g : ComplexL2) :
    inner ℂ (doubleRiesz i j f) g = inner ℂ f (doubleRiesz i j g) := by
  rw [← Lp.inner_fourier_eq (doubleRiesz i j f) g,
    ← Lp.inner_fourier_eq f (doubleRiesz i j g), L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fourier_doubleRiesz_ae i j f, fourier_doubleRiesz_ae i j g] with ξ hf hg
  rw [hf, hg]
  simp only [RCLike.inner_apply, map_mul, conj_doubleRieszSymbol]
  ring

theorem inner_riesz_eq_complex_re (i j : Fin 2) (f g : RealL2) :
    inner ℝ (riesz i j f) g =
      (inner ℂ (doubleRiesz i j (sourceClass f)) (sourceClass g)).re := by
  have hi := L2.integrable_inner (𝕜 := ℂ) (doubleRiesz i j (sourceClass f)) (sourceClass g)
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x : Plane, (inner ℂ
        (doubleRiesz i j (sourceClass f) (euclideanCoordinates x))
        (sourceClass g (euclideanCoordinates x))).re := by
      apply integral_congr_ae
      filter_upwards [coeFn_riesz i j f, sourceClass_plane_ae g] with x hx hg
      rw [hx, hg]
      simp [RCLike.inner_apply, Complex.mul_re]
    _ = ∫ y : Space, (inner ℂ (doubleRiesz i j (sourceClass f) y) (sourceClass g y)).re :=
      integral_euclideanCoordinates (fun y : Space =>
        (inner ℂ (doubleRiesz i j (sourceClass f) y) (sourceClass g y)).re)
    _ = _ := integral_re hi

theorem riesz_inner_symm (i j : Fin 2) (f g : RealL2) :
    inner ℝ (riesz i j f) g = inner ℝ f (riesz i j g) := by
  calc
    _ = (inner ℂ (doubleRiesz i j (sourceClass f)) (sourceClass g)).re :=
      inner_riesz_eq_complex_re i j f g
    _ = (inner ℂ (sourceClass f) (doubleRiesz i j (sourceClass g))).re :=
      congrArg Complex.re (doubleRiesz_inner_symm i j (sourceClass f) (sourceClass g))
    _ = (inner ℂ (doubleRiesz i j (sourceClass g)) (sourceClass f)).re := by
      rw [← inner_conj_symm]
      rfl
    _ = inner ℝ (riesz i j g) f := (inner_riesz_eq_complex_re i j g f).symm
    _ = _ := real_inner_comm _ _

theorem isSelfAdjoint_riesz (i j : Fin 2) : IsSelfAdjoint (riesz i j) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact riesz_inner_symm i j

end EulerLean.Euler.RealRieszSymmetry

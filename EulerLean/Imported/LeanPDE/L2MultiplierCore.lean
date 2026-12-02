/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.Holder

/-!
# The pinned L2 Fourier-multiplier core

Adapted from the read-only LeanPDE revision
`188c7213dc6d05ac2eb37bfaa612fac638d51d4e`, original path
`PDE/Analysis/Fourier/L2Multiplier.lean`, full original SHA256
`973ba1d5dad15bd0a9a20f4f9607b5a58123ea6ed2d23430a44c51bbcb26fc64`.
The Apache-2.0 copyright header is preserved; the license is reproduced at
`LICENSES/LeanPDE-Apache-2.0.txt`.

The retained definitions and proofs are the actual Plancherel construction,
its action, and its two norm bounds. Lean4.35 module/public/expose syntax is
removed. The imports are reduced to mathlib's L2 Fourier isometry and Holder
bilinear map; no private module graph is imported. The tempered-distribution
identification and self-adjointness tails, and their extra imports, are omitted.
The retained mathematical blocks are unchanged.

This constructs a genuine bounded L2 operator from an L-infinity symbol.
It supplies no general real-q multiplier theorem, pressure, velocity-gradient
identification, or identification of a physical singular-integral kernel.
-/

noncomputable section

open FourierTransform MeasureTheory
open scoped ENNReal

open MeasureTheory.Lp

namespace PDE.Analysis.Fourier

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The L² operator with an essentially bounded Fourier symbol. The symbol is
an L∞ class, so changing it on a null set leaves the operator unchanged. -/
def fourierMultiplierL2 (m : Lp ℂ ∞ (volume : Measure E)) :
    Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
  fourierInvCLM ℂ (Lp F 2 (volume : Measure E)) ∘L
    ((ContinuousLinearMap.lsmul ℂ ℂ (E := F)).holderL volume ∞ 2 2 m) ∘L
      fourierCLM ℂ (Lp F 2 (volume : Measure E))

/-- The operator acts by multiplying the Fourier transform in L². -/
theorem fourierMultiplierL2_apply (m : Lp ℂ ∞ (volume : Measure E))
    (f : Lp F 2 (volume : Measure E)) :
    fourierMultiplierL2 m f = 𝓕⁻ (m • 𝓕 f : Lp F 2 (volume : Measure E)) := by
  change 𝓕⁻ ((ContinuousLinearMap.lsmul ℂ ℂ (E := F)).holder 2 m (𝓕 f)) = _
  apply congrArg (fun z : Lp F 2 (volume : Measure E) ↦ 𝓕⁻ z)
  apply Lp.ext
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ (E := F)).coeFn_holder (r := 2) m (𝓕 f),
    Lp.coeFn_lpSMul (r := 2) m (𝓕 f)] with x hholder hsmul
  exact hholder.trans hsmul.symm

/-- Plancherel and Hölder bound each output by the L∞ symbol norm times the
input L² norm. -/
theorem norm_fourierMultiplierL2_apply_le (m : Lp ℂ ∞ (volume : Measure E))
    (f : Lp F 2 (volume : Measure E)) :
    ‖fourierMultiplierL2 m f‖ ≤ ‖m‖ * ‖f‖ := by
  rw [fourierMultiplierL2_apply]
  calc
    ‖𝓕⁻ (m • 𝓕 f : Lp F 2 (volume : Measure E))‖ =
        ‖(m • 𝓕 f : Lp F 2 (volume : Measure E))‖ :=
      (Lp.fourierTransformₗᵢ E F).symm.norm_map _
    _ ≤ ‖m‖ * ‖𝓕 f‖ := Lp.norm_smul_le m (𝓕 f)
    _ = ‖m‖ * ‖f‖ := by rw [Lp.norm_fourier_eq]

/-- The operator norm is at most the essential supremum of the Fourier symbol. -/
theorem norm_fourierMultiplierL2_le (m : Lp ℂ ∞ (volume : Measure E)) :
    ‖fourierMultiplierL2 (F := F) m‖ ≤ ‖m‖ :=
  (fourierMultiplierL2 (F := F) m).opNorm_le_bound (norm_nonneg m)
    (norm_fourierMultiplierL2_apply_le m)

end PDE.Analysis.Fourier

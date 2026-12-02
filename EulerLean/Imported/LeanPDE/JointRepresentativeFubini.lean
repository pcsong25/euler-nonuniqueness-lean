/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Minimal pinned Fubini lemma for actual joint L2 representatives

Read-only LeanPDE revision `188c7213dc6d05ac2eb37bfaa612fac638d51d4e`.
Original files and full SHA256:
* `PDE/Analysis/MeasureTheory/Lp/Fubini.lean`:
  `78f495b5a55294f125a8314bc05b8eec8f75fb2487005a98d1196be71cf2d9f0`;
* `PDE/Analysis/MeasureTheory/LpNorm.lean`:
  `abc23315b48269ffe176ecf11db719c4f0bd1612a8ebf5238102f8af8199b67e`.

Only the finite norm-power identity, squared-L2-norm identity and actual product-L2 membership
theorem needed for pressure are retained; types and proofs are unchanged.
Module/public/expose syntax, unrelated Fubini pairing lemmas and the broad
private LpNorm import are omitted. Imports are primary mathlib-only.
The complete Apache-2.0 license is `LICENSES/LeanPDE-Apache-2.0.txt`.
Joint measurability and section agreement remain honest inputs here; the
pressure application constructs them using the actual joint-representative
theorem, rather than assuming them as pressure existence data.
-/

noncomputable section

open Filter
open scoped ENNReal

namespace MeasureTheory

theorem Lp.norm_rpow_eq_integral
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (hp_zero : p ≠ 0) (hp_top : p ≠ ∞)
    (u : Lp E p μ) :
    ‖u‖ ^ p.toReal = ∫ x, ‖u x‖ ^ p.toReal ∂μ := by
  have hnonneg : 0 ≤ ∫ x, ‖u x‖ ^ p.toReal ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (u x)) _
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm hp_zero hp_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _),
    Real.rpow_inv_rpow hnonneg (ENNReal.toReal_pos hp_zero hp_top).ne']

theorem Lp.norm_sq_eq_integral_norm_sq
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    Lp.norm_rpow_eq_integral two_ne_zero ENNReal.ofNat_ne_top f

theorem memLp_prod_of_ae_eq_L2_sections
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {u : α → Lp E 2 ν} {U : α × β → E}
    (hu : MemLp u 2 μ) (hU : AEStronglyMeasurable U (μ.prod ν))
    (hsection : ∀ᵐ t ∂μ, (fun x ↦ U (t, x)) =ᵐ[ν] (u t : β → E)) :
    MemLp U 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm hU).2
  apply (integrable_prod_iff (hU.norm.pow 2)).2
  constructor
  · filter_upwards [hsection] with t ht
    exact ((Lp.memLp (u t)).norm.integrable_sq).congr
      (ht.fun_comp (fun z : E ↦ ‖z‖ ^ 2)).symm
  · have hnorm :
        (fun t ↦ ∫ x, ‖‖U (t, x)‖ ^ 2‖ ∂ν) =ᵐ[μ] fun t ↦ ‖u t‖ ^ 2 := by
      filter_upwards [hsection] with t ht
      calc
        (∫ x, ‖‖U (t, x)‖ ^ 2‖ ∂ν) = ∫ x, ‖(u t) x‖ ^ 2 ∂ν := by
          apply integral_congr_ae
          filter_upwards [ht] with x hx
          rw [hx, Real.norm_of_nonneg (sq_nonneg _)]
        _ = ‖u t‖ ^ 2 := (Lp.norm_sq_eq_integral_norm_sq (u t)).symm
    exact hu.norm.integrable_sq.congr hnorm.symm

end MeasureTheory

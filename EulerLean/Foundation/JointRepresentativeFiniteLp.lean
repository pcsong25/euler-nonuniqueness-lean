/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team; EulerLean contributors
-/
import EulerLean.Imported.LeanPDE.JointRepresentativeFubini

/-! Finite-exponent product membership for a genuine joint representative.

This is a new real-power generalization of the L2 proof in read-only LeanPDE
`PDE/Analysis/MeasureTheory/Lp/Fubini.lean`, revision
`188c7213dc6d05ac2eb37bfaa612fac638d51d4e`, SHA256
`78f495b5a55294f125a8314bc05b8eec8f75fb2487005a98d1196be71cf2d9f0`.
It is not an unchanged port. The already certified norm-power identity in
JointRepresentativeFubini is reused; the private source is not imported or edited.
The full license is LICENSES/LeanPDE-Apache-2.0.txt.

Only the inner measure is s-finite. The Fact supplies the actual normed topology
on the outer Lp-valued path; real exponents r>1 supply it internally at application.
Both section integrabilities in Fubini's criterion are proved before using it.
Joint measurability and actual AE section agreement are honest inputs, not a
pressure or product-membership certificate.
-/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace EulerLean.Euler.JointRepresentativeFiniteLp

theorem memLp_prod_of_ae_eq_sections
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_zero : p ≠ 0) (hp_top : p ≠ ∞)
    {u : α → Lp E p ν} {U : α × β → E}
    (hu : MemLp u p μ) (hU : AEStronglyMeasurable U (μ.prod ν))
    (hsection : ∀ᵐ t ∂μ, (fun x ↦ U (t, x)) =ᵐ[ν] (u t : β → E)) :
    MemLp U p (μ.prod ν) := by
  have hPower : AEStronglyMeasurable (fun z ↦ ‖U z‖ ^ p.toReal) (μ.prod ν) :=
    (Real.continuous_rpow_const ENNReal.toReal_nonneg).comp_aestronglyMeasurable hU.norm
  have hSections : ∀ᵐ t ∂μ, Integrable (fun x ↦ ‖U (t, x)‖ ^ p.toReal) ν := by
    filter_upwards [hsection] with t ht
    exact ((Lp.memLp (u t)).integrable_norm_rpow hp_zero hp_top).congr
      (ht.fun_comp (fun z : E ↦ ‖z‖ ^ p.toReal)).symm
  have hNorm :
      (fun t ↦ ∫ x, ‖‖U (t, x)‖ ^ p.toReal‖ ∂ν) =ᵐ[μ]
        fun t ↦ ‖u t‖ ^ p.toReal := by
    filter_upwards [hsection] with t ht
    calc
      (∫ x, ‖‖U (t, x)‖ ^ p.toReal‖ ∂ν) = ∫ x, ‖(u t) x‖ ^ p.toReal ∂ν := by
        apply integral_congr_ae
        filter_upwards [ht] with x hx
        rw [hx, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      _ = ‖u t‖ ^ p.toReal := (Lp.norm_rpow_eq_integral hp_zero hp_top (u t)).symm
  have hOuter : Integrable (fun t ↦ ∫ x, ‖‖U (t, x)‖ ^ p.toReal‖ ∂ν) μ :=
    (hu.integrable_norm_rpow hp_zero hp_top).congr hNorm.symm
  have hProduct : Integrable (fun z ↦ ‖U z‖ ^ p.toReal) (μ.prod ν) :=
    (integrable_prod_iff hPower).2 ⟨hSections, hOuter⟩
  exact (integrable_norm_rpow_iff hU hp_zero hp_top).1 hProduct

end EulerLean.Euler.JointRepresentativeFiniteLp

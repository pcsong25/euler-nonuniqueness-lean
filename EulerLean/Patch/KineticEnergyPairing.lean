import EulerLean.Euler.CanonicalCurlC1
import EulerLean.Patch.LogPotentialGradient

/-!
# Genuine compact-cutoff kinetic/logarithmic-potential pairing

Source: Section7.1, PDFp76. The actual C1 compact test is χΨ, where Ψ
is the literal logarithmic potential with its proved actual derivative.
Its true product gradient and the origin-including canonical curl pairing
give the finite-cutoff identity with the physical minus 2π factor.
All three resulting integrands are proved absolutely integrable first.
Neither neutrality nor a cutoff-limit or global kinetic-energy identity
is assumed or asserted.
-/

noncomputable section

namespace EulerLean.Patch.KineticEnergyPairing

open Set Filter MeasureTheory Euler LogPotentialGradient
open scoped ENNReal Topology

section Source

variable {ω : Plane → ℝ} (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) {R : ℝ}
  (hsupport : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ω y = 0)
  {χ : Plane → ℝ} (hχ : ContDiff ℝ 1 χ)

include h1 hTop hsupport hχ

/-- The actual product derivative, transferred by the real Riesz map.
Both factors are genuinely C1 before their gradients are multiplied. -/
theorem gradient_cutoff_potential (x : Plane) :
    gradient (fun y => χ y * potential ω y) x =
      χ x • gradient (potential ω) x + potential ω x • gradient χ x := by
  simp only [gradient, fderiv_fun_mul (hχ.differentiable (by norm_num) x)
    ((contDiff_one_potential h1 hTop hsupport).differentiable (by norm_num) x), map_add, map_smul]

/-- The physical stream convention makes the first product-gradient
term exactly χu, with the source's actual orientation. -/
theorem perp_gradient_cutoff_potential (x : Plane) :
    perp (gradient (fun y => χ y * potential ω y) x) =
      χ x • canonicalVelocity ω x + potential ω x • perp (gradient χ x) := by
  rw [gradient_cutoff_potential h1 hTop hsupport hχ, AdaptedRadius.perp_add,
    AdaptedRadius.perp_smul, AdaptedRadius.perp_smul, perp_gradient_potential h1 hTop hsupport]

theorem inner_cutoff_gradient (x : Plane) :
    inner ℝ (canonicalVelocity ω x) (perp (gradient (fun y => χ y * potential ω y) x)) =
      χ x * ‖canonicalVelocity ω x‖ ^ 2 +
        potential ω x * inner ℝ (canonicalVelocity ω x) (perp (gradient χ x)) := by
  rw [perp_gradient_cutoff_potential h1 hTop hsupport hχ, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- The compact cutoff localizes the continuous kinetic density and
the actual continuous first derivative of the cutoff. No global uL2 or
global integrability of Ψ is required. -/
theorem tested_integrability (hc : HasCompactSupport χ) :
    Integrable (fun x : Plane => χ x * ‖canonicalVelocity ω x‖ ^ 2) volume ∧
      Integrable (fun x : Plane => potential ω x *
        inner ℝ (canonicalVelocity ω x) (perp (gradient χ x))) volume ∧
      Integrable (fun x : Plane => ω x * χ x * potential ω x) volume := by
  have hu := continuous_canonicalVelocity_of_memLp_one_top h1 hTop
  have hp := (contDiff_one_potential h1 hTop hsupport).continuous
  have hg : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hχ.continuous_fderiv (by norm_num))
  have hcross : Continuous (fun x : Plane => potential ω x *
      inner ℝ (canonicalVelocity ω x) (perp (gradient χ x))) :=
    hp.mul (hu.inner (continuous_const.mul hg))
  have hcrossInt : Integrable (fun x : Plane => potential ω x *
      inner ℝ (canonicalVelocity ω x) (perp (gradient χ x))) volume := by
    apply (hcross.continuousOn.integrableOn_compact hc).integrable_of_forall_notMem_eq_zero
    intro x hx
    simp only [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero, perp_zero,
      inner_zero_right, mul_zero]
  have htest : ContDiff ℝ 1 (fun x => χ x * potential ω x) :=
    hχ.mul (contDiff_one_potential h1 hTop hsupport)
  have ht := CanonicalCurlC1.canonical_inner_perp_gradient h1 hTop htest hc.mul_right
  refine ⟨(hχ.continuous.mul (hu.norm.pow 2)).integrable_of_hasCompactSupport hc.mul_right,
    hcrossInt, ?_⟩
  simpa only [mul_assoc] using ht.2.1

/-- The exact finite-cutoff energy pairing. The genuine C1 test χΨ is
constructed, all integrabilities are derived, and the product sign is
proved before the tested curl identity is split into its two integrals. -/
theorem cutoff_energy_identity (hc : HasCompactSupport χ) :
    Integrable (fun x : Plane => χ x * ‖canonicalVelocity ω x‖ ^ 2) volume ∧
      Integrable (fun x : Plane => potential ω x *
        inner ℝ (canonicalVelocity ω x) (perp (gradient χ x))) volume ∧
      Integrable (fun x : Plane => ω x * χ x * potential ω x) volume ∧
      (∫ x : Plane, χ x * ‖canonicalVelocity ω x‖ ^ 2) +
        (∫ x : Plane, potential ω x * inner ℝ (canonicalVelocity ω x) (perp (gradient χ x))) =
          -(2 * Real.pi) * ∫ x : Plane, ω x * χ x * potential ω x := by
  obtain ⟨hk, he, hw⟩ := tested_integrability h1 hTop hsupport hχ hc
  have htest : ContDiff ℝ 1 (fun x => χ x * potential ω x) :=
    hχ.mul (contDiff_one_potential h1 hTop hsupport)
  have ht := CanonicalCurlC1.canonical_inner_perp_gradient h1 hTop htest hc.mul_right
  refine ⟨hk, he, hw, ?_⟩
  have heq := ht.2.2
  simp_rw [inner_cutoff_gradient h1 hTop hsupport hχ] at heq
  rw [integral_add hk he] at heq
  simpa only [mul_assoc] using heq

end Source

end EulerLean.Patch.KineticEnergyPairing

import EulerLean.Euler.CanonicalRegularFlow
import EulerLean.Euler.ContinuousLabelDynamics
import EulerLean.Euler.CompactLabelTransport
import EulerLean.Euler.LagrangianKernel

/-!
# Actual Banach label dynamics for prescribed canonical transport

Genuine strong L1/L3 vorticity paths and a uniform L1/L-infinity bound
construct the canonical flow, including its joint continuity, measure
preservation and actual trajectory FTC. Exact transport by that same flow
identifies its singular label interaction through the a.e. inverse formula.
The true complete-Banach primitive then gives a C1 configuration on any
compact label ball, independently of a support radius for the datum.

No regularity, measure preservation, force identity or Banach lift of the
prescribed maps is assumed. Euler momentum and nonlinear uniqueness are
separate statements; the transport hypothesis is an actual transport
identity, not a substituted evolution equation.
-/

noncomputable section

namespace EulerLean.Euler.CanonicalLabelDynamics

open Set Filter MeasureTheory CompactLabelTransport ContinuousLabelDynamics
open scoped ENNReal Topology

section Canonical

variable {ω : ℝ → Plane → ℝ}
  (h1 : StrongLpPath ω 1 le_rfl volume)
  (h3 : StrongLpPath ω 3 (by norm_num) volume)
  (hTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) ⊤ volume) {M : ℝ}
  (hM : ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M)
  {w₀ : Plane → ℝ} (hw1 : MemLp w₀ 1 volume) (hwTop : MemLp w₀ ⊤ volume)
  (htransport : Flow.ExactTransport ω w₀ (CanonicalRegularFlow.forward ω))

include h1 h3 hTop hM hw1 hwTop htransport

/-- Both singular integrands are genuinely integrable. The inverse
transport formula is used only a.e.; the prescribed vorticity need not
literally be defined as inverse composition. -/
theorem integrable_and_eq_canonical (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    Integrable (fun a : Plane => w₀ a • kernel (x - canonicalTwoTimeFlow ω t 0 a)) volume ∧
      Integrable (fun y : Plane => ω t y • kernel (x - y)) volume ∧
      LagrangianKernel.velocity w₀ (canonicalTwoTimeFlow ω t 0) x = canonicalVelocity (ω t) x := by
  have hi := CanonicalRegularFlow.inverse_at h1 h3 hTop hM ht
  have hlag := LagrangianKernel.integrable_and_eq_canonical hi hw1 hwTop x
  have heq : ω t =ᵐ[volume] w₀ ∘ CanonicalRegularFlow.inverse ω t :=
    (hi.transport_iff (ω t) w₀).mp (htransport t ht)
  have hcanonical : canonicalVelocity (w₀ ∘ CanonicalRegularFlow.inverse ω t) x =
      canonicalVelocity (ω t) x := by
    unfold canonicalVelocity
    apply integral_congr_ae
    filter_upwards [heq] with y hy
    rw [hy]
  exact ⟨hlag.1,
    integrable_vorticity_smul_kernel_of_memLp_one_top (h1.memLp t ht) (hTop t ht) x,
    hlag.2.trans hcanonical⟩

/-- The actual canonical flow has a genuine C1 compact-label Banach lift,
with its actual continuous, time-integrable singular interaction velocity.
The radius S is arbitrary and is not tied to an initial support ball. -/
theorem exists_label_dynamics (S : ℝ) :
    ∃ Y V : ℝ → C(Labels S, Plane),
      ContDiff ℝ 1 Y ∧ Y 0 = initialConfiguration S ∧ Continuous V ∧
      IntervalIntegrable V volume 0 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Y (V t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ a : Labels S,
        Y t a = canonicalTwoTimeFlow ω t 0 a) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : Labels S,
        V t a = LagrangianKernel.velocity w₀ (canonicalTwoTimeFlow ω t 0) (Y t a) := by
  have hF : ContinuousOn (Function.uncurry (fun t => canonicalVelocity (ω t)))
      (Icc (0 : ℝ) 1 ×ˢ univ) := continuousOn_canonicalVelocity_spacetime h1 h3 hTop
  have hforward : Continuous (fun p : Icc (0 : ℝ) 1 × Labels S =>
      canonicalTwoTimeFlow ω p.1 0 p.2) :=
    (continuous_canonical_forward_inverse h1 h3 hTop hM).1.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hparam : Continuous (fun p : Icc (0 : ℝ) 1 × Labels S =>
      ((p.1 : ℝ), canonicalTwoTimeFlow ω p.1 0 p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk hforward
  have hv : Continuous (fun p : Icc (0 : ℝ) 1 × Labels S =>
      canonicalVelocity (ω p.1) (canonicalTwoTimeFlow ω p.1 0 p.2)) :=
    hF.comp_continuous hparam (fun p => ⟨p.1.2, mem_univ _⟩)
  let v : C(Icc (0 : ℝ) 1 × Labels S, Plane) := ⟨_, hv⟩
  let Y := configuration (initialConfiguration S) v
  let V := extendedVelocity v
  have hV : Continuous V := continuous_extendedVelocity v
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (a : Labels S) :
      Y t a = canonicalTwoTimeFlow ω t 0 a := by
    have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hpoint := (((canonicalTwoTimeFlow_properties h1 h3 hTop hM).1 0 hz
      (a : Plane)).2.2 t ht).2.2.2
    calc
      Y t a = (a : Plane) + ∫ s in (0 : ℝ)..t, V s a := configuration_apply _ v t a
      _ = (a : Plane) + ∫ s in (0 : ℝ)..t,
          canonicalVelocity (ω s) (canonicalTwoTimeFlow ω s 0 a) := by
        apply congrArg (fun z : Plane => (a : Plane) + z)
        apply intervalIntegral.integral_congr
        intro s hs
        exact extendedVelocity_of_mem v (uIcc_subset_Icc hz ht hs) a
      _ = canonicalTwoTimeFlow ω t 0 a := hpoint.symm
  refine ⟨Y, V, contDiff_configuration _ v, configuration_initial _ v, hV,
    hV.intervalIntegrable 0 1, fun t _ => hasDerivAt_configuration _ v t, heq, ?_⟩
  intro t ht a
  have hlag := (integrable_and_eq_canonical h1 h3 hTop hM hw1 hwTop htransport t ht
    (canonicalTwoTimeFlow ω t 0 a)).2.2
  calc
    V t a = canonicalVelocity (ω t) (canonicalTwoTimeFlow ω t 0 a) :=
      extendedVelocity_of_mem v ht a
    _ = LagrangianKernel.velocity w₀ (canonicalTwoTimeFlow ω t 0)
        (canonicalTwoTimeFlow ω t 0 a) := hlag.symm
    _ = _ := congrArg (LagrangianKernel.velocity w₀ (canonicalTwoTimeFlow ω t 0))
      (heq t ht a).symm

end Canonical

end EulerLean.Euler.CanonicalLabelDynamics

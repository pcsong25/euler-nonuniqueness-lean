import EulerLean.Euler.RegularizedKernel
import EulerLean.Euler.CanonicalTrajectory
import EulerLean.Patch.KernelMoment

/-!
# Genuine associativity for regularized Biot–Savart velocity

The singular middle factor K is not globally integrable. Absolute joint
integrability follows instead from the proved L1/Linfinity interaction
estimate, after a genuine measure-preserving reflection/translation. This
justifies Fubini and identifies the regularized velocity with spatial
mollification of the actual canonical velocity.
-/

noncomputable section

namespace EulerLean.Euler.RegularizedConvolution

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped Convolution ENNReal

def velocity (ρ ω : Plane → ℝ) : Plane → Plane :=
  ω ⋆[lsmul ℝ ℝ, volume] RegularizedKernel.regularized ρ

theorem velocity_eq_mollification {ρ ω : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hω1 : MemLp ω 1 volume) (hωtop : MemLp ω ⊤ volume) (x₀ : Plane) :
    velocity ρ ω x₀ = VelocityMollification.velocity ρ (fun _ => canonicalVelocity ω) 0 x₀ := by
  let L : ℝ →L[ℝ] Plane →L[ℝ] Plane := lsmul ℝ ℝ
  have hfg (x : Plane) : ConvolutionExistsAt ρ kernel x L volume :=
    RegularizedKernel.integrable_integrand hρ hc x
  have hgk (x : Plane) : ConvolutionExistsAt kernel ω x L.flip volume := by
    have h : ConvolutionExistsAt ω kernel x L volume :=
      integrable_vorticity_smul_kernel_of_memLp_one_top hω1 hωtop x
    exact h.integrable_swap
  have hmp : MeasurePreserving (fun x : Plane => x₀ - x) volume volume :=
    (volume : Measure Plane).measurePreserving_sub_left x₀
  have hi := Patch.KernelMoment.integrable_interactionDensity
    (hω1.comp_measurePreserving hmp) (hωtop.comp_measurePreserving hmp)
    (hρ.continuous.memLp_of_hasCompactSupport hc)
  have hi' : Integrable (uncurry fun x y : Plane =>
      L (ρ y) (L.flip (kernel (x - y)) (ω (x₀ - x)))) (volume.prod volume) := by
    convert hi using 1
    ext p
    simp only [Patch.KernelMoment.interactionDensity, L, lsmul_apply, flip_apply, uncurry, comp_apply,
      smul_smul, mul_comm]
  have hassoc := convolution_assoc' L L.flip L L.flip
    (fun a b c => by simp only [L, lsmul_apply, flip_apply, smul_smul, mul_comm])
    (Eventually.of_forall hfg) (Eventually.of_forall hgk) hi'
  have hkω : kernel ⋆[L.flip, volume] ω = canonicalVelocity ω := by
    exact convolution_flip _
  have hleft : velocity ρ ω = (ρ ⋆[L, volume] kernel) ⋆[L.flip, volume] ω := by
    exact (convolution_flip _).symm
  rw [hleft, hassoc, hkω]
  rfl

/-- The regularized convolution has a speed bound independent of the
regularization index, from the actual unchanged vorticity norms. -/
theorem norm_sequence_velocity_le {ω : Plane → ℝ}
    (hω1 : MemLp ω 1 volume) (hωtop : MemLp ω ⊤ volume) {M : ℝ}
    (hM : (eLpNorm ω 1 volume).toReal + (eLpNorm ω ⊤ volume).toReal ≤ M)
    (n : ℕ) (x : Plane) :
    ‖velocity (MollifierApproximation.mollifier n) ω x‖ ≤ (2 * Real.pi + 1) * M := by
  rw [velocity_eq_mollification (MollifierApproximation.contDiff_mollifier n)
    (MollifierApproximation.hasCompactSupport_mollifier n) hω1 hωtop]
  exact MollifierApproximation.norm_velocity_le (a := 0) (b := 1)
    (fun _ _ z => norm_canonicalVelocity_le_uniform_one_top hω1 hωtop hM z)
    (by norm_num) n x

/-- The same Osgood constants hold for every regularization index. -/
theorem sequence_velocity_sub_le_osgood {ω : Plane → ℝ}
    (hω1 : MemLp ω 1 volume) (hωtop : MemLp ω ⊤ volume) {M A : ℝ}
    (hM : (eLpNorm ω 1 volume).toReal + (eLpNorm ω ⊤ volume).toReal ≤ M)
    (hA : 1 ≤ A) (n : ℕ) (x y : Plane) (hxy : ‖x - y‖ ≤ A) :
    ‖velocity (MollifierApproximation.mollifier n) ω x -
      velocity (MollifierApproximation.mollifier n) ω y‖ ≤
      ((28 * Real.pi + 8) * M) * Osgood.osgoodModulus A ‖x - y‖ := by
  simp_rw [velocity_eq_mollification (MollifierApproximation.contDiff_mollifier n)
    (MollifierApproximation.hasCompactSupport_mollifier n) hω1 hωtop]
  exact MollifierApproximation.osgood_modulus_velocity
    (v := fun _ => canonicalVelocity ω) (a := 0) (b := 1)
    (((continuous_canonicalVelocity_of_memLp_one_top hω1 hωtop).comp continuous_snd).continuousOn)
    (fun _ _ z w hzw => Osgood.canonicalVelocity_sub_le_osgood hω1 hωtop hM hA z w hzw)
    (by norm_num) n x y hxy

theorem norm_sequence_velocity_error_le {ω : Plane → ℝ}
    (hω1 : MemLp ω 1 volume) (hωtop : MemLp ω ⊤ volume) {M : ℝ}
    (hM : (eLpNorm ω 1 volume).toReal + (eLpNorm ω ⊤ volume).toReal ≤ M)
    (n : ℕ) (x : Plane) :
    ‖velocity (MollifierApproximation.mollifier n) ω x - canonicalVelocity ω x‖ ≤
      ((28 * Real.pi + 8) * M) * Osgood.osgoodModulus 1 (MollifierApproximation.radius n) := by
  have hM0 : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans hM
  rw [velocity_eq_mollification (MollifierApproximation.contDiff_mollifier n)
    (MollifierApproximation.hasCompactSupport_mollifier n) hω1 hωtop]
  exact MollifierApproximation.norm_velocity_sub_le (a := 0) (b := 1)
    (fun _ _ => (continuous_canonicalVelocity_of_memLp_one_top hω1 hωtop).aestronglyMeasurable)
    (by positivity : 0 ≤ (28 * Real.pi + 8) * M)
    (fun _ _ z w hzw => Osgood.canonicalVelocity_sub_le_osgood hω1 hωtop hM le_rfl z w hzw)
    (by norm_num) n x

/-- One index precedes all vorticities satisfying the same true finite norm
bound, as well as every spatial point. -/
theorem uniform_sequence_approximation (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ω : Plane → ℝ, MemLp ω 1 volume → MemLp ω ⊤ volume →
      (eLpNorm ω 1 volume).toReal + (eLpNorm ω ⊤ volume).toReal ≤ M → ∀ x : Plane,
      ‖velocity (MollifierApproximation.mollifier n) ω x - canonicalVelocity ω x‖ < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((MollifierApproximation.error_tendsto_zero ((28 * Real.pi + 8) * M)).eventually
      (gt_mem_nhds hε))
  exact ⟨N, fun n hn ω h1 hTop hM x => (norm_sequence_velocity_error_le h1 hTop hM n x).trans_lt
    (hN n hn)⟩

end EulerLean.Euler.RegularizedConvolution

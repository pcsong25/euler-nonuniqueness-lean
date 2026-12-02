import EulerLean.Euler.CanonicalLogLipschitz
import EulerLean.Euler.OsgoodUniqueness
import EulerLean.Euler.CanonicalTrajectory

/-!
# The actual singular kernel in measure-preserving label coordinates

The weighted label integral is genuinely integrable, and equals the canonical
velocity of the inverse-transported density at every spatial point. The
global speed and Osgood bounds therefore use the unchanged initial norms.
No nonlinear trajectory or self-consistency condition is assumed/proved.
-/

noncomputable section

namespace EulerLean.Euler.LagrangianKernel

open Set Filter MeasureTheory Function
open scoped ENNReal

def velocity (w₀ : Plane → ℝ) (F : Plane → Plane) (x : Plane) : Plane :=
  ∫ a : Plane, w₀ a • kernel (x - F a)

theorem integrable_and_eq_canonical {F G : Plane → Plane}
    (hInv : Flow.IsAEMeasurePreservingInverse F G)
    {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (x : Plane) :
    Integrable (fun a : Plane => w₀ a • kernel (x - F a)) volume ∧
      velocity w₀ F x = canonicalVelocity (w₀ ∘ G) x := by
  have hG := hInv.inverse_measurePreserving
  have hI := integrable_vorticity_smul_kernel_of_memLp_one_top
    (h1.comp_measurePreserving hG) (hTop.comp_measurePreserving hG) x
  have heq : (fun a : Plane => (w₀ ∘ G) (F a) • kernel (x - F a)) =ᵐ[volume]
      (fun a => w₀ a • kernel (x - F a)) := by
    filter_upwards [hInv.left_inverse_ae] with a ha
    simp only [Function.comp_apply, ha]
  refine ⟨(hInv.measurePreserving.integrable_comp_of_integrable hI).congr heq, ?_⟩
  apply (integral_congr_ae heq.symm).trans
  have hmap : AEStronglyMeasurable
      (fun y : Plane => (w₀ ∘ G) y • kernel (x - y)) (Measure.map F volume) := by
    simpa only [hInv.measurePreserving.map_eq] using hI.aestronglyMeasurable
  simpa only [hInv.measurePreserving.map_eq, canonicalVelocity] using
    (integral_map hInv.measurePreserving.measurable.aemeasurable hmap).symm

theorem transported_norm_bound {F G : Plane → Plane}
    (hInv : Flow.IsAEMeasurePreservingInverse F G)
    {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) {M : ℝ}
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ ⊤ volume).toReal ≤ M) :
    (eLpNorm (w₀ ∘ G) 1 volume).toReal +
      (eLpNorm (w₀ ∘ G) ⊤ volume).toReal ≤ M := by
  simpa only [eLpNorm_comp_measurePreserving h1.aestronglyMeasurable
    hInv.inverse_measurePreserving] using hM

theorem norm_velocity_le {F G : Plane → Plane}
    (hInv : Flow.IsAEMeasurePreservingInverse F G)
    {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) {M : ℝ}
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ ⊤ volume).toReal ≤ M) (x : Plane) :
    ‖velocity w₀ F x‖ ≤ (2 * Real.pi + 1) * M := by
  rw [(integrable_and_eq_canonical hInv h1 hTop x).2]
  exact norm_canonicalVelocity_le_uniform_one_top
    (h1.comp_measurePreserving hInv.inverse_measurePreserving)
    (hTop.comp_measurePreserving hInv.inverse_measurePreserving)
    (transported_norm_bound hInv h1 hM) x

theorem velocity_sub_le_osgood {F G : Plane → Plane}
    (hInv : Flow.IsAEMeasurePreservingInverse F G)
    {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) {M A : ℝ}
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ ⊤ volume).toReal ≤ M)
    (hA : 1 ≤ A) (x y : Plane) (hxy : ‖x - y‖ ≤ A) :
    ‖velocity w₀ F x - velocity w₀ F y‖ ≤
      ((28 * Real.pi + 8) * M) * Osgood.osgoodModulus A ‖x - y‖ := by
  rw [(integrable_and_eq_canonical hInv h1 hTop x).2,
    (integrable_and_eq_canonical hInv h1 hTop y).2]
  exact Osgood.canonicalVelocity_sub_le_osgood
    (h1.comp_measurePreserving hInv.inverse_measurePreserving)
    (hTop.comp_measurePreserving hInv.inverse_measurePreserving)
    (transported_norm_bound hInv h1 hM) hA x y hxy

end EulerLean.Euler.LagrangianKernel

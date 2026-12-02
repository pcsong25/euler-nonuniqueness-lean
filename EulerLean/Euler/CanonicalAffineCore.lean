import EulerLean.Euler.SpatialLpScaling
import EulerLean.Euler.MovingAffineFlow

/-!
# The actual canonical velocity in a translated physical core

The normalized density is literally eta²*omega(c+eta*y). Translation is
proved by genuine Lebesgue measure preservation, with the original and
translated singular kernel integrability established BEFORE the equality.
The already audited two-dimensional spatial scaling then gives exactly
canonical(core omega)(y)=eta*canonical(omega)(c+eta*y).

The actual one/three memberships imply all needed integrability. No
compact support, neutral circulation, global velocity L2, transport,
flow or PDE is an input. This is the physical self-velocity identity
needed in the actual moving affine flow jet, with original K unchanged.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalAffineCore
open Set Filter MeasureTheory
open scoped ENNReal

def density (η : ℝ) (c : Plane) (ω : Plane → ℝ) : Plane → ℝ :=
  CanonicalSpatialRescaling.density η 1 (fun y ↦ ω (c+y))

lemma density_apply (η : ℝ) (c : Plane) (ω : Plane → ℝ) (y : Plane) :
    density η c ω y=η^2*ω (MovingAffineFlow.physical η c y) := by
  simp only [density,CanonicalSpatialRescaling.density,div_one,MovingAffineFlow.physical]

theorem canonical_translation {ω : Plane → ℝ} (h1 : MemLp ω 1 volume)
    (h3 : MemLp ω 3 volume) (c x : Plane) :
    Integrable (fun y ↦ ω (c+y) • kernel (x-y)) volume ∧
      canonicalVelocity (fun y ↦ ω (c+y)) x=canonicalVelocity ω (c+x) := by
  let F : Plane → Plane := fun y ↦ ω y • kernel (c+x-y)
  have hF : Integrable F volume := integrable_vorticity_smul_kernel h1 h3 (c+x)
  have hmp := measurePreserving_add_left (volume : Measure Plane) c
  have he (y : Plane) : F (c+y)=ω (c+y) • kernel (x-y) := by
    dsimp only [F]
    congr 2
    ring
  refine ⟨(hmp.integrable_comp_of_integrable hF).congr (Eventually.of_forall he),?_⟩
  change (∫y,ω (c+y) • kernel (x-y))=∫y,F y
  rw [←hmp.integral_comp (Homeomorph.addLeft c).toMeasurableEquiv.measurableEmbedding F]
  exact integral_congr_ae (Eventually.of_forall (fun y ↦ (he y).symm))

theorem memLp_density {η : ℝ} (hη : 0<η) (c : Plane) {ω : Plane → ℝ} {p : ℝ≥0∞}
    (hω : MemLp ω p volume) : MemLp (density η c ω) p volume := by
  have hm := hω.comp_measurePreserving (measurePreserving_add_left (volume : Measure Plane) c)
  exact SpatialLpScaling.memLp_density hη 1 hm

theorem canonical_density {η : ℝ} (hη : 0<η) (c : Plane) {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (h3 : MemLp ω 3 volume) (x : Plane) :
    Integrable (fun y ↦ density η c ω y • kernel (x-y)) volume ∧
      canonicalVelocity (density η c ω) x=η • canonicalVelocity ω (MovingAffineFlow.physical η c x) := by
  have hmp := measurePreserving_add_left (volume : Measure Plane) c
  have hm1 := h1.comp_measurePreserving hmp
  have hm3 := h3.comp_measurePreserving hmp
  have hh := CanonicalSpatialRescaling.canonicalVelocity_probability_density hη hm1 hm3 x
  have htr := (canonical_translation h1 h3 c (η • x)).2
  exact ⟨hh.1,hh.2.trans (congrArg (fun z : Plane ↦ η • z) htr)⟩

end EulerLean.Euler.CanonicalAffineCore

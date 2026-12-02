import EulerLean.Euler.CanonicalVelocity
import EulerLean.Vortex.PointVortex
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Actual spatial canonical normalization underlying source (3.11)

Source: PDF page 23, equation (3.11). A probability COMPONENT density
has factor d², represented below by density d 1. Normalized TOTAL
vorticity has factor d²/Gamma, and the physical velocity factor is
d/Gamma. Circulations remain separate from component probabilities.
The Lebesgue Jacobian is genuinely two-dimensional. Absolute
integrability precedes the asserted convolution identities.
No time normalization, restarted flow or Euler PDE rescaling is inferred
from this spatial identity.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalSpatialRescaling

open MeasureTheory

def density (d Γ : ℝ) (ω : Plane → ℝ) (x : Plane) : ℝ :=
  (d ^ 2 / Γ) * ω (d • x)

theorem integrable_density {d : ℝ} (hd : 0 < d) (Γ : ℝ)
    {ω : Plane → ℝ} (hω : Integrable ω volume) :
    Integrable (density d Γ ω) volume :=
  (hω.comp_smul hd.ne').const_mul _

theorem integral_density {d : ℝ} (hd : 0 < d) (Γ : ℝ)
    {ω : Plane → ℝ} (hω : Integrable ω volume) :
    Integrable (density d Γ ω) volume ∧
      (∫ y : Plane, density d Γ ω y) = Γ⁻¹ * ∫ x : Plane, ω x := by
  refine ⟨integrable_density hd Γ hω, ?_⟩
  unfold density
  rw [integral_const_mul]
  have hc := (volume : Measure Plane).integral_comp_smul_of_nonneg ω d (hR := hd.le)
  rw [Complex.finrank_real_complex, smul_eq_mul] at hc
  rw [hc]
  field_simp

theorem integral_density_eq_one {d Γ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    {ω : Plane → ℝ} (hω : Integrable ω volume) (hmass : (∫ x : Plane, ω x) = Γ) :
    (∫ y : Plane, density d Γ ω y) = 1 := by
  rw [(integral_density hd Γ hω).2, hmass, inv_mul_cancel₀ hΓ.ne']

theorem integrand_eq {d : ℝ} (hd : 0 < d) (Γ : ℝ)
    (ω : Plane → ℝ) (x y : Plane) :
    density d Γ ω y • kernel (x - y) =
      (d ^ 3 / Γ) • (ω (d • y) • kernel (d • x - d • y)) := by
  have hk : d • kernel (d • x - d • y) = kernel (x - y) := by
    rw [← smul_sub]
    have h := Vortex.kernel_real_dilation d (x - y)
    rw [← Complex.real_smul] at h
    rw [h, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  rw [← hk, smul_smul, smul_smul]
  congr 1
  unfold density
  ring

theorem integrable_integrand {d : ℝ} (hd : 0 < d) (Γ : ℝ)
    {ω : Plane → ℝ} (h1 : MemLp ω 1 volume) (h3 : MemLp ω 3 volume) (x : Plane) :
    Integrable (fun y : Plane => density d Γ ω y • kernel (x - y)) volume := by
  have hi := (integrable_vorticity_smul_kernel h1 h3 (d • x)).comp_smul hd.ne'
  apply (hi.smul (d ^ 3 / Γ)).congr
  exact Filter.Eventually.of_forall fun y => (integrand_eq hd Γ ω x y).symm

theorem canonicalVelocity_density {d : ℝ} (hd : 0 < d) (Γ : ℝ)
    {ω : Plane → ℝ} (h1 : MemLp ω 1 volume) (h3 : MemLp ω 3 volume) (x : Plane) :
    Integrable (fun y : Plane => density d Γ ω y • kernel (x - y)) volume ∧
      canonicalVelocity (density d Γ ω) x = (d / Γ) • canonicalVelocity ω (d • x) := by
  refine ⟨integrable_integrand hd Γ h1 h3 x, ?_⟩
  unfold canonicalVelocity
  simp_rw [integrand_eq hd Γ ω x]
  rw [integral_smul]
  have hc := (volume : Measure Plane).integral_comp_smul_of_nonneg
    (fun z : Plane => ω z • kernel (d • x - z)) d (hR := hd.le)
  rw [Complex.finrank_real_complex] at hc
  rw [hc, smul_smul]
  congr 1
  field_simp

theorem canonicalVelocity_probability_density {d : ℝ} (hd : 0 < d)
    {μ : Plane → ℝ} (h1 : MemLp μ 1 volume) (h3 : MemLp μ 3 volume) (x : Plane) :
    Integrable (fun y : Plane => density d 1 μ y • kernel (x - y)) volume ∧
      canonicalVelocity (density d 1 μ) x = d • canonicalVelocity μ (d • x) := by
  simpa only [div_one] using canonicalVelocity_density hd 1 h1 h3 x

/-- The physical circulation Gamma cancels the velocity time-scale
factor. The component probability density itself is NOT divided by Gamma. -/
theorem unit_circulation_velocity {d Γ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    {μ : Plane → ℝ} (h1 : MemLp μ 1 volume) (h3 : MemLp μ 3 volume) (x : Plane) :
    (d / Γ) • (Γ • canonicalVelocity μ (d • x)) =
      canonicalVelocity (density d 1 μ) x := by
  rw [(canonicalVelocity_probability_density hd h1 h3 x).2, smul_smul,
    div_mul_cancel₀ _ hΓ.ne']

end EulerLean.Euler.CanonicalSpatialRescaling

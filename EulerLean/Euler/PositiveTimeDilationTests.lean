import EulerLean.Euler.WeakIntegrability
import EulerLean.Foundation.Plane
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Euler test functions under positive time dilation

For the global bounded solution in Lemma 6.2 (p. 64), compare finite
windows on the unit interval. If the new velocity is `a • u (a*t)`,
then the new pressure is `a² * P (a*t)`. Pushing a compact interior
test into the original window gives the two pointwise identities below.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.PositiveTimeDilationTests
open Set MeasureTheory WeakEquation

def timeMap (a : ℝ) : (ℝ × Plane) →L[ℝ] (ℝ × Plane) :=
  (a • ContinuousLinearMap.fst ℝ ℝ Plane).prod (ContinuousLinearMap.snd ℝ ℝ Plane)

theorem timeMap_apply (a : ℝ) (z : ℝ × Plane) : timeMap a z = (a * z.1, z.2) := rfl

def pushTest {F : Type*} (a : ℝ) (φ : ℝ × Plane → F) (z : ℝ × Plane) : F :=
  φ (timeMap a⁻¹ z)

def homeomorph {a : ℝ} (ha : 0 < a) : (ℝ × Plane) ≃ₜ (ℝ × Plane) :=
  (Homeomorph.mulLeft₀ a ha.ne').prodCongr (Homeomorph.refl Plane)

theorem support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ}
    (ha : 0 < a) {φ : ℝ × Plane → F} (hφ : IsInteriorTest φ) :
    tsupport (pushTest a φ) ⊆ Ioo (0 : ℝ) a ×ˢ (univ : Set Plane) := by
  intro z hz
  have hpre : (a⁻¹ * z.1, z.2) ∈ tsupport φ := by
    change z ∈ tsupport (φ ∘ homeomorph (inv_pos.mpr ha)) at hz
    rw [tsupport_comp_eq_preimage] at hz
    exact hz
  have htime := (hφ.support_subset hpre).1
  change 0 < a⁻¹ * z.1 ∧ a⁻¹ * z.1 < 1 at htime
  refine ⟨⟨(mul_pos_iff_of_pos_left (inv_pos.mpr ha)).mp htime.1, ?_⟩, mem_univ _⟩
  simpa only [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, mul_one] using
    (mul_lt_mul_of_pos_left htime.2 ha)

theorem interior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) {φ : ℝ × Plane → F} (hφ : IsInteriorTest φ) :
    IsInteriorTest (pushTest a φ) :=
  ⟨hφ.smooth.comp (timeMap a⁻¹).contDiff,
    hφ.compactSupport.comp_homeomorph (homeomorph (inv_pos.mpr ha)),
    fun _ hz => ⟨⟨(support ha hφ hz).1.1, (support ha hφ hz).1.2.trans_le ha₁⟩, mem_univ _⟩⟩

theorem derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ}
    (ha : 0 < a) {φ : ℝ × Plane → F} (hφ : IsInteriorTest φ) (z v : ℝ × Plane) :
    fderiv ℝ (pushTest a φ) (timeMap a z) v = fderiv ℝ φ z (timeMap a⁻¹ v) := by
  have he : timeMap a⁻¹ (timeMap a z) = z := by
    rcases z with ⟨t, x⟩
    simp only [timeMap_apply, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  change fderiv ℝ (φ ∘ (timeMap a⁻¹)) (timeMap a z) v = _
  rw [fderiv_comp _ (hφ.smooth.differentiable (by simp) _) (timeMap a⁻¹).differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, he]

theorem momentum {a : ℝ} (ha : 0 < a) (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ)
    {φ : ℝ × Plane → Plane} (hφ : IsInteriorTest φ) (z : ℝ × Plane) :
    momentumDensity (fun t x => a • u (a * t) x) (fun t x => a ^ 2 * P (a * t) x) φ z =
      a ^ 2 * momentumDensity u P (pushTest a φ) (timeMap a z) := by
  have hd := derivative ha hφ z
  change ∀ v, fderiv ℝ (pushTest a φ) (a * z.1, z.2) v = fderiv ℝ φ z (timeMap a⁻¹ v) at hd
  have ht : timeMap a⁻¹ (1, 0) = a⁻¹ • ((1, 0) : ℝ × Plane) := by
    simp [timeMap_apply, Prod.smul_mk]
  have hs (x : Plane) : timeMap a⁻¹ (0, x) = (0, x) := by simp [timeMap_apply]
  have hv : (0, a • u (a * z.1) z.2) = a • ((0, u (a * z.1) z.2) : ℝ × Plane) := by
    simp [Prod.smul_mk]
  simp only [momentumDensity, timeTestDerivative, spatialTestDerivative, spatialTestDivergence,
    timeMap_apply, hd, ht, hs, hv, map_smul, real_inner_smul_left, real_inner_smul_right]
  field_simp

theorem divergence {a : ℝ} (ha : 0 < a) (u : ℝ → Plane → Plane)
    {ψ : ℝ × Plane → ℝ} (hψ : IsInteriorTest ψ) (z : ℝ × Plane) :
    divergenceDensity (fun t x => a • u (a * t) x) ψ z =
      a * divergenceDensity u (pushTest a ψ) (timeMap a z) := by
  have hv : (0, a • u (a * z.1) z.2) = a • ((0, u (a * z.1) z.2) : ℝ × Plane) := by
    simp [Prod.smul_mk]
  change fderiv ℝ ψ z (0, a • u (a * z.1) z.2) =
    a * fderiv ℝ (pushTest a ψ) (timeMap a z) (0, u (a * z.1) z.2)
  rw [derivative ha hψ, hv, map_smul]
  simp [timeMap_apply]

end EulerLean.Euler.PositiveTimeDilationTests

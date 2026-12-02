import EulerLean.Euler.WeakEquation
import EulerLean.Foundation.Plane
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Genuine compact time/space tensor tests and their derivatives

Both compact support and interior time support follow from the actual
factors. Time and spatial derivatives follow from genuine chain rules and
uniqueness of derivatives; no derivative of a tensor test is assigned.
-/

noncomputable section

namespace EulerLean.Euler.InteriorTensorTests

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tensor (h : ℝ → ℝ) (f : Plane → E) (p : ℝ × Plane) : E := h p.1 • f p.2

theorem contDiff_tensor {h : ℝ → ℝ} {f : Plane → E} {n : ℕ∞}
    (hh : ContDiff ℝ n h) (hf : ContDiff ℝ n f) : ContDiff ℝ n (tensor h f) :=
  (hh.comp contDiff_fst).smul (hf.comp contDiff_snd)

theorem tsupport_tensor_subset (h : ℝ → ℝ) (f : Plane → E) :
    tsupport (tensor h f) ⊆ tsupport h ×ˢ tsupport f := by
  apply closure_minimal _ ((isClosed_tsupport h).prod (isClosed_tsupport f))
  intro p hp
  have hh : h p.1 ≠ 0 := fun hz => hp (by simp only [tensor, hz, zero_smul])
  have hf : f p.2 ≠ 0 := fun hz => hp (by simp only [tensor, hz, smul_zero])
  exact ⟨subset_tsupport h hh, subset_tsupport f hf⟩

theorem hasCompactSupport_tensor {h : ℝ → ℝ} {f : Plane → E}
    (hh : HasCompactSupport h) (hf : HasCompactSupport f) : HasCompactSupport (tensor h f) :=
  (hh.prod hf).of_isClosed_subset (isClosed_tsupport _) (tsupport_tensor_subset h f)

theorem isInteriorTest_tensor {h : ℝ → ℝ} {f : Plane → E}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h)
    (hs : tsupport h ⊆ Ioo (0 : ℝ) 1)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    WeakEquation.IsInteriorTest (tensor h f) := by
  refine ⟨contDiff_tensor hh hf, hasCompactSupport_tensor hc hfc, ?_⟩
  intro p hp
  exact ⟨hs ((tsupport_tensor_subset h f hp).1), mem_univ _⟩

theorem time_derivative_tensor {h : ℝ → ℝ} {f : Plane → E}
    (hh : ContDiff ℝ 1 h) (hf : ContDiff ℝ 1 f) (p : ℝ × Plane) :
    fderiv ℝ (tensor h f) p (1, 0) = deriv h p.1 • f p.2 := by
  have hfull : HasFDerivAt (tensor h f) (fderiv ℝ (tensor h f) p) p :=
    ((contDiff_tensor hh hf).differentiable (by simp) p).hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ => tensor h f (s, p.2))
      (fderiv ℝ (tensor h f) p (1, 0)) p.1 :=
    hfull.comp_hasDerivAt_of_eq p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) (by cases p; rfl)
  have hfactor : HasDerivAt (fun s : ℝ => tensor h f (s, p.2))
      (deriv h p.1 • f p.2) p.1 :=
    ((hh.differentiable (by simp) p.1).hasDerivAt).smul_const (f p.2)
  exact hd.unique hfactor

theorem spatial_derivative_tensor {h : ℝ → ℝ} {f : Plane → E}
    (hh : ContDiff ℝ 1 h) (hf : ContDiff ℝ 1 f) (p : ℝ × Plane) (v : Plane) :
    fderiv ℝ (tensor h f) p (0, v) = h p.1 • fderiv ℝ f p.2 v := by
  rcases p with ⟨t, x⟩
  have hfull : HasFDerivAt (tensor h f) (fderiv ℝ (tensor h f) (t, x)) (t, x) :=
    ((contDiff_tensor hh hf).differentiable (by simp) (t, x)).hasFDerivAt
  have hd : HasFDerivAt (fun z : Plane => tensor h f (t, z))
      ((fderiv ℝ (tensor h f) (t, x)).comp
        ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane))) x :=
    hfull.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have hfactor : HasFDerivAt (fun z : Plane => tensor h f (t, z))
      (h t • fderiv ℝ f x) x :=
    ((hf.differentiable (by simp) x).hasFDerivAt).const_smul (h t)
  exact congrArg (fun L : Plane →L[ℝ] E => L v) (hd.unique hfactor)

/-- An actual real linear coordinate of a test at one spatial point. -/
def timeProfile (φ : ℝ × Plane → E) (l : E →L[ℝ] ℝ) (x : Plane) (t : ℝ) : ℝ :=
  l (φ (t, x))

theorem contDiff_timeProfile {φ : ℝ × Plane → E} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (l : E →L[ℝ] ℝ) (x : Plane) : ContDiff ℝ (⊤ : ℕ∞) (timeProfile φ l x) :=
  l.contDiff.comp (hφ.comp (contDiff_id.prodMk contDiff_const))

theorem tsupport_timeProfile_subset {φ : ℝ × Plane → E} (hc : HasCompactSupport φ)
    (l : E →L[ℝ] ℝ) (x : Plane) : tsupport (timeProfile φ l x) ⊆ Prod.fst '' tsupport φ := by
  apply closure_minimal _ (hc.image continuous_fst).isClosed
  intro t ht
  have hne : φ (t, x) ≠ 0 := fun hz => ht (by simp only [timeProfile, hz, map_zero])
  exact ⟨(t, x), subset_tsupport φ hne, rfl⟩

theorem hasCompactSupport_timeProfile {φ : ℝ × Plane → E} (hc : HasCompactSupport φ)
    (l : E →L[ℝ] ℝ) (x : Plane) : HasCompactSupport (timeProfile φ l x) :=
  (hc.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_timeProfile_subset hc l x)

/-- Every spatial coordinate of an interior vector test is an actual
compact smooth time test, with support strictly inside the physical interval. -/
theorem interior_timeProfile {φ : ℝ × Plane → E} (hφ : WeakEquation.IsInteriorTest φ)
    (l : E →L[ℝ] ℝ) (x : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (timeProfile φ l x) ∧ HasCompactSupport (timeProfile φ l x) ∧
      tsupport (timeProfile φ l x) ⊆ Ioo (0 : ℝ) 1 := by
  refine ⟨contDiff_timeProfile hφ.smooth l x, hasCompactSupport_timeProfile hφ.compactSupport l x, ?_⟩
  intro t ht
  obtain ⟨p, hp, hpt⟩ := tsupport_timeProfile_subset hφ.compactSupport l x ht
  exact hpt ▸ (hφ.support_subset hp).1

theorem deriv_timeProfile {φ : ℝ × Plane → E} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (l : E →L[ℝ] ℝ) (t : ℝ) (x : Plane) :
    deriv (timeProfile φ l x) t = l (fderiv ℝ φ (t, x) (1, 0)) := by
  have hd : HasDerivAt (fun s : ℝ => φ (s, x)) (fderiv ℝ φ (t, x) (1, 0)) t :=
    ((hφ.differentiable (by simp) (t, x)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  exact (l.hasFDerivAt.comp_hasDerivAt t hd).deriv

end EulerLean.Euler.InteriorTensorTests

import EulerLean.Vortex.SaddleCoordinates
import Mathlib.Analysis.Calculus.MeanValue

/-! The literal internal A/U/V row used for coarse components in source48,52.
This static bound supplies no transported field, phase, jet or stage coverage. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceCoarseShapeRate
open Set

def central (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, coordinateRate p*p.2.1, -coordinateRate p*p.2.2)

theorem exists_bound : ∃ C : ℝ, 1 ≤ C ∧
    ∀ p ∈ smallSaddleBox, ∀ q ∈ smallSaddleBox,
      ‖central p-central q‖ ≤ C*‖p-q‖ := by
  have hSmooth (p : ℝ × ℝ × ℝ) (hp : p ∈ smallSaddleBox) :
      ContDiffAt ℝ (⊤ : ℕ∞) central p := by
    have hRate := (coordinateRate_smallChart_smooth_pos p.1 p.2.1 p.2.2
      (abs_le.mpr ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩)
      (abs_le.mpr ⟨by linarith [hp.2.1.1],hp.2.1.2⟩)
      (abs_le.mpr ⟨by linarith [hp.2.2.1],hp.2.2.2⟩)).1
    unfold central
    fun_prop
  have hCont : ContinuousOn (fderiv ℝ central) smallSaddleBox := by
    intro p hp
    exact ((hSmooth p hp).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := isCompact_smallSaddleBox.exists_bound_of_continuousOn hCont
  let C := max D 1
  have hOne : 1 ≤ C := le_max_right _ _
  refine ⟨C,hOne,?_⟩
  intro p hp q hq
  have hConv : Convex ℝ smallSaddleBox :=
    (convex_Icc (𝕜:=ℝ) _ _).prod
      ((convex_Icc (𝕜:=ℝ) _ _).prod (convex_Icc (𝕜:=ℝ) _ _))
  exact hConv.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hSmooth x hx).differentiableAt (by simp))
    (fun x hx => (hD x hx).trans (le_max_left D 1)) hq hp

end EulerLean.Vortex.SourceCoarseShapeRate

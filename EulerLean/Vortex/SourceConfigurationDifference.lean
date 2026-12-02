import EulerLean.Vortex.FullChartSmooth
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform actual centered-configuration comparison

Source printed46--48: the genuine inverse chart is Lipschitz on the whole
small shape/offset box, with ALL real common-phase lifts. The convex segment
is taken in parameter space, with no local phase-window assumption.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceConfigurationDifference
open Set FullChartSmooth Reconstruction

theorem exists_bound : ∃ Cy : ℝ, 1 ≤ Cy ∧ ∀ p q : Parameters,
    p.1 ∈ smallSaddleBox → q.1 ∈ smallSaddleBox →
    ‖p.2.2‖ ≤ 1/16 → ‖q.2.2‖ ≤ 1/16 →
    ‖inverseConfiguration p-inverseConfiguration q‖ ≤ Cy*‖p-q‖ := by
  obtain ⟨C,hC,hBound⟩ := exists_inverseConfiguration_uniform_derivative_bound
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro p q hp hq hpξ hqξ
  let S : Set Parameters := smallSaddleBox ×ˢ
    ((Set.univ : Set ℝ) ×ˢ Metric.closedBall (0:Plane) (1/16))
  have hS : Convex ℝ S :=
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).prod
      (convex_univ.prod (convex_closedBall _ _))
  have hpS : p∈S := ⟨hp,mem_univ _,by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hpξ⟩
  have hqS : q∈S := ⟨hq,mem_univ _,by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hqξ⟩
  have hξ (a:Parameters) (ha:a∈S) : ‖a.2.2‖≤1/16 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using ha.2.2
  have hDom (a:Parameters) (ha:a∈S) : a∈domain :=
    ⟨smallSaddleBox_subset_inverseSaddleDomain ha.1,mem_univ _⟩
  have hD (a:Parameters) (ha:a∈S) : DifferentiableAt ℝ inverseConfiguration a :=
    (contDiffAt_inverseConfiguration a (hDom a ha)).differentiableAt (by simp)
  have hN (a:Parameters) (ha:a∈S) : ‖fderiv ℝ inverseConfiguration a‖≤max C 1 :=
    ((le_add_of_nonneg_right
      (norm_nonneg (fderiv ℝ (fderiv ℝ inverseConfiguration) a))).trans
        (hBound a ha.1 (hξ a ha))).trans (le_max_left _ _)
  exact hS.norm_image_sub_le_of_norm_fderiv_le hD hN hqS hpS

end EulerLean.Vortex.SourceConfigurationDifference

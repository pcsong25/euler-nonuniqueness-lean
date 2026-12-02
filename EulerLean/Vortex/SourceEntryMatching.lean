import EulerLean.Vortex.FullChartSmooth
import EulerLean.Vortex.SourceArcCenteredReference

/-!
# Uniform entry matching for the SAME original isolated arc

Source PDF pp.59--60, the last inverse-chart step of Lemma 5.7.
The actual positive-root reconstruction is Lipschitz on the exact convex
source box with ONE bound before all entry coordinates and orientations.
The discrepancy retains the maximum of the action, unstable, stable and
midpoint-offset errors. No coordinate dynamics or crossing is assumed or
concluded by this static estimate.

An exact orientation-shift identity ties the reference to the SAME supplied
original orbit through its actual initial state. The common rotation is
fixed by the two given orientations; no different orbit, dynamic phase,
matched-entry estimate, quiet-coordinate bound or positive crossing is
selected. The actual Lemma 5.7 crossing and quiet-U estimates remain
separate producers; this module only converts their coordinate conclusion
into the full labeled centered-configuration discrepancy.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceEntryMatching
open Set FullChartSmooth Reconstruction CenteredGeometry ConfigurationField

theorem reference_at_zero {u : ℝ → VortexState} {hStar θref θ : ℝ}
    (hu0 : u 0 = fromSaddle 1 hStar 0 θref) :
    SourceArcCenteredReference.reference (Circle.exp (θ - θref)) u 0 =
      configuration 1 hStar 0 θ 0 := by
  have hrot := fromSaddle_orientation_shift 1 hStar 0 θref (θ - θref)
  rw [show θref + (θ - θref) = θ by ring] at hrot
  have hRotation (z : Plane) : rotation (Circle.exp (θ-θref)) z = phase (θ-θref)*z := by
    rw [rotation_apply]
    have hphase : (Circle.exp (θ-θref) : ℂ) = phase (θ-θref) := by
      simp only [Circle.coe_exp,phase,mul_comm]
    rw [hphase]
  unfold SourceArcCenteredReference.reference
  rw [hu0]
  change RotationNormalization.rotateConfiguration (Circle.exp (θ-θref))
    (centralState (fromSaddle 1 hStar 0 θref).1 (fromSaddle 1 hStar 0 θref).2) =
      centralState (fromSaddle 1 hStar 0 θ).1 (fromSaddle 1 hStar 0 θ).2
  rw [hrot]
  funext i
  fin_cases i
  · change rotation (Circle.exp (θ-θref)) (centralState _ _ 0)=centralState _ _ 0
    rw [centralState_zero,centralState_zero,hRotation]
  · change rotation (Circle.exp (θ-θref)) (centralState _ _ 1)=centralState _ _ 1
    rw [centralState_one,centralState_one,map_neg,hRotation]
  · change rotation (Circle.exp (θ-θref)) (centralState _ _ 2)=centralState _ _ 2
    rw [centralState_two,centralState_two,hRotation]
  · change rotation (Circle.exp (θ-θref)) (centralState _ _ 3)=centralState _ _ 3
    rw [centralState_three,centralState_three,map_neg,hRotation]

theorem exists_distance_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ A U V hStar θ : ℝ, ∀ ξ : Plane,
      (A,U,V) ∈ smallSaddleBox → |hStar| ≤ 1/16 → ‖ξ‖ ≤ 1/16 →
      ‖configuration A U V θ ξ - configuration 1 hStar 0 θ 0‖ ≤
        C * max (max |A-1| (max |U-hStar| |V|)) ‖ξ‖ := by
  obtain ⟨C,hCpos,hC⟩ := exists_inverseConfiguration_uniform_derivative_bound
  refine ⟨C,hCpos,?_⟩
  intro A U V hStar θ ξ hBox hStarBound hξ
  let S : Set Parameters := smallSaddleBox ×ˢ
    ({θ} ×ˢ Metric.closedBall (0 : Plane) (1/16))
  have hS : Convex ℝ S :=
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).prod
      ((convex_singleton θ).prod (convex_closedBall _ _))
  have hp : ((A,U,V),(θ,ξ)) ∈ S :=
    ⟨hBox,by simp,by simpa only [Metric.mem_closedBall,dist_zero_right] using hξ⟩
  have hp0 : ((1,hStar,0),(θ,(0 : Plane))) ∈ S := by
    refine ⟨⟨by norm_num,?_,by norm_num⟩,by simp,by norm_num⟩
    constructor <;> linarith only [(abs_le.mp hStarBound).1,(abs_le.mp hStarBound).2]
  have hd (p : Parameters) (hpS : p ∈ S) : DifferentiableAt ℝ inverseConfiguration p :=
    (contDiffAt_inverseConfiguration p
      ⟨smallSaddleBox_subset_inverseSaddleDomain hpS.1,mem_univ _⟩).differentiableAt (by simp)
  have hbound (p : Parameters) (hpS : p ∈ S) : ‖fderiv ℝ inverseConfiguration p‖ ≤ C := by
    have hh := hC p hpS.1
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hpS.2.2)
    have hh' : ‖fderiv ℝ inverseConfiguration p‖ +
        ‖fderiv ℝ (fderiv ℝ inverseConfiguration) p‖ ≤ C := by
      convert! hh using 1
    linarith only [hh',norm_nonneg (fderiv ℝ (fderiv ℝ inverseConfiguration) p)]
  have hdist := hS.norm_image_sub_le_of_norm_fderiv_le hd hbound hp0 hp
  have hparam : ‖((A,U,V),(θ,ξ))-((1,hStar,0),(θ,(0 : Plane)))‖ =
      max (max |A-1| (max |U-hStar| |V|)) ‖ξ‖ := by
    simp only [Prod.mk_sub_mk,sub_self,sub_zero,Prod.norm_def,Real.norm_eq_abs,
      norm_zero,max_eq_right (norm_nonneg ξ)]
  simpa only [inverseConfiguration,hparam] using hdist

theorem exists_matched_distance_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ A U V hStar θ θref : ℝ, ∀ ξ : Plane,
      (A,U,V) ∈ smallSaddleBox → |hStar| ≤ 1/16 → ‖ξ‖ ≤ 1/16 →
      ∀ u : ℝ → VortexState, u 0 = fromSaddle 1 hStar 0 θref →
      ‖configuration A U V θ ξ -
        SourceArcCenteredReference.reference (Circle.exp (θ-θref)) u 0‖ ≤
          C * max (max |A-1| (max |U-hStar| |V|)) ‖ξ‖ := by
  obtain ⟨C,hCpos,hC⟩ := exists_distance_bound
  refine ⟨C,hCpos,?_⟩
  intro A U V hStar θ θref ξ hBox hStarBound hξ u hu0
  rw [reference_at_zero hu0]
  exact hC A U V hStar θ ξ hBox hStarBound hξ

end EulerLean.Vortex.SourceEntryMatching

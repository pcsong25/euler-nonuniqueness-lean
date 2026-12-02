import EulerLean.Vortex.OffsetErrors

/-!
# The internal rigid-rotation defect on the actual source chart

Source PDF p.34, (4.8). The full signed four-point field is centered by
its actual arithmetic mean. Its rigid angular velocity is MINUS the
inverse of the actual positive-half-axis minus negative-half-axis action.
The midpoint offset need not vanish, and the mean position is unrestricted.

The reference has the SAME action and phase as the queried state. Its
residual is proved exactly zero; genuine endpoint kernel separation and
the already proved uniform inverse-chart derivative bound then control
the difference. No rigid-defect bound, zero impulse, phase choice, point
ODE, centroid jet or PDE budget is an input. This is finite point-field
algebra, not the full transported source estimate (4.8).
-/

noncomputable section
namespace EulerLean.Vortex.SourceRigidResidual
open ConfigurationField CenteredGeometry FullChartSmooth Set

/-- The central reference rotates with the source's negative angular sign. -/
theorem central_rotation {z w : Plane} (hA : 0 < Intrinsic.A z w)
    (hB : Intrinsic.B z w=0) (hR : Intrinsic.R z w=Intrinsic.A z w) :
    positiveVelocity z w=(-1/Intrinsic.A z w) • perp z ∧
      negativeVelocity z w=(-1/Intrinsic.A z w) • perp w := by
  have hprod : 4*Complex.normSq z*Complex.normSq w=(Complex.normSq z-Complex.normSq w)^2 := by
    rw [←Intrinsic.R_sq,hR]
    rfl
  have hz : 0<Complex.normSq z := by
    by_contra hn
    have heq : Complex.normSq z=0 := by linarith [Complex.normSq_nonneg z]
    rw [heq] at hprod
    have hAsq := sq_pos_of_pos hA
    change 0<(Complex.normSq z-Complex.normSq w)^2 at hAsq
    rw [heq] at hAsq
    nlinarith
  have hw : 0<Complex.normSq w := by
    by_contra hn
    have heq : Complex.normSq w=0 := by linarith [Complex.normSq_nonneg w]
    rw [heq] at hprod
    have hAsq := sq_pos_of_pos hA
    change 0<(Complex.normSq z-Complex.normSq w)^2 at hAsq
    nlinarith
  have hS : 0<Complex.normSq z+Complex.normSq w := add_pos hz hw
  have ha0 : Complex.normSq z-Complex.normSq w≠0 := ne_of_gt hA
  have hc0 : (1/2:ℝ)*(Complex.normSq z)⁻¹-2*(Complex.normSq z+Complex.normSq w)⁻¹=
      -1/Intrinsic.A z w := by
    unfold Intrinsic.A
    field_simp [ne_of_gt hz,ne_of_gt hS,ha0]
    nlinarith
  have hc1 : -(1/2:ℝ)*(Complex.normSq w)⁻¹+2*(Complex.normSq z+Complex.normSq w)⁻¹=
      -1/Intrinsic.A z w := by
    unfold Intrinsic.A
    field_simp [ne_of_gt hw,ne_of_gt hS,ha0]
    nlinarith
  have hKz : kernel (2*z)=(1/2:ℝ) • kernel z := by
    simpa using kernel_real_dilation 2 z
  have hKw : kernel (2*w)=(1/2:ℝ) • kernel w := by
    simpa using kernel_real_dilation 2 w
  constructor
  · rw [←hc0]
    unfold positiveVelocity
    rw [hKz]
    simp only [kernel,Intrinsic.normSq_sub_eq_S_sub_B,Intrinsic.normSq_add_eq_S_add_B,hB,
      sub_zero,add_zero,Intrinsic.S,perp,Complex.real_smul,Complex.ofReal_mul,
      Complex.ofReal_sub,Complex.ofReal_ofNat]
    ring
  · rw [←hc1]
    unfold negativeVelocity
    rw [hKw,show w-z=-(z-w) by abel,show w+z=z+w by abel]
    simp only [kernel,Complex.normSq_neg,Intrinsic.normSq_sub_eq_S_sub_B,
      Intrinsic.normSq_add_eq_S_add_B,hB,sub_zero,add_zero,Intrinsic.S,
      perp,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    ring

/-- The actual arithmetic mean of the four labeled vectors. -/
def mean (y : Configuration) : Plane := centroid (y 0) (y 1) (y 2) (y 3)

/-- Internal point velocity minus its true mean and source rigid rotation. -/
def residual (A : ℝ) (y : Configuration) (i : Fin 4) : Plane :=
  field y i-mean (field y)-(-1/A) • perp (y i-mean y)

/-- Exact vanishing for EVERY positive action and EVERY real common phase. -/
theorem reference_zero (A θ : ℝ) (hA : 0<A) (i : Fin 4) :
    residual A (inverseConfiguration ((A,0,0),(θ,0))) i=0 := by
  let z:=Reconstruction.positive A A (Real.pi/2) θ
  let w:=Reconstruction.negative A A (Real.pi/2) θ
  have hi := LocalChart.fromSaddle_shape_inverse A A (Real.pi/2) θ hA hA
    (by constructor <;> linarith [Real.pi_pos])
  simp only [shapeU_reference,shapeV_reference] at hi
  have hy : inverseConfiguration ((A,0,0),(θ,0))=centralState z w := by
    change points 0 (Reconstruction.fromSaddle A 0 0 θ).1
      (Reconstruction.fromSaddle A 0 0 θ).2=centralState z w
    rw [hi]
    rfl
  have ha : Intrinsic.A z w=A := Reconstruction.intrinsic_A _ _ _ _ hA hA
  have hb : Intrinsic.B z w=0 := by
    dsimp [z,w]
    rw [Reconstruction.intrinsic_B _ _ _ _ hA hA,Real.cos_pi_div_two,mul_zero]
  have hr : Intrinsic.R z w=Intrinsic.A z w := by
    rw [ha]
    exact Reconstruction.intrinsic_R _ _ _ _ hA hA
  have hv:=central_rotation (ha ▸ hA) hb hr
  rw [ha] at hv
  rw [hy]
  unfold residual mean
  rw [field_central]
  have hm : centroid (centralState (positiveVelocity z w) (negativeVelocity z w) 0)
      (centralState (positiveVelocity z w) (negativeVelocity z w) 1)
      (centralState (positiveVelocity z w) (negativeVelocity z w) 2)
      (centralState (positiveVelocity z w) (negativeVelocity z w) 3)=0 :=
    points_centroid 0 _ _
  rw [hm]
  have hm' : centroid (centralState z w 0) (centralState z w 1)
      (centralState z w 2) (centralState z w 3)=0 := points_centroid 0 _ _
  rw [hm']
  fin_cases i <;> simp [hv.1,hv.2]

/-- One bound before all coordinates, keeping the reference action/phase fixed. -/
theorem exists_reference_distance_bound :
    ∃ C : ℝ, 0<C ∧ ∀ A U V θ : ℝ, ∀ ξ : Plane,
      |A-1|≤1/16 → |U|≤1/16 → |V|≤1/16 → ‖ξ‖≤1/16 →
      ‖inverseConfiguration ((A,U,V),(θ,ξ))-inverseConfiguration ((A,0,0),(θ,0))‖≤
        C*(|U|+|V|+‖ξ‖) := by
  obtain ⟨C,hC0,hC⟩:=exists_inverseConfiguration_uniform_derivative_bound
  refine ⟨C,hC0,?_⟩
  intro A U V θ ξ hA hU hV hξ
  let S : Set Parameters:=smallSaddleBox ×ˢ ({θ} ×ˢ Metric.closedBall (0:Plane) (1/16))
  have hS : Convex ℝ S :=
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).prod
      ((convex_singleton θ).prod (convex_closedBall _ _))
  have hmem : ((A,U,V),(θ,ξ))∈S := by
    refine ⟨⟨?_,?_,?_⟩,by simp,?_⟩
    · constructor <;> linarith [(abs_le.mp hA).1,(abs_le.mp hA).2]
    · change -1/16≤U ∧ U≤1/16
      constructor <;> linarith [(abs_le.mp hU).1,(abs_le.mp hU).2]
    · change -1/16≤V ∧ V≤1/16
      constructor <;> linarith [(abs_le.mp hV).1,(abs_le.mp hV).2]
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hξ
  have hmem0 : ((A,0,0),(θ,(0:Plane)))∈S := by
    refine ⟨⟨hmem.1.1,by norm_num,by norm_num⟩,by simp,by norm_num⟩
  have hd (p : Parameters) (hp : p∈S) : DifferentiableAt ℝ inverseConfiguration p :=
    (contDiffAt_inverseConfiguration p ⟨smallSaddleBox_subset_inverseSaddleDomain hp.1,mem_univ _⟩).differentiableAt
      (by simp)
  have hbound (p : Parameters) (hp : p∈S) : ‖fderiv ℝ inverseConfiguration p‖≤C := by
    have hh:=hC p hp.1 (by simpa only [Metric.mem_closedBall,dist_zero_right] using hp.2.2)
    have hh' : ‖fderiv ℝ inverseConfiguration p‖+
        ‖fderiv ℝ (fderiv ℝ inverseConfiguration) p‖≤C := by convert! hh using 1
    linarith only [hh',norm_nonneg (fderiv ℝ (fderiv ℝ inverseConfiguration) p)]
  have hdist:=hS.norm_image_sub_le_of_norm_fderiv_le hd hbound hmem0 hmem
  have hpdist : ‖((A,U,V),(θ,ξ))-((A,0,0),(θ,(0:Plane)))‖≤|U|+|V|+‖ξ‖ := by
    simp only [Prod.mk_sub_mk,sub_self,sub_zero,Prod.norm_def,norm_zero,Real.norm_eq_abs]
    repeat' apply max_le
    all_goals linarith [abs_nonneg U,abs_nonneg V,norm_nonneg ξ,
      le_abs_self U,neg_le_abs U,le_abs_self V,neg_le_abs V]
  exact hdist.trans (mul_le_mul_of_nonneg_left hpdist hC0.le)

/-- Only the actual endpoint configurations need separated interaction rows. -/
theorem field_difference_bound (y z : Configuration)
    (hy : ∀ i j, i≠j → 1/2≤‖y i-y j‖)
    (hz : ∀ i j, i≠j → 1/2≤‖z i-z j‖) :
    ‖field y-field z‖≤24*‖y-z‖ := by
  have hstrength (j : Fin 4) : ‖strength j‖=1 := by fin_cases j <;> norm_num [strength]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤24*‖y-z‖)).mpr
  intro i
  change ‖field y i-field z i‖≤24*‖y-z‖
  rw [field_eq_sum_erase,field_eq_sum_erase,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j∈Finset.univ.erase i,‖strength j • kernel (y i-y j)-strength j • kernel (z i-z j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j∈Finset.univ.erase i,8*‖y-z‖ := by
      apply Finset.sum_le_sum
      intro j hj
      have hij : i≠j:=Ne.symm (Finset.mem_erase.mp hj).1
      have hk:=norm_kernel_sub_le (by norm_num : (0:ℝ)<1/2) (hy i j hij) (hz i j hij)
      have harg : ‖(y i-y j)-(z i-z j)‖≤2*‖y-z‖ := by
        rw [show (y i-y j)-(z i-z j)=(y i-z i)-(y j-z j) by abel]
        have hi : ‖y i-z i‖≤‖y-z‖ := norm_le_pi_norm (y-z) i
        have hj' : ‖y j-z j‖≤‖y-z‖ := norm_le_pi_norm (y-z) j
        exact (norm_sub_le _ _).trans (by linarith)
      rw [←smul_sub,norm_smul,hstrength,one_mul]
      norm_num at hk
      linarith
    _ = 24*‖y-z‖ := by simp [Finset.card_erase_of_mem];ring

private theorem mean_difference_bound (y z : Configuration) : ‖mean y-mean z‖≤‖y-z‖ := by
  have heq : mean y-mean z=((y 0-z 0)+(y 1-z 1)+(y 2-z 2)+(y 3-z 3))/4 := by
    unfold mean centroid
    ring
  rw [heq,norm_div]
  norm_num only [Complex.norm_ofNat]
  have hs : ‖(y 0-z 0)+(y 1-z 1)+(y 2-z 2)+(y 3-z 3)‖≤
      ‖y 0-z 0‖+‖y 1-z 1‖+‖y 2-z 2‖+‖y 3-z 3‖ := by
    linarith [norm_add_le ((y 0-z 0)+(y 1-z 1)+(y 2-z 2)) (y 3-z 3),
      norm_add_le ((y 0-z 0)+(y 1-z 1)) (y 2-z 2),norm_add_le (y 0-z 0) (y 1-z 1)]
  have hc (i : Fin 4) : ‖y i-z i‖≤‖y-z‖ := norm_le_pi_norm (y-z) i
  linarith [hc 0,hc 1,hc 2,hc 3]

/-- Both actual means cancel an arbitrary common translation exactly. -/
theorem translation (A : ℝ) (y : Configuration) (c : Plane) (i : Fin 4) :
    residual A (fun j=>c+y j) i=residual A y i := by
  have hm : mean (fun j=>c+y j)=c+mean y := by unfold mean centroid;ring
  unfold residual
  rw [OffsetErrors.field_translation,hm]
  simp only [add_sub_add_left_eq_sub]

private theorem residual_difference_bound {A : ℝ} (hA : 1/2≤A) (y z : Configuration)
    (hy : ∀ i j, i≠j → 1/2≤‖y i-y j‖)
    (hz : ∀ i j, i≠j → 1/2≤‖z i-z j‖)
    (hmy : mean y=0) (hmz : mean z=0) (i : Fin 4) :
    ‖residual A y i-residual A z i‖≤50*‖y-z‖ := by
  have hfield:=field_difference_bound y z hy hz
  have hfieldi : ‖field y i-field z i‖≤24*‖y-z‖ :=
    (norm_le_pi_norm (field y-field z) i).trans hfield
  have hmean : ‖mean (field y)-mean (field z)‖≤24*‖y-z‖ :=
    (mean_difference_bound _ _).trans hfield
  have hA0 : 0<A := by linarith
  have hcoeff : ‖(-1/A:ℝ)‖≤2 := by
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_one,abs_of_pos hA0]
    exact (div_le_iff₀ hA0).mpr (by linarith)
  have hp : ‖(-1/A) • perp (y i-z i)‖≤2*‖y-z‖ := by
    rw [norm_smul,perp,norm_mul,Complex.norm_I,one_mul]
    exact mul_le_mul hcoeff (norm_le_pi_norm (y-z) i) (norm_nonneg _) (by norm_num)
  have heq : residual A y i-residual A z i=
      ((field y i-field z i)-(mean (field y)-mean (field z)))-(-1/A) • perp (y i-z i) := by
    simp only [residual,hmy,hmz,sub_zero,perp,mul_sub,smul_sub]
    abel
  rw [heq]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add hfieldi hmean)) hp) |>.trans_eq (by ring)

/-- The literal reconstructed source box permits NONZERO midpoint offset. -/
theorem source_box_bound :
    ∃ C : ℝ, 1≤C ∧ ∀ A U V θ : ℝ, ∀ ξ : Plane,
      |A-1|≤1/16 → |U|≤1/16 → |V|≤1/16 → ‖ξ‖≤1/16 → ∀ i : Fin 4,
      ‖residual A (inverseConfiguration ((A,U,V),(θ,ξ))) i‖≤C*(|U|+|V|+‖ξ‖) := by
  obtain ⟨C,hC0,hC⟩:=exists_reference_distance_bound
  refine ⟨max (50*C) 1,le_max_right _ _,?_⟩
  intro A U V θ ξ hA hU hV hξ i
  have hAhalf : 1/2≤A := by linarith [(abs_le.mp hA).1]
  let y:=inverseConfiguration ((A,U,V),(θ,ξ))
  let z:=inverseConfiguration ((A,0,0),(θ,(0:Plane)))
  have hy:=source_box_geometry A U V θ ξ hA hU hV hξ
  have hz:=source_box_geometry A 0 0 θ 0 hA (by norm_num) (by norm_num) (by norm_num)
  have hmy : mean y=0 := points_centroid _ _ _
  have hmz : mean z=0 := points_centroid _ _ _
  have hh:=residual_difference_bound hAhalf y z hy.2.2 hz.2.2 hmy hmz i
  have hzero : residual A z i=0 := reference_zero A θ (by linarith) i
  rw [hzero,sub_zero] at hh
  calc
    _ ≤ 50*‖y-z‖ := hh
    _ ≤ 50*(C*(|U|+|V|+‖ξ‖)) := mul_le_mul_of_nonneg_left (hC A U V θ ξ hA hU hV hξ) (by norm_num)
    _ ≤ max (50*C) 1*(|U|+|V|+‖ξ‖) := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Actual chart coordinates derive the action in the rigid denominator;
the queried full configuration is allowed an arbitrary mean position. -/
theorem actual_source_box_bound :
    ∃ C : ℝ, 1≤C ∧ ∀ A U V θ : ℝ, ∀ ξ : Plane, ∀ y : Configuration,
      |A-1|≤1/16 → |U|≤1/16 → |V|≤1/16 → ‖ξ‖≤1/16 →
      CenteredChart.axesCLM y=inverseTuple ((A,U,V),(θ,ξ)) → ∀ i : Fin 4,
      ‖residual (Intrinsic.A (CenteredChart.axesCLM y).1.1
        (CenteredChart.axesCLM y).1.2) y i‖≤C*(|U|+|V|+‖ξ‖) := by
  obtain ⟨C,hC0,hC⟩:=source_box_bound
  refine ⟨C,hC0,?_⟩
  intro A U V θ ξ y hA hU hV hξ hchart i
  have haction : Intrinsic.A (CenteredChart.axesCLM y).1.1
      (CenteredChart.axesCLM y).1.2=A := by
    rw [hchart]
    exact (Reconstruction.fromSaddle_coordinates A U V θ
      (by linarith [(abs_le.mp hA).1]) hU hV).1
  rw [haction]
  have hstate : points (CenteredChart.axesCLM y).2 (CenteredChart.axesCLM y).1.1
      (CenteredChart.axesCLM y).1.2=inverseConfiguration ((A,U,V),(θ,ξ)) := by
    rw [hchart]
    rfl
  have hrec:=OffsetErrors.configuration_reconstruction y
  change (fun j=>mean y+points (CenteredChart.axesCLM y).2
    (CenteredChart.axesCLM y).1.1 (CenteredChart.axesCLM y).1.2 j)=y at hrec
  rw [hstate] at hrec
  have heq:=congrArg (fun z=>residual A z i) hrec
  rw [translation] at heq
  rw [←heq]
  exact hC A U V θ ξ hA hU hV hξ i

end EulerLean.Vortex.SourceRigidResidual

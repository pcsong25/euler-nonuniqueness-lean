import EulerLean.Vortex.SourceCentroidVelocityDifference
import EulerLean.Vortex.SourceQuadraticOffsetDifference
import EulerLean.Vortex.SourceRigidResidual

/-!
# The actual internal point mean in full source coordinates

Source printed50, after(5.16). The offset-first kernel estimate is
composed with the TRUE inverse chart on its ENTIRE convex parameter box.
Its uniform real-orientation derivative bound preserves the quiet offset
on the full A/U/V/theta discrepancy. No phase is reset or identified modulo
rotations. The actual arithmetic mean of translated configurations is
recovered by exact field translation and reconstruction.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceChartCentroidVelocityDifference
open Set FullChartSmooth OffsetErrors SourceQuadraticOffsetDifference

/-- One constant, before all actual source states and full real phases. -/
theorem exists_bound : ∃C:ℝ,0<C ∧ ∀p q:Parameters,
    p.1∈smallSaddleBox→q.1∈smallSaddleBox→‖p.2.2‖≤1/16→‖q.2.2‖≤1/16→
    ‖centroidVelocity p.2.2 (inverseTuple p).1.1 (inverseTuple p).1.2-
      centroidVelocity q.2.2 (inverseTuple q).1.1 (inverseTuple q).1.2‖≤
      C*(‖p.2.2-q.2.2‖+‖q.2.2‖*‖shapeCoordinates p-shapeCoordinates q‖):=by
  obtain ⟨Ci,hCi,hInv⟩:=exists_inverseTuple_uniform_derivative_bound
  let C:=max (8+4*Ci) (64*Ci)+1
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro p q hp hq hpξ hqξ
  let S:Set Parameters:=smallSaddleBox ×ˢ ((univ:Set ℝ) ×ˢ Metric.closedBall (0:Plane) (1/16))
  have hS:Convex ℝ S:=
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).prod
      (convex_univ.prod (convex_closedBall _ _))
  have hpS:p∈S:=⟨hp,mem_univ _,by simpa only [Metric.mem_closedBall,dist_zero_right] using hpξ⟩
  have hqS:q∈S:=⟨hq,mem_univ _,by simpa only [Metric.mem_closedBall,dist_zero_right] using hqξ⟩
  have hDom (a:Parameters) (ha:a∈S):a∈domain:=
    ⟨smallSaddleBox_subset_inverseSaddleDomain ha.1,mem_univ _⟩
  have hD (a:Parameters) (ha:a∈S):DifferentiableAt ℝ inverseTuple a:=
    (contDiffAt_inverseTuple a (hDom a ha)).differentiableAt (by simp)
  have hN (a:Parameters) (ha:a∈S):‖fderiv ℝ inverseTuple a‖≤Ci:=
    (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ inverseTuple) a))).trans
      (hInv a ha.1 (by simpa only [Metric.mem_closedBall,dist_zero_right] using ha.2.2))
  have hLip:‖inverseTuple p-inverseTuple q‖≤Ci*‖p-q‖:=
    hS.norm_image_sub_le_of_norm_fderiv_le hD hN hqS hpS
  have hAxes:‖(inverseTuple p).1.1-(inverseTuple q).1.1‖+
      ‖(inverseTuple p).1.2-(inverseTuple q).1.2‖≤2*Ci*‖p-q‖:=by
    have hPair:=norm_fst_le (inverseTuple p-inverseTuple q)
    have hz:‖(inverseTuple p).1.1-(inverseTuple q).1.1‖≤Ci*‖p-q‖:=
      ((norm_fst_le ((inverseTuple p).1-(inverseTuple q).1)).trans hPair).trans hLip
    have hw:‖(inverseTuple p).1.2-(inverseTuple q).1.2‖≤Ci*‖p-q‖:=
      ((norm_snd_le ((inverseTuple p).1-(inverseTuple q).1)).trans hPair).trans hLip
    exact (add_le_add hz hw).trans_eq (by ring)
  have hPoint:=SourceCentroidVelocityDifference.bound hpξ hqξ
    (source_box_separation p hp).1 (source_box_separation p hp).2
    (source_box_separation q hq).1 (source_box_separation q hq).2
  have hCoord:‖p-q‖≤‖shapeCoordinates p-shapeCoordinates q‖+‖p.2.2-q.2.2‖:=by
    apply norm_prod_le_iff.mpr
    constructor
    · exact (norm_fst_le (shapeCoordinates p-shapeCoordinates q)).trans (le_add_of_nonneg_right (norm_nonneg _))
    · apply norm_prod_le_iff.mpr
      constructor
      · exact (norm_snd_le (shapeCoordinates p-shapeCoordinates q)).trans (le_add_of_nonneg_right (norm_nonneg _))
      · exact le_add_of_nonneg_left (norm_nonneg _)
  have hShape:=mul_le_mul_of_nonneg_left hAxes (by positivity : 0≤32*‖q.2.2‖)
  have hParam:=mul_le_mul_of_nonneg_left hCoord (by positivity : 0≤64*Ci*‖q.2.2‖)
  have hQuiet:64*Ci*‖q.2.2‖≤4*Ci:=by
    have hh:=mul_le_mul_of_nonneg_left hqξ (by positivity : 0≤64*Ci)
    exact hh.trans_eq (by ring)
  have hOffset:=mul_le_mul_of_nonneg_right hQuiet (norm_nonneg (p.2.2-q.2.2))
  have hCore:‖centroidVelocity p.2.2 (inverseTuple p).1.1 (inverseTuple p).1.2-
      centroidVelocity q.2.2 (inverseTuple q).1.1 (inverseTuple q).1.2‖≤
      (8+4*Ci)*‖p.2.2-q.2.2‖+64*Ci*(‖q.2.2‖*‖shapeCoordinates p-shapeCoordinates q‖):=by
    apply hPoint.trans
    have hEq:8*‖p.2.2-q.2.2‖+32*‖q.2.2‖*(2*Ci*‖p-q‖)=
        8*‖p.2.2-q.2.2‖+64*Ci*‖q.2.2‖*‖p-q‖:=by ring
    have hh:8*‖p.2.2-q.2.2‖+32*‖q.2.2‖*(‖(inverseTuple p).1.1-(inverseTuple q).1.1‖+
        ‖(inverseTuple p).1.2-(inverseTuple q).1.2‖)≤
        8*‖p.2.2-q.2.2‖+64*Ci*‖q.2.2‖*‖p-q‖:=
      (add_le_add (le_refl (8*‖p.2.2-q.2.2‖)) hShape).trans_eq hEq
    apply hh.trans
    have hp':=add_le_add (le_refl (8*‖p.2.2-q.2.2‖)) hParam
    apply hp'.trans
    nlinarith only [hOffset]
  apply hCore.trans
  have hC0:8+4*Ci≤C:=(le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC1:64*Ci≤C:=(le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  exact (add_le_add (mul_le_mul_of_nonneg_right hC0 (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hC1 (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).trans_eq (mul_add _ _ _).symm

/-- Literal arithmetic mean of the actual signed field at arbitrary mean positions. -/
theorem exists_at_state_bound : ∃C:ℝ,0<C ∧ ∀p q:Parameters,
    p.1∈smallSaddleBox→q.1∈smallSaddleBox→‖p.2.2‖≤1/16→‖q.2.2‖≤1/16→
    ∀y0 y1:ConfigurationField.Configuration,
    CenteredChart.axesCLM y0=inverseTuple p→CenteredChart.axesCLM y1=inverseTuple q→
    ‖SourceRigidResidual.mean (ConfigurationField.field y0)-SourceRigidResidual.mean (ConfigurationField.field y1)‖≤
      C*(‖p.2.2-q.2.2‖+‖q.2.2‖*‖shapeCoordinates p-shapeCoordinates q‖):=by
  obtain ⟨C,hC,hBound⟩:=exists_bound
  refine ⟨C,hC,?_⟩
  intro p q hp hq hpξ hqξ y0 y1 hy0 hy1
  rw [OffsetErrors.field_eq_internal_field y0,OffsetErrors.field_eq_internal_field y1,hy0,hy1]
  exact hBound p q hp hq hpξ hqξ

end EulerLean.Vortex.SourceChartCentroidVelocityDifference

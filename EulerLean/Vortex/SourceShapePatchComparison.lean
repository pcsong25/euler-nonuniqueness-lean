import EulerLean.Vortex.SourceShapeProjection

/-! Uniform projection of actual A/U/V patch errors at every real phase.
The actual angle-free Jacobian and canonical configuration norm are used.
This is static; actual transported remainder estimates remain separate. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceShapePatchComparison
open Set FullChartSmooth SourceShapeProjection

def action (p:Parameters) (e:Fin 4→Plane):Shape:=
  jacobian p (CenteredChart.axesCLM e)

theorem exists_bound : ∃C:ℝ,1≤C ∧ ∀(p q:Parameters)(e f:Fin 4→Plane),
    p.1∈smallSaddleBox→q.1∈smallSaddleBox→‖p.2.2‖≤1/16→‖q.2.2‖≤1/16→
    ‖action p e-action q f‖≤C*(‖e-f‖+‖p-q‖*‖f‖):=by
  obtain ⟨Cf,hCf,hForward⟩:=exists_shape_derivative_bound
  obtain ⟨Ci,hCi,hInv⟩:=exists_inverseTuple_uniform_derivative_bound
  let Ca:=‖CenteredChart.axesCLM‖
  let C:=max (Cf*Ca) (Cf*Ci*Ca)+1
  refine ⟨C,by
    have hn:0≤max (Cf*Ca) (Cf*Ci*Ca):=
      (mul_nonneg hCf.le (norm_nonneg _)).trans (le_max_left _ _)
    exact le_add_of_nonneg_left hn,?_⟩
  intro p q e f hp hq hpξ hqξ
  let S:Set Parameters:=smallSaddleBox×ˢ((univ:Set ℝ)×ˢMetric.closedBall (0:Plane) (1/16))
  have hS:Convex ℝ S:=
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).prod
      (convex_univ.prod (convex_closedBall _ _))
  have hpS:p∈S:=⟨hp,mem_univ _,by simpa only [Metric.mem_closedBall,dist_zero_right] using hpξ⟩
  have hqS:q∈S:=⟨hq,mem_univ _,by simpa only [Metric.mem_closedBall,dist_zero_right] using hqξ⟩
  have hξ (a:Parameters) (ha:a∈S):‖a.2.2‖≤1/16:=by
    simpa only [Metric.mem_closedBall,dist_zero_right] using ha.2.2
  have hDom (a:Parameters) (ha:a∈S):a∈domain:=
    ⟨smallSaddleBox_subset_inverseSaddleDomain ha.1,mem_univ _⟩
  let J:Parameters→(AxesOffset→L[ℝ]Shape):=jacobian
  have hJ (a:Parameters) (ha:a∈S):‖J a‖≤Cf ∧ ‖fderiv ℝ J a‖≤Cf*Ci:=by
    have hF:=hForward a ha.1 (hξ a ha)
    have hI:=hInv a ha.1 (hξ a ha)
    have hFn:‖J a‖≤Cf:=by
      dsimp only [J,jacobian]
      exact (le_add_of_nonneg_right
        (norm_nonneg (fderiv ℝ (fderiv ℝ shapeMap) (inverseTuple a)))).trans hF.2
    have hFnn:‖fderiv ℝ (fderiv ℝ shapeMap) (inverseTuple a)‖≤Cf:=
      (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ shapeMap (inverseTuple a)))).trans hF.2
    have hIn:‖fderiv ℝ inverseTuple a‖≤Ci:=
      (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ inverseTuple) a))).trans hI
    have hJet:=((hF.1.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt
      (by norm_num)).hasFDerivAt.comp a
        ((contDiffAt_inverseTuple a (hDom a ha)).differentiableAt (by simp)).hasFDerivAt
    refine ⟨hFn,?_⟩
    change ‖fderiv ℝ (fderiv ℝ shapeMap ∘ inverseTuple) a‖≤Cf*Ci
    rw [hJet.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hFnn hIn (norm_nonneg _) hCf.le)
  have hJD (a:Parameters) (ha:a∈S):DifferentiableAt ℝ J a:=
    (((hForward a ha.1 (hξ a ha)).1.fderiv_right
      (m:=1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by norm_num)).comp a
        ((contDiffAt_inverseTuple a (hDom a ha)).differentiableAt (by simp))
  have hJL:‖J p-J q‖≤Cf*Ci*‖p-q‖:=
    hS.norm_image_sub_le_of_norm_fderiv_le hJD (fun a ha=>(hJ a ha).2) hqS hpS
  have hSplit:J p (CenteredChart.axesCLM e)-J q (CenteredChart.axesCLM f)=
      J p (CenteredChart.axesCLM (e-f))+(J p-J q) (CenteredChart.axesCLM f):=by
    simp only [map_sub,sub_apply]
    exact (sub_add_sub_cancel _ _ _).symm
  have hNorm:‖J p (CenteredChart.axesCLM e)-J q (CenteredChart.axesCLM f)‖≤
      (Cf*Ca)*‖e-f‖+(Cf*Ci*Ca)*(‖p-q‖*‖f‖):=by
    rw [hSplit]
    apply (norm_add_le _ _).trans
    have he:=((J p).le_opNorm (CenteredChart.axesCLM (e-f))).trans
      (mul_le_mul (hJ p hpS).1 (CenteredChart.axesCLM.le_opNorm (e-f)) (norm_nonneg _) hCf.le)
    have hf:=((J p-J q).le_opNorm (CenteredChart.axesCLM f)).trans
      (mul_le_mul hJL (CenteredChart.axesCLM.le_opNorm f) (norm_nonneg _) (by positivity))
    have he':‖J p (CenteredChart.axesCLM (e-f))‖≤(Cf*Ca)*‖e-f‖:=
      he.trans_eq (mul_assoc _ _ _).symm
    have hf':‖(J p-J q) (CenteredChart.axesCLM f)‖≤(Cf*Ci*Ca)*(‖p-q‖*‖f‖):=
      hf.trans_eq (by
        change (Cf*Ci*‖p-q‖)*(Ca*‖f‖)=(Cf*Ci*Ca)*(‖p-q‖*‖f‖)
        rw [mul_assoc (Cf*Ci) ‖p-q‖ (Ca*‖f‖),
          mul_left_comm ‖p-q‖ Ca ‖f‖,←mul_assoc (Cf*Ci) Ca (‖p-q‖*‖f‖)])
    exact add_le_add he' hf'
  change ‖J p (CenteredChart.axesCLM e)-J q (CenteredChart.axesCLM f)‖≤_
  apply hNorm.trans
  have hC1:Cf*Ca≤C:=(le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC2:Cf*Ci*Ca≤C:=(le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  exact (add_le_add (mul_le_mul_of_nonneg_right hC1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hC2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).trans_eq
      (mul_add _ _ _).symm


end EulerLean.Vortex.SourceShapePatchComparison

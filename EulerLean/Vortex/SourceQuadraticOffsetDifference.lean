import EulerLean.Vortex.OffsetErrors
import EulerLean.Vortex.NeighborComparison
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Proportional quadratic-offset errors in the actual source chart

Source PDF16--17,49. Exact even-kernel cancellation retains the offset
weights before the genuine common-box chart-Jacobian comparison. The full
real phase is part of the four-coordinate distance. One constant precedes
all anchors and states. This is static calculus, with no assigned PDE jet,
phase path, relative envelope, temporal smoothness, or hierarchy closure.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceQuadraticOffsetDifference
open Set FullChartSmooth OffsetErrors NeighborComparison

def shapeCoordinates (p : Parameters) : (ℝ × ℝ × ℝ) × ℝ := (p.1,p.2.1)

def shapeError (θ₀ : ℝ) (p : Parameters) : Parameters :=
  (fderiv ℝ (ForwardChart.forward θ₀) (inverseTuple p))
    (CenteredChart.axesCLM (ConfigurationField.field (inverseConfiguration p))) -
      centralShapeVelocity (inverseTuple p)

private theorem even_product {v ξ : Plane}
    (hv:v≠0) (hp:v+ξ≠0) (hm:v-ξ≠0) :
    kernelEvenError v ξ= -(star ξ)^2*(kernel v*kernel (v+ξ)*kernel (v-ξ)) := by
  rw [kernelEvenError_eq_second_difference]
  change secondDifference v ξ / 2= _
  rw [secondDifference_product hv hp hm]
  ring

/-- Endpoint clearance suffices; the two offsets retain their quadratic weights. -/
theorem kernel_even_difference {v₁ v₀ ξ₁ ξ₀ : Plane}
    (hξ₀:‖ξ₀‖≤1/16)
    (hv₁:1/2≤‖v₁‖) (hp₁:1/2≤‖v₁+ξ₁‖) (hm₁:1/2≤‖v₁-ξ₁‖)
    (hv₀:1/2≤‖v₀‖) (hp₀:1/2≤‖v₀+ξ₀‖) (hm₀:1/2≤‖v₀-ξ₀‖) :
    ‖kernelEvenError v₁ ξ₁-kernelEvenError v₀ ξ₀‖≤
      10*(‖ξ₁‖+‖ξ₀‖)*‖ξ₁-ξ₀‖+48*‖ξ₀‖^2*‖v₁-v₀‖ := by
  have hpos : (0:ℝ)<1/2 := by norm_num
  let P₁:=kernel v₁*kernel (v₁+ξ₁)*kernel (v₁-ξ₁)
  let P₀:=kernel v₀*kernel (v₀+ξ₀)*kernel (v₀-ξ₀)
  have hn:‖P₁‖≤8:=by
    have hh:=product_three_norm (by norm_num : (0:ℝ)≤1/(1/2))
      (kernel_norm_le hpos hv₁) (kernel_norm_le hpos hp₁) (kernel_norm_le hpos hm₁)
    norm_num at hh
    simpa only [P₁,norm_mul] using hh
  have hd:‖P₁-P₀‖≤48*‖v₁-v₀‖+32*‖ξ₁-ξ₀‖:=by
    have hh:=kernel_product_three_difference hpos hv₁ hp₁ hm₁ hv₀ hp₀ hm₀
    norm_num only at hh
    exact hh.trans_eq (by ring)
  have hsq:‖-(star ξ₁)^2-(-(star ξ₀)^2)‖≤(‖ξ₁‖+‖ξ₀‖)*‖ξ₁-ξ₀‖:=by
    have he:-(star ξ₁)^2-(-(star ξ₀)^2)= -star (ξ₁-ξ₀)*star (ξ₁+ξ₀):=by
      simp only [star_sub,star_add];ring
    rw [he,norm_mul,norm_neg,norm_star,norm_star]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans_eq (by ring)
  have he₁:=even_product (norm_pos_iff.mp (hpos.trans_le hv₁))
    (norm_pos_iff.mp (hpos.trans_le hp₁)) (norm_pos_iff.mp (hpos.trans_le hm₁))
  have he₀:=even_product (norm_pos_iff.mp (hpos.trans_le hv₀))
    (norm_pos_iff.mp (hpos.trans_le hp₀)) (norm_pos_iff.mp (hpos.trans_le hm₀))
  have hnorm:‖-(star ξ₀)^2‖=‖ξ₀‖^2:=by rw [norm_neg,norm_pow,norm_star]
  have hsmall:32*‖ξ₀‖^2≤2*(‖ξ₁‖+‖ξ₀‖):=by
    calc
      _=32*‖ξ₀‖*‖ξ₀‖:=by ring
      _≤32*(1/16)*‖ξ₀‖:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hξ₀ (by norm_num)) (norm_nonneg _)
      _=2*‖ξ₀‖:=by ring
      _≤2*(‖ξ₁‖+‖ξ₀‖):=mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by norm_num)
  rw [he₁,he₀]
  calc
    _≤‖-(star ξ₁)^2-(-(star ξ₀)^2)‖*‖P₁‖+‖-(star ξ₀)^2‖*‖P₁-P₀‖:=
      norm_mul_difference _ _ _ _
    _≤((‖ξ₁‖+‖ξ₀‖)*‖ξ₁-ξ₀‖)*8+‖ξ₀‖^2*(48*‖v₁-v₀‖+32*‖ξ₁-ξ₀‖):=by
      rw [hnorm]
      exact add_le_add (mul_le_mul hsq hn (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
    _=8*(‖ξ₁‖+‖ξ₀‖)*‖ξ₁-ξ₀‖+48*‖ξ₀‖^2*‖v₁-v₀‖+(32*‖ξ₀‖^2)*‖ξ₁-ξ₀‖:=by ring
    _≤8*(‖ξ₁‖+‖ξ₀‖)*‖ξ₁-ξ₀‖+48*‖ξ₀‖^2*‖v₁-v₀‖+
        (2*(‖ξ₁‖+‖ξ₀‖))*‖ξ₁-ξ₀‖:=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
    _= _:=by ring

private theorem axis_difference {z₁ w₁ z₀ w₀ ξ₁ ξ₀:Plane}
    (hξ₁:‖ξ₁‖≤1/16) (hξ₀:‖ξ₀‖≤1/16)
    (hm₁:3/4≤‖z₁-w₁‖) (hp₁:3/4≤‖z₁+w₁‖)
    (hm₀:3/4≤‖z₀-w₀‖) (hp₀:3/4≤‖z₀+w₀‖) :
    ‖(axisVelocity ξ₁ z₁ w₁-centralAxisVelocity z₁ w₁)-
      (axisVelocity ξ₀ z₀ w₀-centralAxisVelocity z₀ w₀)‖≤
      20*(‖ξ₁‖+‖ξ₀‖)*‖ξ₁-ξ₀‖+192*‖ξ₀‖^2*‖(z₁,w₁)-(z₀,w₀)‖ := by
  let a:=10*(‖ξ₁‖+‖ξ₀‖)*‖ξ₁-ξ₀‖
  let b:=‖(z₁,w₁)-(z₀,w₀)‖
  let B:=a+96*‖ξ₀‖^2*b
  have hB:0≤B:=by dsimp only [B,a,b];positivity
  have hz:‖z₁-z₀‖≤b:=norm_fst_le ((z₁,w₁)-(z₀,w₀))
  have hw:‖w₁-w₀‖≤b:=norm_snd_le ((z₁,w₁)-(z₀,w₀))
  have hdMinus:‖(z₁-w₁)-(z₀-w₀)‖≤2*b:=by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add hz hw).trans_eq (by ring))
  have hdPlus:‖(z₁+w₁)-(z₀+w₀)‖≤2*b:=by
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add hz hw).trans_eq (by ring))
  have hEven {v₁ v₀:Plane} (hv₁:3/4≤‖v₁‖) (hv₀:3/4≤‖v₀‖)
      (hd:‖v₁-v₀‖≤2*b) : ‖kernelEvenError v₁ ξ₁-kernelEvenError v₀ ξ₀‖≤B:=by
    obtain ⟨h₁,hp₁,hm₁⟩:=offset_kernel_arguments hv₁ hξ₁
    obtain ⟨h₀,hp₀,hm₀⟩:=offset_kernel_arguments hv₀ hξ₀
    exact (kernel_even_difference hξ₀ h₁ hp₁ hm₁ h₀ hp₀ hm₀).trans
      ((add_le_add_right (mul_le_mul_of_nonneg_left hd (by positivity : 0≤48*‖ξ₀‖^2)) a).trans_eq (by dsimp only [B];ring))
  have hEm:=hEven hm₁ hm₀ hdMinus
  have hEp:=hEven hp₁ hp₀ hdPlus
  have hwm₁:3/4≤‖w₁-z₁‖:=by rwa [norm_sub_rev]
  have hwm₀:3/4≤‖w₀-z₀‖:=by rwa [norm_sub_rev]
  have hwp₁:3/4≤‖w₁+z₁‖:=by rwa [add_comm]
  have hwp₀:3/4≤‖w₀+z₀‖:=by rwa [add_comm]
  have hdWMinus:‖(w₁-z₁)-(w₀-z₀)‖≤2*b:=by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add hw hz).trans_eq (by ring))
  have hdWPlus:‖(w₁+z₁)-(w₀+z₀)‖≤2*b:=by
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add hw hz).trans_eq (by ring))
  have hWm:=hEven hwm₁ hwm₀ hdWMinus
  have hWp:=hEven hwp₁ hwp₀ hdWPlus
  have hPos:‖(positiveAxisVelocity ξ₁ z₁ w₁-positiveVelocity z₁ w₁)-
      (positiveAxisVelocity ξ₀ z₀ w₀-positiveVelocity z₀ w₀)‖≤B+B:=by
    rw [positiveAxisVelocity_error,positiveAxisVelocity_error]
    rw [show -kernelEvenError (z₁-w₁) ξ₁-kernelEvenError (z₁+w₁) ξ₁-
      (-kernelEvenError (z₀-w₀) ξ₀-kernelEvenError (z₀+w₀) ξ₀)=
      -(kernelEvenError (z₁-w₁) ξ₁-kernelEvenError (z₀-w₀) ξ₀)-
      (kernelEvenError (z₁+w₁) ξ₁-kernelEvenError (z₀+w₀) ξ₀) by
        rw [sub_sub_sub_comm,neg_sub_neg,neg_sub]]
    have hh:=norm_sub_le
      (-(kernelEvenError (z₁-w₁) ξ₁-kernelEvenError (z₀-w₀) ξ₀))
      (kernelEvenError (z₁+w₁) ξ₁-kernelEvenError (z₀+w₀) ξ₀)
    simp only [norm_neg] at hh
    exact hh.trans (add_le_add hEm hEp)
  have hNeg:‖(negativeAxisVelocity ξ₁ z₁ w₁-negativeVelocity z₁ w₁)-
      (negativeAxisVelocity ξ₀ z₀ w₀-negativeVelocity z₀ w₀)‖≤B+B:=by
    rw [negativeAxisVelocity_error,negativeAxisVelocity_error,add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add hWm hWp)
  have hh:‖(axisVelocity ξ₁ z₁ w₁-centralAxisVelocity z₁ w₁)-
      (axisVelocity ξ₀ z₀ w₀-centralAxisVelocity z₀ w₀)‖≤B+B:=by
    simp only [axisVelocity,centralAxisVelocity,Prod.mk_sub_mk,sub_zero]
    apply norm_prod_le_iff.mpr
    exact ⟨norm_prod_le_iff.mpr ⟨hPos,hNeg⟩,by simpa only [norm_zero] using add_nonneg hB hB⟩
  exact hh.trans_eq (by dsimp only [B,a,b];ring)

/-- One actual chart and its full real phase retain both proportional offset weights. -/
theorem exists_bound : ∃C:ℝ,0<C ∧ ∀ (θ₀:ℝ) (p q:Parameters),
    p.1∈smallSaddleBox →q.1∈smallSaddleBox →
    |p.2.1-θ₀|≤Real.pi/8 →|q.2.1-θ₀|≤Real.pi/8 →
    ‖p.2.2‖≤1/16 →‖q.2.2‖≤1/16 →
    ‖shapeError θ₀ p-shapeError θ₀ q‖≤C*
      ((‖p.2.2‖+‖q.2.2‖)*‖p.2.2-q.2.2‖+
        ‖q.2.2‖^2*‖shapeCoordinates p-shapeCoordinates q‖) := by
  obtain ⟨Cf,hCf,hForward⟩:=ForwardChart.source_box_forward_derivative_bound
  obtain ⟨Ci,hCi,hInv⟩:=exists_inverseTuple_uniform_derivative_bound
  let C:=max (20*Cf+13*Cf*Ci) (208*Cf*Ci)+1
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro θ₀ p q hp hq hpθ hqθ hpξ hqξ
  let S:Set Parameters:=smallSaddleBox ×ˢ
    (Icc (θ₀-Real.pi/8) (θ₀+Real.pi/8) ×ˢ Metric.closedBall (0:Plane) (1/16))
  have hS:Convex ℝ S:=
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).prod
      ((convex_Icc _ _).prod (convex_closedBall _ _))
  have hpS:p∈S:=⟨hp,⟨by linarith [(abs_le.mp hpθ).1],by linarith [(abs_le.mp hpθ).2]⟩,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using hpξ⟩
  have hqS:q∈S:=⟨hq,⟨by linarith [(abs_le.mp hqθ).1],by linarith [(abs_le.mp hqθ).2]⟩,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using hqξ⟩
  have hθ (a:Parameters) (ha:a∈S):|a.2.1-θ₀|≤Real.pi/8:=
    abs_le.mpr ⟨by linarith [ha.2.1.1],by linarith [ha.2.1.2]⟩
  have hξ (a:Parameters) (ha:a∈S):‖a.2.2‖≤1/16:=by
    simpa only [Metric.mem_closedBall,dist_zero_right] using ha.2.2
  have hDom (a:Parameters) (ha:a∈S):a∈domain:=
    ⟨smallSaddleBox_subset_inverseSaddleDomain ha.1,mem_univ _⟩
  have hPhys (a:Parameters) (ha:a∈S):inverseTuple a∈LocalChart.physicalDomain θ₀:=
    LocalChart.inverseTuple_mem_physicalDomain θ₀ a
      (LocalChart.source_box_mem_parameterDomain θ₀ a ha.1 (hθ a ha))
  have hForDom (a:Parameters) (ha:a∈S):inverseTuple a∈ForwardChart.domain θ₀:=
    LocalChart.physical_subset_forwardDomain θ₀ (hPhys a ha)
  let J:Parameters→(AxesOffset→L[ℝ] Parameters):=
    fun a=>fderiv ℝ (ForwardChart.forward θ₀) (inverseTuple a)
  have hJ (a:Parameters) (ha:a∈S):‖J a‖≤Cf ∧‖fderiv ℝ J a‖≤Cf*Ci:=by
    have hF:=hForward θ₀ a ha.1 (hθ a ha) (hξ a ha)
    have hI:=hInv a ha.1 (hξ a ha)
    have hFn:‖J a‖≤Cf:=(le_add_of_nonneg_right
      (norm_nonneg (fderiv ℝ (fderiv ℝ (ForwardChart.forward θ₀)) (inverseTuple a)))).trans hF
    have hFnn:‖fderiv ℝ (fderiv ℝ (ForwardChart.forward θ₀)) (inverseTuple a)‖≤Cf:=
      (le_add_of_nonneg_left (norm_nonneg (J a))).trans hF
    have hIn:‖fderiv ℝ inverseTuple a‖≤Ci:=
      (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ inverseTuple) a))).trans hI
    have hJet:=(((ForwardChart.contDiffAt_forward θ₀ _ (hForDom a ha)).fderiv_right
      (m:=1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by norm_num)).hasFDerivAt.comp a
        ((contDiffAt_inverseTuple a (hDom a ha)).differentiableAt (by simp)).hasFDerivAt
    refine ⟨hFn,?_⟩
    change ‖fderiv ℝ (fderiv ℝ (ForwardChart.forward θ₀) ∘ inverseTuple) a‖≤Cf*Ci
    rw [hJet.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hFnn hIn (norm_nonneg _) hCf.le)
  have hJD (a:Parameters) (ha:a∈S):DifferentiableAt ℝ J a:=
    (((ForwardChart.contDiffAt_forward θ₀ _ (hForDom a ha)).fderiv_right
      (m:=1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by norm_num)).comp a
        ((contDiffAt_inverseTuple a (hDom a ha)).differentiableAt (by simp))
  have hJL:‖J p-J q‖≤Cf*Ci*‖p-q‖:=
    hS.norm_image_sub_le_of_norm_fderiv_le hJD (fun a ha=>(hJ a ha).2) hqS hpS
  have hID (a:Parameters) (ha:a∈S):DifferentiableAt ℝ inverseTuple a:=
    (contDiffAt_inverseTuple a (hDom a ha)).differentiableAt (by simp)
  have hIn (a:Parameters) (ha:a∈S):‖fderiv ℝ inverseTuple a‖≤Ci:=
    (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ inverseTuple) a))).trans
      (hInv a ha.1 (hξ a ha))
  have hIL:‖inverseTuple p-inverseTuple q‖≤Ci*‖p-q‖:=
    hS.norm_image_sub_le_of_norm_fderiv_le hID hIn hqS hpS
  let Q:Parameters→AxesOffset:=fun a=>
    axisVelocity a.2.2 (inverseTuple a).1.1 (inverseTuple a).1.2-
      centralAxisVelocity (inverseTuple a).1.1 (inverseTuple a).1.2
  have hQeq (a:Parameters) (ha:a∈S):shapeError θ₀ a=J a (Q a):=by
    rw [shapeError,←fderiv_forward_centralAxisVelocity θ₀ (inverseTuple a) (hPhys a ha)]
    change J a (CenteredChart.axesCLM (ConfigurationField.field
      (CenteredGeometry.points a.2.2 (inverseTuple a).1.1 (inverseTuple a).1.2)))-
      J a (centralAxisVelocity (inverseTuple a).1.1 (inverseTuple a).1.2)=J a (Q a)
    rw [axesCLM_field_points,←map_sub]
  have hQ₀:‖Q q‖≤16*‖q.2.2‖^2:=norm_axisVelocity_error_le hqξ
    (source_box_separation q hq).1 (source_box_separation q hq).2
  have hQD:‖Q p-Q q‖≤20*(‖p.2.2‖+‖q.2.2‖)*‖p.2.2-q.2.2‖+
      192*Ci*‖q.2.2‖^2*‖p-q‖:=by
    have hh:=axis_difference hpξ hqξ (source_box_separation p hp).1
      (source_box_separation p hp).2 (source_box_separation q hq).1 (source_box_separation q hq).2
    have hAxes:‖(inverseTuple p).1-(inverseTuple q).1‖≤Ci*‖p-q‖:=
      (norm_fst_le (inverseTuple p-inverseTuple q)).trans hIL
    exact hh.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hAxes
      (by positivity : 0≤192*‖q.2.2‖^2)) _).trans_eq (by ring))
  have hsplit:J p (Q p)-J q (Q q)=J p (Q p-Q q)+(J p-J q) (Q q):=by
    simp only [map_sub,sub_apply]
    exact (sub_add_sub_cancel _ _ _).symm
  have hNorm:‖shapeError θ₀ p-shapeError θ₀ q‖≤
      20*Cf*((‖p.2.2‖+‖q.2.2‖)*‖p.2.2-q.2.2‖)+208*Cf*Ci*‖q.2.2‖^2*‖p-q‖:=by
    rw [hQeq p hpS,hQeq q hqS,hsplit]
    calc
      _≤‖J p‖*‖Q p-Q q‖+‖J p-J q‖*‖Q q‖:=
        (norm_add_le _ _).trans (add_le_add ((J p).le_opNorm _) ((J p-J q).le_opNorm _))
      _≤Cf*(20*(‖p.2.2‖+‖q.2.2‖)*‖p.2.2-q.2.2‖+192*Ci*‖q.2.2‖^2*‖p-q‖)+
          (Cf*Ci*‖p-q‖)*(16*‖q.2.2‖^2):=
        add_le_add (mul_le_mul (hJ p hpS).1 hQD (norm_nonneg _) hCf.le)
          (mul_le_mul hJL hQ₀ (norm_nonneg _) (by positivity))
      _= _:=by ring
  let A:=(‖p.2.2‖+‖q.2.2‖)*‖p.2.2-q.2.2‖
  let B:=‖q.2.2‖^2*‖shapeCoordinates p-shapeCoordinates q‖
  have hA:0≤A:=by dsimp only [A];positivity
  have hB:0≤B:=by dsimp only [B];positivity
  have hCoord:‖p-q‖≤‖shapeCoordinates p-shapeCoordinates q‖+‖p.2.2-q.2.2‖:=by
    apply norm_prod_le_iff.mpr
    constructor
    · exact (norm_fst_le (shapeCoordinates p-shapeCoordinates q)).trans
        (le_add_of_nonneg_right (norm_nonneg _))
    · apply norm_prod_le_iff.mpr
      exact ⟨(norm_snd_le (shapeCoordinates p-shapeCoordinates q)).trans
        (le_add_of_nonneg_right (norm_nonneg _)),le_add_of_nonneg_left (norm_nonneg _)⟩
  have hsq:‖q.2.2‖^2≤(1/16)*(‖p.2.2‖+‖q.2.2‖):=by
    calc
      _=‖q.2.2‖*‖q.2.2‖:=pow_two _
      _≤(1/16)*‖q.2.2‖:=mul_le_mul_of_nonneg_right hqξ (norm_nonneg _)
      _≤(1/16)*(‖p.2.2‖+‖q.2.2‖):=mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (norm_nonneg _)) (by norm_num)
  have hsmall:‖q.2.2‖^2*‖p.2.2-q.2.2‖≤(1/16)*A:=
    (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans_eq (by dsimp only [A];ring)
  have hα:20*Cf+13*Cf*Ci≤C:=
    (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hβ:208*Cf*Ci≤C:=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  calc
    _≤20*Cf*A+208*Cf*Ci*‖q.2.2‖^2*‖p-q‖:=hNorm
    _≤20*Cf*A+208*Cf*Ci*‖q.2.2‖^2*
        (‖shapeCoordinates p-shapeCoordinates q‖+‖p.2.2-q.2.2‖):=
      add_le_add_right (mul_le_mul_of_nonneg_left hCoord (by positivity)) _
    _=20*Cf*A+208*Cf*Ci*B+(208*Cf*Ci)*(‖q.2.2‖^2*‖p.2.2-q.2.2‖):=by dsimp only [B];ring
    _≤20*Cf*A+208*Cf*Ci*B+(208*Cf*Ci)*((1/16)*A):=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall (by positivity))
    _=(20*Cf+13*Cf*Ci)*A+(208*Cf*Ci)*B:=by ring
    _≤C*A+C*B:=add_le_add (mul_le_mul_of_nonneg_right hα hA) (mul_le_mul_of_nonneg_right hβ hB)
    _= _:=by dsimp only [A,B];ring

/-- The actual unstable-coordinate offset is the literal component of the full error. -/
theorem exists_unstable_bound : ∃C:ℝ,0<C ∧ ∀ (θ₀:ℝ) (p q:Parameters),
    p.1∈smallSaddleBox →q.1∈smallSaddleBox →
    |p.2.1-θ₀|≤Real.pi/8 →|q.2.1-θ₀|≤Real.pi/8 →
    ‖p.2.2‖≤1/16 →‖q.2.2‖≤1/16 →
    |(shapeError θ₀ p).1.2.1-(shapeError θ₀ q).1.2.1|≤C*
      ((‖p.2.2‖+‖q.2.2‖)*‖p.2.2-q.2.2‖+
        ‖q.2.2‖^2*‖shapeCoordinates p-shapeCoordinates q‖) := by
  obtain ⟨C,hC,hBound⟩:=exists_bound
  refine ⟨C,hC,?_⟩
  intro θ₀ p q hp hq hpθ hqθ hpξ hqξ
  have hh:=hBound θ₀ p q hp hq hpθ hqθ hpξ hqξ
  change ‖(shapeError θ₀ p-shapeError θ₀ q).1.2.1‖≤_
  exact ((norm_fst_le _).trans ((norm_snd_le _).trans (norm_fst_le _))).trans hh

end EulerLean.Vortex.SourceQuadraticOffsetDifference

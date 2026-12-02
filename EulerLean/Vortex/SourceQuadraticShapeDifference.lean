import EulerLean.Vortex.SourceQuadraticPhaseDifference

/-! Source53--54: actual A/U/V offset errors for every real lifted phase.
Each spatial derivative below holds its local chart anchor fixed.  Its first
three components are anchor independent; no time derivative of a moving
anchor or of a freely supplied angle is taken. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceQuadraticShapeDifference
open Set FullChartSmooth OffsetErrors SourceQuadraticOffsetDifference

/-- The actual three-coordinate point-field defect, with an honest local anchor. -/
def coordinateError (p:Parameters):ℝ×ℝ×ℝ:=
  (shapeError p.2.1 p).1

/-- First three spatial derivative rows are independent of the logarithm anchor. -/
theorem coordinateError_eq (θ₀:ℝ) (p:Parameters)
    (hp:p.1∈smallSaddleBox) (hθ:|p.2.1-θ₀|≤Real.pi/8):
    coordinateError p=(shapeError θ₀ p).1:=by
  have hSelf:|p.2.1-p.2.1|≤Real.pi/8:=by
    simp only [sub_self,abs_zero]
    positivity
  have hD₁:=LocalChart.physical_subset_forwardDomain p.2.1
    (LocalChart.inverseTuple_mem_physicalDomain p.2.1 p
      (LocalChart.source_box_mem_parameterDomain p.2.1 p hp hSelf))
  have hD₀:=LocalChart.physical_subset_forwardDomain θ₀
    (LocalChart.inverseTuple_mem_physicalDomain θ₀ p
      (LocalChart.source_box_mem_parameterDomain θ₀ p hp hθ))
  have h₁:=((ForwardChart.contDiffAt_forward p.2.1 _ hD₁).differentiableAt
    (by norm_num)).hasFDerivAt.fst
  have h₀:=((ForwardChart.contDiffAt_forward θ₀ _ hD₀).differentiableAt
    (by norm_num)).hasFDerivAt.fst
  have he:=h₁.unique h₀
  have hv:=congrArg (fun F=>F (CenteredChart.axesCLM
    (ConfigurationField.field (inverseConfiguration p)))) he
  change (fderiv ℝ (ForwardChart.forward p.2.1) (inverseTuple p)
      (CenteredChart.axesCLM (ConfigurationField.field (inverseConfiguration p)))).1=
    (fderiv ℝ (ForwardChart.forward θ₀) (inverseTuple p)
      (CenteredChart.axesCLM (ConfigurationField.field (inverseConfiguration p)))).1 at hv
  exact congrArg (fun z=>z-(centralShapeVelocity (inverseTuple p)).1) hv

/-- One constant retains both quadratic weights for all three actual coordinates,
with every real phase allowed and no common logarithm window imposed. -/
theorem exists_bound:∃C:ℝ,0<C ∧ ∀(p₁ p₀:Parameters),
    p₁.1∈smallSaddleBox→p₀.1∈smallSaddleBox→‖p₁.2.2‖≤1/16→‖p₀.2.2‖≤1/16→
    ‖coordinateError p₁-coordinateError p₀‖≤C*
      ((‖p₁.2.2‖+‖p₀.2.2‖)*‖p₁.2.2-p₀.2.2‖+
        ‖p₀.2.2‖^2*‖shapeCoordinates p₁-shapeCoordinates p₀‖):=by
  obtain ⟨Cn,hCn,hNear⟩:=SourceQuadraticOffsetDifference.exists_bound
  obtain ⟨Ca,hCa,hAbs⟩:=source_box_shape_velocity_error
  let C:=max Cn (Ca*(1+8/Real.pi))+1
  have hC:0<C:=lt_of_lt_of_le hCn ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨C,hC,?_⟩
  intro p₁ p₀ hp₁ hp₀ hξ₁ hξ₀
  let A:=(‖p₁.2.2‖+‖p₀.2.2‖)*‖p₁.2.2-p₀.2.2‖
  let B:=‖p₀.2.2‖^2*‖shapeCoordinates p₁-shapeCoordinates p₀‖
  have hA:0≤A:=by dsimp only [A];positivity
  have hB:0≤B:=by dsimp only [B];positivity
  change ‖coordinateError p₁-coordinateError p₀‖≤C*(A+B)
  by_cases hclose:|p₁.2.1-p₀.2.1|≤Real.pi/4
  · let θ₀:=(p₁.2.1+p₀.2.1)/2
    have hθ₁:|p₁.2.1-θ₀|≤Real.pi/8:=by
      rw [show p₁.2.1-θ₀=(p₁.2.1-p₀.2.1)/2 from by dsimp only [θ₀];ring,
        abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)]
      linarith only [hclose]
    have hθ₀:|p₀.2.1-θ₀|≤Real.pi/8:=by
      rw [show p₀.2.1-θ₀= -((p₁.2.1-p₀.2.1)/2) from by dsimp only [θ₀];ring,
        abs_neg,abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)]
      linarith only [hclose]
    have hFull:=hNear θ₀ p₁ p₀ hp₁ hp₀ hθ₁ hθ₀ hξ₁ hξ₀
    have hProj:‖coordinateError p₁-coordinateError p₀‖≤Cn*(A+B):=by
      rw [coordinateError_eq θ₀ p₁ hp₁ hθ₁,coordinateError_eq θ₀ p₀ hp₀ hθ₀]
      change ‖(shapeError θ₀ p₁-shapeError θ₀ p₀).1‖≤_
      exact (norm_fst_le _).trans hFull
    exact hProj.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (add_nonneg hA hB))
  · have hFar:Real.pi/4 < |p₁.2.1-p₀.2.1|:=lt_of_not_ge hclose
    have hAbsCoordinate (p:Parameters) (hp:p.1∈smallSaddleBox) (hξ:‖p.2.2‖≤1/16):
        ‖coordinateError p‖≤Ca*‖p.2.2‖^2:=by
      have hθ:|p.2.1-p.2.1|≤Real.pi/8:=by simp only [sub_self,abs_zero];positivity
      exact (norm_fst_le _).trans (hAbs p.2.1 p hp hθ hξ)
    have hTriangle:‖coordinateError p₁-coordinateError p₀‖≤Ca*(‖p₁.2.2‖^2+‖p₀.2.2‖^2):=
      ((norm_sub_le _ _).trans (add_le_add
        (hAbsCoordinate p₁ hp₁ hξ₁) (hAbsCoordinate p₀ hp₀ hξ₀))).trans_eq (by ring)
    have hSquares:‖p₁.2.2‖^2+‖p₀.2.2‖^2≤A+2*‖p₀.2.2‖^2:=by
      have hh:=mul_le_mul_of_nonneg_left (norm_sub_norm_le p₁.2.2 p₀.2.2)
        (add_nonneg (norm_nonneg p₁.2.2) (norm_nonneg p₀.2.2))
      dsimp only [A]
      nlinarith only [hh]
    have hPhase:|p₁.2.1-p₀.2.1|≤‖shapeCoordinates p₁-shapeCoordinates p₀‖:=
      norm_snd_le (shapeCoordinates p₁-shapeCoordinates p₀)
    have hFactor:2≤(8/Real.pi)*‖shapeCoordinates p₁-shapeCoordinates p₀‖:=by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ Real.pi_pos).mpr
      linarith only [hFar,hPhase]
    have hQuiet:2*‖p₀.2.2‖^2≤(8/Real.pi)*B:=
      (mul_le_mul_of_nonneg_right hFactor (sq_nonneg _)).trans_eq (by dsimp only [B];ring)
    have hCn:Ca≤C:=by
      have hh:Ca≤Ca*(1+8/Real.pi):=by
        have hNN:0≤Ca*(8/Real.pi):=mul_nonneg hCa.le (div_nonneg (by norm_num) Real.pi_pos.le)
        nlinarith only [hNN]
      exact hh.trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
    have hCb:Ca*(8/Real.pi)≤C:=by
      have hh:Ca*(8/Real.pi)≤Ca*(1+8/Real.pi):=by linarith only [hCa]
      exact hh.trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
    calc
      _≤Ca*(A+2*‖p₀.2.2‖^2):=hTriangle.trans (mul_le_mul_of_nonneg_left hSquares hCa.le)
      _≤Ca*A+(Ca*(8/Real.pi))*B:=by
        have hh:=mul_le_mul_of_nonneg_left hQuiet hCa.le
        nlinarith only [hh]
      _≤C*A+C*B:=add_le_add (mul_le_mul_of_nonneg_right hCn hA) (mul_le_mul_of_nonneg_right hCb hB)
      _=C*(A+B):=by ring

/-- Exact fine-offset scaling and quiet-square absorption for all A/U/V rows. -/
theorem exists_scaled_bound:∃C:ℝ,0<C ∧ ∀(p₁ p₀:Parameters)(pScale B T A E:ℝ)(ξ:Plane),
    p₁.1∈smallSaddleBox→p₀.1∈smallSaddleBox→‖p₁.2.2‖≤1/16→‖p₀.2.2‖≤1/16→
    0≤pScale→0≤B→0≤T→B≤A→
    p₁.2.2-p₀.2.2=pScale • ξ→‖p₀.2.2‖≤pScale*B*T→pScale^2*B*T≤1→
    ‖shapeCoordinates p₁-shapeCoordinates p₀‖≤E→
    ‖coordinateError p₁-coordinateError p₀‖≤C*(pScale^2*(B*T*‖ξ‖+‖ξ‖^2)+A*T*E):=by
  obtain ⟨Cq,hCq,hQuad⟩:=exists_bound
  refine ⟨2*Cq,by positivity,?_⟩
  intro p₁ p₀ pScale B T A E ξ hp₁ hp₀ hξ₁ hξ₀ hScale hB hT hBA hDelta hQuiet hSmall hShape
  have hA:0≤A:=hB.trans hBA
  have hE:0≤E:=(norm_nonneg _).trans hShape
  have hNormDelta:‖p₁.2.2-p₀.2.2‖=pScale*‖ξ‖:=by
    rw [hDelta,norm_smul,Real.norm_of_nonneg hScale]
  have hXi₁:‖p₁.2.2‖≤pScale*‖ξ‖+pScale*B*T:=by
    have hh:=norm_le_norm_sub_add p₁.2.2 p₀.2.2
    rw [hNormDelta] at hh
    exact hh.trans (add_le_add le_rfl hQuiet)
  have hSum:‖p₁.2.2‖+‖p₀.2.2‖≤pScale*‖ξ‖+2*(pScale*B*T):=by
    linarith only [hXi₁,hQuiet]
  have hFirst:(‖p₁.2.2‖+‖p₀.2.2‖)*‖p₁.2.2-p₀.2.2‖≤
      2*(pScale^2*(B*T*‖ξ‖+‖ξ‖^2)):=by
    rw [hNormDelta]
    apply (mul_le_mul_of_nonneg_right hSum (mul_nonneg hScale (norm_nonneg _))).trans
    have hh:0≤pScale^2*‖ξ‖^2:=mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith only [hh]
  have hQuietSq:‖p₀.2.2‖^2≤(pScale*B*T)^2:=by
    have hh:=mul_le_mul hQuiet hQuiet (norm_nonneg _) (by positivity:0≤pScale*B*T)
    nlinarith only [hh]
  have hPay:(pScale*B*T)^2≤A*T:=by
    calc
      (pScale*B*T)^2=(pScale^2*B*T)*(B*T):=by ring
      _≤1*(B*T):=mul_le_mul_of_nonneg_right hSmall (mul_nonneg hB hT)
      _=B*T:=one_mul _
      _≤A*T:=mul_le_mul_of_nonneg_right hBA hT
  have hSecond:‖p₀.2.2‖^2*‖shapeCoordinates p₁-shapeCoordinates p₀‖≤A*T*E:=
    mul_le_mul (hQuietSq.trans hPay) hShape (norm_nonneg _) (mul_nonneg hA hT)
  apply (hQuad p₁ p₀ hp₁ hp₀ hξ₁ hξ₀).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hFirst hSecond) hCq.le).trans
  have hh:0≤Cq*(A*T*E):=mul_nonneg hCq.le (mul_nonneg (mul_nonneg hA hT) hE)
  nlinarith only [hh]

end EulerLean.Vortex.SourceQuadraticShapeDifference

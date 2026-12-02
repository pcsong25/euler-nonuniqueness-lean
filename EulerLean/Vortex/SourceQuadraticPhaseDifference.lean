import EulerLean.Vortex.SourcePhaseProjection
import EulerLean.Vortex.SourceQuadraticOffsetDifference

/-! Global quadratic-offset phase comparison, source13,47,53--54.
The error is the literal branch-independent angular projection of the actual
axis-field defect. The signed difference is triggered1 minus quiet0, retaining
both Delta-offset and quiet-square weights for ALL real lifted phases. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceQuadraticPhaseDifference
open Set FullChartSmooth OffsetErrors SourcePhaseProjection SourceQuadraticOffsetDifference

/-- The actual phase correction from the nonzero midpoint offset. -/
def phaseError (p:Parameters):ℝ:=
  angular (inverseTuple p)
    (axisVelocity p.2.2 (inverseTuple p).1.1 (inverseTuple p).1.2-
      centralAxisVelocity (inverseTuple p).1.1 (inverseTuple p).1.2)

/-- Any honest local chart gives this SAME scalar; its anchor is fixed. -/
theorem phaseError_eq_shapeError (θ₀:ℝ) (p:Parameters)
    (hp:p.1∈smallSaddleBox) (hθ:|p.2.1-θ₀|≤Real.pi/8):
    phaseError p=(shapeError θ₀ p).2.1:=by
  have hPhys:=LocalChart.inverseTuple_mem_physicalDomain θ₀ p
    (LocalChart.source_box_mem_parameterDomain θ₀ p hp hθ)
  have hDom:=LocalChart.physical_subset_forwardDomain θ₀ hPhys
  rw [phaseError,angular_sub,angular_eq_phase_slot θ₀ _ _ hDom,
    angular_eq_phase_slot θ₀ _ _ hDom,
    fderiv_forward_centralAxisVelocity θ₀ _ hPhys]
  change _=(fderiv ℝ (ForwardChart.forward θ₀) (inverseTuple p)
    (CenteredChart.axesCLM (ConfigurationField.field (inverseConfiguration p)))-
      centralShapeVelocity (inverseTuple p)).2.1
  rw [show CenteredChart.axesCLM (ConfigurationField.field (inverseConfiguration p))=
      axisVelocity p.2.2 (inverseTuple p).1.1 (inverseTuple p).1.2 from axesCLM_field_points _ _ _]
  rfl

/-- Actual full point field minus the isolated coordinate phase rate, no branch choice. -/
theorem phaseError_eq_actual (p:Parameters) (hp:p.1∈smallSaddleBox):
    phaseError p=angular (inverseTuple p)
      (CenteredChart.axesCLM (ConfigurationField.field (inverseConfiguration p)))-
        coordinatePhaseRate p.1:=by
  have hθ:|p.2.1-p.2.1|≤Real.pi/8:=by simp only [sub_self,abs_zero];positivity
  have hParam:=LocalChart.source_box_mem_parameterDomain p.2.1 p hp hθ
  have hPhys:=LocalChart.inverseTuple_mem_physicalDomain p.2.1 p hParam
  have hDom:=LocalChart.physical_subset_forwardDomain p.2.1 hPhys
  have hCoord: (Intrinsic.A (inverseTuple p).1.1 (inverseTuple p).1.2,
      ActualSaddle.U (inverseTuple p).1.1 (inverseTuple p).1.2,
      ActualSaddle.V (inverseTuple p).1.1 (inverseTuple p).1.2)=p.1:=
    congrArg Prod.fst (LocalChart.forward_inverseTuple_of_parameterDomain p.2.1 p hParam)
  have hRate:(centralShapeVelocity (inverseTuple p)).2.1=coordinatePhaseRate p.1:=by
    change -Intrinsic.A _ _/Intrinsic.R _ _^2-
      2*Intrinsic.A _ _*Intrinsic.B _ _^2/(Intrinsic.R _ _^2*Intrinsic.Delta _ _)=_
    rw [actual_phase_eq_coordinatePhaseRate p.2.1 _ hPhys,hCoord]
  rw [phaseError,angular_sub,show CenteredChart.axesCLM
      (ConfigurationField.field (inverseConfiguration p))=
      axisVelocity p.2.2 (inverseTuple p).1.1 (inverseTuple p).1.2 from axesCLM_field_points _ _ _]
  congr 1
  rw [angular_eq_phase_slot p.2.1 _ _ hDom,
    fderiv_forward_centralAxisVelocity p.2.1 _ hPhys,hRate]

/-- One global constant retains the quadratic weights, with no common phase window. -/
theorem exists_bound:∃C:ℝ,0<C ∧ ∀(p₁ p₀:Parameters),
    p₁.1∈smallSaddleBox→p₀.1∈smallSaddleBox→‖p₁.2.2‖≤1/16→‖p₀.2.2‖≤1/16→
    |phaseError p₁-phaseError p₀|≤C*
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
  change |phaseError p₁-phaseError p₀|≤C*(A+B)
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
    have hProj:|phaseError p₁-phaseError p₀|≤Cn*(A+B):=by
      rw [phaseError_eq_shapeError θ₀ p₁ hp₁ hθ₁,phaseError_eq_shapeError θ₀ p₀ hp₀ hθ₀]
      change ‖(shapeError θ₀ p₁-shapeError θ₀ p₀).2.1‖≤_
      exact ((norm_fst_le _).trans (norm_snd_le _)).trans hFull
    exact hProj.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (add_nonneg hA hB))
  · have hFar:Real.pi/4 < |p₁.2.1-p₀.2.1|:=lt_of_not_ge hclose
    have hAbsPhase (p:Parameters) (hp:p.1∈smallSaddleBox) (hξ:‖p.2.2‖≤1/16):
        |phaseError p|≤Ca*‖p.2.2‖^2:=by
      have hθ:|p.2.1-p.2.1|≤Real.pi/8:=by simp only [sub_self,abs_zero];positivity
      rw [phaseError_eq_shapeError p.2.1 p hp hθ]
      change ‖(shapeError p.2.1 p).2.1‖≤_
      exact ((norm_fst_le _).trans (norm_snd_le _)).trans (hAbs p.2.1 p hp hθ hξ)
    have hTriangle:|phaseError p₁-phaseError p₀|≤Ca*(‖p₁.2.2‖^2+‖p₀.2.2‖^2):=
      ((abs_sub _ _).trans (add_le_add (hAbsPhase p₁ hp₁ hξ₁) (hAbsPhase p₀ hp₀ hξ₀))).trans_eq (by ring)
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
    have hQuiet:2*‖p₀.2.2‖^2≤(8/Real.pi)*B:=by
      exact (mul_le_mul_of_nonneg_right hFactor (sq_nonneg _)).trans_eq (by dsimp only [B];ring)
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

end EulerLean.Vortex.SourceQuadraticPhaseDifference

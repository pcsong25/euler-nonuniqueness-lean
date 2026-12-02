import EulerLean.Vortex.SourceQuadraticPhaseDifference

/-! Source54: the quadratic phase defect after the genuine fine offset scaling.
This is a static scalar/state estimate; actual hierarchy growth and smallness
must be proved by its closed Euler consumer. The quiet-square factor is paid
only by the displayed small coefficient, with ALL real phases retained. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceScaledQuadraticPhaseDifference
open Set FullChartSmooth SourcePhaseProjection SourceQuadraticPhaseDifference SourceQuadraticOffsetDifference

/-- One constant before every state and scale; exact quiet-square absorption. -/
theorem exists_bound:∃C:ℝ,0<C ∧ ∀(p₁ p₀:Parameters)(pScale B T A E:ℝ)(ξ:Plane),
    p₁.1∈smallSaddleBox→p₀.1∈smallSaddleBox→‖p₁.2.2‖≤1/16→‖p₀.2.2‖≤1/16→
    0≤pScale→0≤B→0≤T→B≤A→
    p₁.2.2-p₀.2.2=pScale • ξ→‖p₀.2.2‖≤pScale*B*T→pScale^2*B*T≤1→
    ‖shapeCoordinates p₁-shapeCoordinates p₀‖≤E→
    |phaseError p₁-phaseError p₀|≤C*(pScale^2*(B*T*‖ξ‖+‖ξ‖^2)+A*T*E):=by
  obtain ⟨Cq,hCq,hQuad⟩:=SourceQuadraticPhaseDifference.exists_bound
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

end EulerLean.Vortex.SourceScaledQuadraticPhaseDifference

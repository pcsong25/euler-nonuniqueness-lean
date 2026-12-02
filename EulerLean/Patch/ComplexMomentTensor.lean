import EulerLean.Patch.CanonicalComplexSecondMomentC1
import EulerLean.Vortex.ReceiverCoefficient

/-!
# The actual signed density tensor and its complex anisotropic moment

Source PDF17--18,43--44,48. The tensor is the genuine Bochner integral
of the real rank-one outer product (x-b) tensor (x-b), with an arbitrary
signed density. Actual Top membership and an AE finite carrier prove
BOTH operator-valued tensor and complex-square weighted integrability
BEFORE evaluation/projection commute with the integrals. No positivity,
unit mass, zero impulse, phase or isolated point-vortex orbit is assumed.

The tensor is symmetric and its trace-free coefficient is EXACTLY the
conjugate of the original signed complex square moment, including every
patch covariance. Consequently the manuscript's HALF actual third-
derivative kernel contraction equals the true anti-linear operator and
has norm 3*abs(complex moment)/abs(displacement)^4. The isotropic trace
cancels in this genuine contraction; no bound on the unsigned second
moment is substituted for the signed anisotropic moment.

This is an exact static conversion for arbitrary fixed b, not a far-field
Taylor remainder, moment-growth estimate, zero-current-impulse claim,
moving-center law, or full smaller-index estimate(5.14).
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ComplexMomentTensor
open Set Filter MeasureTheory Euler Vortex.SignedMoment Vortex.RemoteGradient KernelGradient
open scoped ENNReal

def tensorMoment (ω:Plane→ℝ) (b:Plane) : Plane→L[ℝ]Plane :=
  ∫x:Plane,ω x • tensor (x-b) (x-b)

theorem tensor_square (z:Plane) : tensor z z 1+Complex.I*tensor z z Complex.I=z^2 := by
  apply Complex.ext <;> simp [tensor_apply,Complex.inner,Complex.mul_re,Complex.mul_im,
    Complex.real_smul,pow_two]
  all_goals ring

theorem data {ω:Plane→ℝ} (hTop:MemLp ω ⊤ volume) {R:ℝ}
    (hs:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall 0 R→ω x=0) (b:Plane) :
    Integrable (fun x:Plane=>ω x • tensor (x-b) (x-b)) volume ∧
    Integrable (fun x:Plane=>ω x • (x-b)^2) volume ∧
    (tensorMoment ω b Complex.I).re=(tensorMoment ω b 1).im ∧
    momentCoefficient (tensorMoment ω b)=star (∫x:Plane,ω x • (x-b)^2) := by
  have hc : Continuous (fun x:Plane=>tensor (x-b) (x-b)) := by
    unfold tensor
    exact ((InnerProductSpace.rankOne ℝ).continuous.comp (continuous_id.sub continuous_const)).clm_apply
      (continuous_id.sub continuous_const)
  have hI:=CenteredDensityEstimate.integrable_weighted hTop hs hc.continuousOn
  have hM : Integrable (fun x:Plane=>ω x • (x-b)^2) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs
    ((continuous_id.sub continuous_const).pow 2).continuousOn
  have hEval (v:Plane) : tensorMoment ω b v=∫x:Plane,ω x • tensor (x-b) (x-b) v := by
    rw [tensorMoment,ContinuousLinearMap.integral_apply hI]
    rfl
  have hEvalI (v:Plane) : Integrable (fun x:Plane=>ω x • tensor (x-b) (x-b) v) volume := by
    exact ((ContinuousLinearMap.apply ℝ Plane v).integrable_comp hI).congr
      (Eventually.of_forall fun _=>rfl)
  have hSym : (tensorMoment ω b Complex.I).re=(tensorMoment ω b 1).im := by
    rw [hEval,hEval]
    calc
      _=∫x:Plane,(ω x • tensor (x-b) (x-b) Complex.I).re :=
        (Complex.reCLM.integral_comp_comm (hEvalI Complex.I)).symm
      _=∫x:Plane,(ω x • tensor (x-b) (x-b) 1).im := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul]
        congr 1
        simp [tensor_apply,Complex.inner,Complex.mul_re,Complex.mul_im,Complex.real_smul]
        ring
      _=_ := Complex.imCLM.integral_comp_comm (hEvalI 1)
  have hSquare : tensorMoment ω b 1+Complex.I*tensorMoment ω b Complex.I=
      ∫x:Plane,ω x • (x-b)^2 := by
    rw [hEval,hEval,←integral_const_mul,←integral_add
      (hEvalI 1)
      ((hEvalI Complex.I).const_mul Complex.I)]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [mul_smul_comm]
    rw [←smul_add,tensor_square]
  refine ⟨hI,hM,hSym,?_⟩
  rw [←hSquare]
  apply Complex.ext <;> simp [momentCoefficient,Complex.mul_re,Complex.mul_im,hSym] <;> ring

theorem contraction_eq {ω:Plane→ℝ} (hTop:MemLp ω ⊤ volume) {R:ℝ}
    (hs:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall 0 R→ω y=0)
    (b:Plane) {x:Plane} (hx:x≠0) :
    thirdContraction x (tensorMoment ω b)=
      antiLinear (-3*Complex.I*star (∫y:Plane,ω y • (y-b)^2)/(star x)^4) := by
  have hd:=data hTop hs b
  rw [thirdContraction_eq_leading hx _ hd.2.2.1,leading,hd.2.2.2]

theorem contraction_norm {ω:Plane→ℝ} (hTop:MemLp ω ⊤ volume) {R:ℝ}
    (hs:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall 0 R→ω y=0)
    (b:Plane) {x:Plane} (hx:x≠0) :
    ‖thirdContraction x (tensorMoment ω b)‖=
      3*‖∫y:Plane,ω y • (y-b)^2‖/‖x‖^4 := by
  rw [contraction_eq hTop hs b hx,norm_antiLinear]
  simp only [norm_div,norm_mul,norm_pow,norm_star,Complex.norm_I,mul_one]
  norm_num

end EulerLean.Patch.ComplexMomentTensor

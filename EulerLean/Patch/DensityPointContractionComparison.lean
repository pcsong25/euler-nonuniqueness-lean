import EulerLean.Patch.ComplexMomentTensor
import EulerLean.Vortex.RefinedRemoteGradient

/-! Exact actual-density versus point-model quadrupole comparison.
Printed17--18,43--44: anisotropic complex moment controls the genuine
HALF real third-derivative contraction. Full tensor error, actual field
Taylor remainder, physical scaling and stage production are separate.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.DensityPointContractionComparisonHelper
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open SignedMoment RemoteGradient KernelGradient ComplexMomentTensor
open scoped ENNReal

private theorem point_coefficient (z:Configuration):
    momentCoefficient (secondMoment z)=star (∑i:Fin 4,strength i • (z i)^2):=by
  rw [momentCoefficient_secondMoment]
  simp [Fin.sum_univ_succ,strength,star_add,star_pow]
  ring

theorem density_point_contraction
    {ω:Plane→ℝ} (hTop:MemLp ω ⊤ volume) {R:ℝ}
    (hs:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall 0 R→ω y=0)
    (b:Plane) (Γ:ℝ) (z:Configuration) {x:Plane} (hx:x≠0):
    let M:=∫y:Plane,ω y • (y-b)^2
    let Q:=Γ • (∑i:Fin 4,strength i • (z i)^2)
    Integrable (fun y:Plane=>ω y • tensor (y-b) (y-b)) volume ∧
    Integrable (fun y:Plane=>ω y • (y-b)^2) volume ∧
    (tensorMoment ω b Complex.I).re=(tensorMoment ω b 1).im ∧
    momentCoefficient (tensorMoment ω b)=star M ∧
    ‖thirdContraction x (tensorMoment ω b)-thirdContraction x (Γ • secondMoment z)‖=
      3*‖M-Q‖/‖x‖^4:=by
  dsimp only
  have hData:=ComplexMomentTensor.data hTop hs b
  refine ⟨hData.1,hData.2.1,hData.2.2.1,hData.2.2.2,?_⟩
  have hPoint:thirdContraction x (Γ • secondMoment z)=
      antiLinear (-3*Complex.I*star (Γ • (∑i:Fin 4,strength i • (z i)^2))/(star x)^4):=by
    rw [thirdContraction_real_smul,thirdContraction_secondMoment hx,leading,point_coefficient]
    ext v
    simp [antiLinear_apply,Complex.real_smul]
    ring
  rw [ComplexMomentTensor.contraction_eq hTop hs b hx,hPoint,←antiLinear_sub,norm_antiLinear]
  have hId:(-3*Complex.I*star (∫y:Plane,ω y • (y-b)^2)/(star x)^4)-
      (-3*Complex.I*star (Γ • (∑i:Fin 4,strength i • (z i)^2))/(star x)^4)=
      -3*Complex.I*star ((∫y:Plane,ω y • (y-b)^2)-
        Γ • (∑i:Fin 4,strength i • (z i)^2))/(star x)^4:=by
    rw [star_sub]
    ring
  rw [hId]
  simp only [norm_div,norm_mul,norm_pow,norm_star,Complex.norm_I,mul_one]
  norm_num

end EulerLean.Patch.DensityPointContractionComparisonHelper

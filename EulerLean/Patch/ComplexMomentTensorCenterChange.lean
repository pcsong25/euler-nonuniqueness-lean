import EulerLean.Patch.ComplexMomentTensor
import EulerLean.Patch.CanonicalComplexMomentCenterChangeC1

/-!
# Actual quadrupole contraction change with the generated signed impulse

Source PDF43--44. The true neutral density tensor about a new center has
an actual kernel-contracted correction determined by its GENERATED signed
impulse. Genuine weighted first/both-square/tensor integrability is proved
by the existing actual producers before the center-change and contraction
identities are combined. No current impulse is assumed zero.

At the SAME nonzero observation displacement x, the correction is exactly
antiLinear(6*i*conj(c-b)*conj(I)/conj(x)^4). Its true operator norm is
6*abs(c-b)*abs(I)/abs(x)^4. The factor6 and positive i follow from the
negative2 center-change factor and the negative3i HALF actual third-kernel
contraction. This retains the source's impulse term, with no unsigned
moment substitute or assigned tensor field.

This static identity changes the moment center only. It does not move the
kernel expansion point or estimate that separate displacement error. No
time/phase reset, impulse-growth bound or full(5.14) is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ComplexMomentTensorCenterChange
open Set Filter MeasureTheory Euler ComplexMomentTensor CanonicalComplexMomentCenterChangeC1
open Vortex.RemoteGradient KernelGradient
open scoped ENNReal

theorem contraction_shift {ω:Plane→ℝ} (h1:Integrable ω volume) (hTop:MemLp ω ⊤ volume)
    {R:ℝ} (hs:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall 0 R→ω y=0)
    (hmass:(∫y:Plane,ω y)=0) (b c:Plane) {x:Plane} (hx:x≠0) :
    thirdContraction x (tensorMoment ω c)-thirdContraction x (tensorMoment ω b)=
      antiLinear (6*Complex.I*star (c-b)*star (∫y:Plane,ω y • y)/(star x)^4) := by
  have hChange:=(neutral_center_change h1 hTop hs hmass b c).2.2.2
  rw [contraction_eq hTop hs c hx,contraction_eq hTop hs b hx,←antiLinear_sub,hChange]
  congr 1
  simp only [star_sub,star_mul,star_ofNat]
  ring

theorem contraction_shift_norm {ω:Plane→ℝ} (h1:Integrable ω volume) (hTop:MemLp ω ⊤ volume)
    {R:ℝ} (hs:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall 0 R→ω y=0)
    (hmass:(∫y:Plane,ω y)=0) (b c:Plane) {x:Plane} (hx:x≠0) :
    ‖thirdContraction x (tensorMoment ω c)-thirdContraction x (tensorMoment ω b)‖=
      6*‖c-b‖*‖∫y:Plane,ω y • y‖/‖x‖^4 := by
  rw [contraction_shift h1 hTop hs hmass b c hx,norm_antiLinear]
  simp only [norm_div,norm_mul,norm_pow,norm_star,Complex.norm_I,mul_one]
  norm_num

end EulerLean.Patch.ComplexMomentTensorCenterChange

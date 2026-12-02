/-
Actual modewise variation bound for the circular operator, sourcePDF83/87.
The true exponential integrating factor cancels the original imaginary
frequency in an actual coefficient ODE. Its norm is exactly one for every
real epsilon and every mode. Genuine continuity through BOTH endpoints,
interior HasDerivAt and a genuinely interval-integrable majorant suffice
for the PRIMARY derivative-integral displacement theorem. No endpoint
jets, generator certificate, integral representation or desired energy
inequality is supplied as an input.

This is the generic modewise calculus step. Actual contour/forcing jets
must discharge its ODE premise. It does not prove the moving-radius
nonlinear dissipative estimate, uniform deformation/lifetime, or the
same-starting-disk proportional bound of Lemma3.4.
-/
import EulerLean.Patch.CircularMultiplier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

noncomputable section
namespace EulerLean.Patch.CircularModeVariation
open Set Filter MeasureTheory CircularMultiplier
open scoped Topology

def rotated (ε:ℝ) (m:ℤ) (z:ℝ→ℂ) (t:ℝ):ℂ:=
  Complex.exp ((-(t:ℂ))*frequency ε m)*z t

theorem norm_rotated (ε:ℝ) (m:ℤ) (z:ℝ→ℂ) (t:ℝ):‖rotated ε m z t‖=‖z t‖ := by
  simpa only [rotated,evolution,Complex.ofReal_neg] using norm_evolution ε (-t) (fun _:ℤ=>z t) m

theorem hasDerivAt_rotated {ε t:ℝ} {m:ℤ} {z F:ℝ→ℂ}
    (hz:HasDerivAt z (frequency ε m*z t+F t) t):
    HasDerivAt (rotated ε m z) (Complex.exp ((-(t:ℂ))*frequency ε m)*F t) t := by
  have he:=((((hasDerivAt_id t).ofReal_comp).neg).mul_const (frequency ε m)).cexp
  have hh:=he.mul hz
  convert! hh using 1
  simp only [Pi.neg_apply,id_eq,Complex.ofReal_one,neg_mul,one_mul]
  ring

theorem norm_le_initial_add_integral {ε T:ℝ} {m:ℤ} {z F:ℝ→ℂ} {B:ℝ→ℝ}
    (hT:0≤T) (hz:ContinuousOn z (Icc 0 T))
    (hD:∀s∈Ioo (0:ℝ) T,HasDerivAt z (frequency ε m*z s+F s) s)
    (hB:∀s∈Ioo (0:ℝ) T,‖F s‖≤B s) (hI:IntervalIntegrable B volume 0 T):
    ‖z T‖≤‖z 0‖+∫s in 0..T,B s := by
  have hExp:Continuous (fun s:ℝ=>Complex.exp ((-(s:ℂ))*frequency ε m)):=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul_const (frequency ε m))
  have hC:ContinuousOn (rotated ε m z) (Icc 0 T):=hExp.continuousOn.mul hz
  have hDeriv (s:ℝ) (hs:s∈Ioo (0:ℝ) T):=
    hasDerivAt_rotated (hD s hs)
  have hbound:∀ᵐs∂(volume:Measure ℝ),s∈Ioo (0:ℝ) T→‖deriv (rotated ε m z) s‖≤B s:=by
    exact Eventually.of_forall (fun s hs=>by
      rw [(hDeriv s hs).deriv]
      have hn:‖Complex.exp ((-(s:ℂ))*frequency ε m)*F s‖=‖F s‖:=by
        simpa only [evolution,Complex.ofReal_neg] using norm_evolution ε (-s) (fun _:ℤ=>F s) m
      rw [hn]
      exact hB s hs)
  have hh:=norm_sub_le_integral_of_norm_deriv_le_of_le hT hC
    (fun s hs=>(hDeriv s hs).differentiableAt.differentiableWithinAt) hbound hI
  have htri:=norm_le_norm_sub_add (rotated ε m z T) (rotated ε m z 0)
  rw [norm_rotated,norm_rotated] at htri
  linarith

end EulerLean.Patch.CircularModeVariation

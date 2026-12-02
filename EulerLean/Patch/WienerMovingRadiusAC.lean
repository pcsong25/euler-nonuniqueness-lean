/-
Actual finite moving-radius energy for AC paths, sourcePDF86--87.
Reuses the proved physical imaginary-frequency cancellation, moving
analytic-weight derivative and high-mode2/3 dissipation from
WienerMovingRadiusRate. Actual coefficient AC gives genuine norm AC,
finite energy AC and primary AE norm differentiability. Only INTERIOR
AE coefficient ODE identities are needed; endpoint derivative or closed
C1 extension assumptions are not inserted into the constructed paths.

True weighted second-order integrability follows from actual coefficient
continuity and finite sums. Genuine forcing integrability and scalar AC
FTC then yield the integrated dissipation bound. No energy inequality,
norm derivative, Duhamel representation or desired PDE is an input.
This calculus step still needs the actual source coefficient equations
and exterior/self forcing estimates for its nonlinear application. It
asserts no uniform source lifetime or same-disk proportional comparison.
-/
import EulerLean.Patch.WienerMovingRadiusRate
import EulerLean.Foundation.LogDistanceAC

noncomputable section
namespace EulerLean.Patch.WienerMovingRadiusAC
open Set Filter MeasureTheory CircularMultiplier WienerMovingRadiusRate
open scoped Topology

theorem energy_ac (s:Finset ℤ) {z:ℤ→ℝ→ℂ} (ρ₀ v a b:ℝ)
    (hz:∀m∈s,AbsolutelyContinuousOnInterval (z m) a b):
    AbsolutelyContinuousOnInterval (fun t=>energy s (ρ₀-v*t) (fun m=>z m t)) a b := by
  have hterm (m:ℤ) (hm:m∈s):AbsolutelyContinuousOnInterval
      (fun t=>weight (ρ₀-v*t) 1 m*‖z m t‖) a b:=by
    have hw:ContDiff ℝ 1 (fun t=>weight (ρ₀-v*t) 1 m):=by
      unfold weight
      simp only [pow_one]
      fun_prop
    exact hw.contDiffOn.absolutelyContinuousOnInterval.fun_mul (LogDistanceAC.absolutelyContinuous_norm (hz m hm))
  have hsum (q:Finset ℤ) (hq:q⊆s):AbsolutelyContinuousOnInterval
      (fun t=>energy q (ρ₀-v*t) (fun m=>z m t)) a b:=by
    induction q using Finset.induction_on with
    | empty=>
      simpa only [energy,Finset.sum_empty] using
        (contDiff_const:ContDiff ℝ 1 (fun _:ℝ=>(0:ℝ))).contDiffOn.absolutelyContinuousOnInterval
    | @insert m q hm ih=>
      have hr:=ih (fun j hj=>hq (Finset.mem_insert_of_mem hj))
      convert! (hterm m (hq (Finset.mem_insert_self m q))).add hr using 1
      funext t
      simp only [energy,Finset.sum_insert hm,Pi.add_apply]
  exact hsum s (fun _ h=>h)

theorem ae_energy_deriv_le (s:Finset ℤ) (hhigh:∀m∈s,2≤|(m:ℝ)|)
    {z F:ℤ→ℝ→ℂ} {ω:ℤ→ℝ} {ρ₀ v a b:ℝ} (hab:a≤b) (hv:0≤v)
    (hz:∀m∈s,AbsolutelyContinuousOnInterval (z m) a b)
    (hD:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo a b)),∀m∈s,
      HasDerivAt (z m) ((Complex.I*(ω m:ℂ))*z m t+F m t) t):
    ∀ᵐt∂((volume:Measure ℝ).restrict (Ioo a b)),
      deriv (fun u=>energy s (ρ₀-v*u) (fun m=>z m u)) t≤
        -(2/3:ℝ)*v*(∑m∈s,weight (ρ₀-v*t) 2 m*‖z m t‖)+energy s (ρ₀-v*t) (fun m=>F m t) := by
  have hn:∀ᵐt∂(volume:Measure ℝ),∀m∈s,t∈uIcc a b→DifferentiableAt ℝ (fun u=>‖z m u‖) t:=
    (eventually_all_finset s).mpr (fun m hm=>(LogDistanceAC.absolutelyContinuous_norm (hz m hm)).ae_differentiableAt)
  filter_upwards [hn.filter_mono (ae_mono Measure.restrict_le_self),hD,
    ae_restrict_mem measurableSet_Ioo] with t ht hd htab
  apply finite_energy_second_order s hhigh hv hd
  intro m hm
  exact ht m hm (by simpa only [uIcc_of_le hab] using Ioo_subset_Icc_self htab)

theorem integrated_dissipation (s:Finset ℤ) (hhigh:∀m∈s,2≤|(m:ℝ)|)
    {z F:ℤ→ℝ→ℂ} {ω:ℤ→ℝ} {ρ₀ v a b:ℝ} (hab:a≤b) (hv:0≤v)
    (hz:∀m∈s,AbsolutelyContinuousOnInterval (z m) a b)
    (hD:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo a b)),∀m∈s,
      HasDerivAt (z m) ((Complex.I*(ω m:ℂ))*z m t+F m t) t)
    (hF:IntervalIntegrable (fun t=>energy s (ρ₀-v*t) (fun m=>F m t)) volume a b):
    energy s (ρ₀-v*b) (fun m=>z m b)+
      ((2/3:ℝ)*v)*(∫t in a..b,∑m∈s,weight (ρ₀-v*t) 2 m*‖z m t‖)≤
        energy s (ρ₀-v*a) (fun m=>z m a)+∫t in a..b,energy s (ρ₀-v*t) (fun m=>F m t) := by
  have hE:=energy_ac s ρ₀ v a b hz
  have hDC:ContinuousOn (fun t=>∑m∈s,weight (ρ₀-v*t) 2 m*‖z m t‖) (Icc a b):=by
    apply continuousOn_finsetSum
    intro m hm
    have hw:Continuous (fun t:ℝ=>weight (ρ₀-v*t) 2 m):=by
      unfold weight
      fun_prop
    have hzC:ContinuousOn (z m) (Icc a b):=by
      simpa only [uIcc_of_le hab] using (hz m hm).continuousOn
    exact hw.continuousOn.mul hzC.norm
  have hDI:IntervalIntegrable (fun t=>∑m∈s,weight (ρ₀-v*t) 2 m*‖z m t‖) volume a b:=
    hDC.intervalIntegrable_of_Icc hab
  have hRate:=ae_energy_deriv_le s hhigh (ρ₀:=ρ₀) hab hv hz hD
  have hRateC:∀ᵐt∂((volume:Measure ℝ).restrict (Icc a b)),
      deriv (fun u=>energy s (ρ₀-v*u) (fun m=>z m u)) t≤
        -(2/3:ℝ)*v*(∑m∈s,weight (ρ₀-v*t) 2 m*‖z m t‖)+energy s (ρ₀-v*t) (fun m=>F m t):=by
    simpa only [Measure.restrict_congr_set Ioo_ae_eq_Icc] using hRate
  have hInt:=intervalIntegral.integral_mono_ae_restrict hab hE.intervalIntegrable_deriv
    ((hDI.const_mul (-(2/3:ℝ)*v)).add hF) hRateC
  rw [hE.integral_deriv_eq_sub,intervalIntegral.integral_add (hDI.const_mul _) hF,
    intervalIntegral.integral_const_mul] at hInt
  linarith

end EulerLean.Patch.WienerMovingRadiusAC

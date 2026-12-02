/-
Actual integrated finite moving-radius energy, source PDF87.
All forcing jets and closed coefficient continuity are derived along the
ORIGINAL material centroid from the true local exterior and center ODE.
Genuine interval integrability of corrected derivatives then identifies
q=deriv(z)-Lz. Thus every true remainder row and its finite weighted norm
are integrable BEFORE the scalar AC fundamental theorem is applied.
The result is the actual finite integrated energy plus high-mode2/3
weighted second-order dissipation, with the source imaginary phase.
No forcing-integrability, AC, energy inequality or desired rate is an
input. The original coefficient ODE and moment/center identities remain
explicit already-proved material-factory intermediates. Only genuine
compact INTERIOR intervals are used; endpoint passage, infinite Fourier
summation, nonlinear absorption and uniform continuation remain separate.
-/
import EulerLean.Patch.MaterialForcingDerivativeIntegral

noncomputable section
namespace EulerLean.Patch.MaterialCorrectedIntegral
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier MaterialCorrectedDynamics
open scoped Topology
local notation "E"=>Space ℤ

section Source
variable {ρ η ε T:ℝ} (hρ:0<ρ) (hρmax:ρ≤1/4) (hT:0<T) (hη:0<η) (hε:ε^2=1)
variable {g:ℝ→E} {c:ℝ→Plane} {μ:ℝ→Plane→ℝ}
variable (hg:ContinuousOn g (Icc 0 T)) (hgD:ContDiffOn ℝ 1 g (Ioo 0 T)) (hc:ContinuousOn c (Icc 0 T))
variable (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖≤1/1024)
variable (hReal:∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
variable (hHigh:∀s∈Icc (0:ℝ) T,WienerProjections.low (g s)=0)
variable (hg2:∀s∈Icc (0:ℝ) T,Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g s) m‖))
variable {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) Pe) (hcPe:HasCompactSupport Pe)
variable {V:ℝ→Plane→Plane}
variable (he:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),
  StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x)
variable (hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • RadialExteriorOperator.mean η (V (η^2*s)) (c s)
  (WienerAreaChartGeometry.radialCoefficients hρ.le (g s))) s)
variable (hMoment:∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
  MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2))
variable {U:Set (ℝ×Plane)} (hU:IsOpen U) (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
variable (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
variable (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
variable {R A M:ℝ} (hR:0<R) (hηR:η≤R/4) (hM:0≤M)
variable (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
  (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
variable (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A)
variable (hMat:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖MaterialStreamHessian.materialJacobian (Function.uncurry V) (deriv (MaterialDiskForcingTime.firstMoment μ) τ)
    (τ,MaterialDiskForcingTime.firstMoment μ τ+z)‖≤M)
variable (hODE:∀s∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun t=>coefficients (weight ρ 1) (g t) m)
  (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g s)) m+
    ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g s) m+
    WienerSourceNormalRate.forcing hρ.le η (V (η^2*s)) (c s) (g s) m else 0) s)
include hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2 hPe hcPe he hCD hMoment
include hU hV hDiv hCurl hR hηR hM hTube hA hMat hODE

theorem source_remainder_integrable {a b ρ₀ v:ℝ} (hsub:uIcc a b⊆Ioo (0:ℝ) T):
    (∀m:ℤ,IntervalIntegrable (fun t=>remainder hρ.le η ε g c V μ t m) volume a b) ∧
    ∀s:Finset ℤ,IntervalIntegrable
      (fun t=>WienerMovingRadiusRate.energy s (ρ₀-v*t) (remainder hρ.le η ε g c V μ t)) volume a b := by
  have hActual:=MaterialCorrectedDynamics.actual_equation_and_ac hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hPe hcPe he hCD hMoment hU hV hDiv hCurl hR hηR hM hTube hA hMat hODE
  have hJets:=MaterialDiskForcingTime.source_derivative_bound hρ hT.le hη hg hc hsmall hReal hHigh
    hPe hcPe he hCD hMoment hU hV hDiv hCurl hR hηR hρmax hTube hA (fun _=>M) hMat
  have hM0:0≤(4*DiskForcingCoefficients.boundConstant)*η^4*M:=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) DiskForcingCoefficients.boundConstant_pos.le)
      (by positivity)) hM
  have hForceC:=MaterialForcingAC.continuousOn_forcing hη hc hMoment hPe he
  have hRow (m:ℤ):IntervalIntegrable (fun t=>remainder hρ.le η ε g c V μ t m) volume a b:=
    MaterialForcingDerivativeIntegral.remainder_intervalIntegrable hρ.le hT hM0 hgD hForceC hJets hActual.1 hsub m
  refine ⟨hRow,?_⟩
  have hterm (m:ℤ):IntervalIntegrable
      (fun t=>weight (ρ₀-v*t) 1 m*‖remainder hρ.le η ε g c V μ t m‖) volume a b:=by
    have hw:ContinuousOn (fun t:ℝ=>weight (ρ₀-v*t) 1 m) (uIcc a b):=by
      unfold weight
      fun_prop
    exact (hRow m).norm.continuousOn_mul hw
  intro s
  induction s using Finset.induction_on with
  | empty=>simpa only [WienerMovingRadiusRate.energy,Finset.sum_empty] using (intervalIntegrable_const (c:=(0:ℝ)))
  | @insert m q hm ih=>
    convert! (hterm m).add ih using 1
    funext t
    simp only [WienerMovingRadiusRate.energy,Finset.sum_insert hm]

theorem source_integrated_dissipation (s:Finset ℤ) (hhigh:∀m∈s,2≤|(m:ℝ)|)
    {a b ρ₀ v:ℝ} (hab:a≤b) (hv:0≤v) (hsub:uIcc a b⊆Ioo (0:ℝ) T):
    WienerMovingRadiusRate.energy s (ρ₀-v*b) (state ρ η ε g V μ b)+
      ((2/3:ℝ)*v)*(∫t in a..b,∑m∈s,weight (ρ₀-v*t) 2 m*‖state ρ η ε g V μ t m‖)≤
    WienerMovingRadiusRate.energy s (ρ₀-v*a) (state ρ η ε g V μ a)+
      ∫t in a..b,WienerMovingRadiusRate.energy s (ρ₀-v*t) (remainder hρ.le η ε g c V μ t) := by
  have hActual:=MaterialCorrectedDynamics.actual_equation_and_ac hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hPe hcPe he hCD hMoment hU hV hDiv hCurl hR hηR hM hTube hA hMat hODE
  have hFI:=(source_remainder_integrable hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hPe hcPe he hCD hMoment hU hV hDiv hCurl hR hηR hM hTube hA hMat hODE (ρ₀:=ρ₀) (v:=v) hsub).2 s
  apply WienerMovingRadiusAC.integrated_dissipation (ω:=fun m=>-ε*((m:ℝ)-(m.sign:ℝ)))
    s hhigh hab hv (fun m _=>hActual.2 a b hsub m) ?_ hFI
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  intro m hm
  have htT:t∈Ioo (0:ℝ) T:=hsub (by simpa only [uIcc_of_le hab] using Ioo_subset_Icc_self ht)
  have hD:=hActual.1 t htT m
  have hFreq:frequency ε m=Complex.I*((-ε*((m:ℝ)-(m.sign:ℝ)):ℝ):ℂ):=by
    simp only [frequency,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_sub]
    ring
  simpa only [CircularMultiplier.diagonal,hFreq] using hD

end Source
end EulerLean.Patch.MaterialCorrectedIntegral

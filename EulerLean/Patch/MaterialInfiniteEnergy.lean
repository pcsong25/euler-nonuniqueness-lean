/-
The actual full-Wiener integrated energy on genuine compact interior
intervals, source PDF87. Original source contour/centroid/moment outputs
are retained. A STRICT analytic gap derives all weighted summability and
uniform point bounds. Actual corrected coefficient AC and actual row
integrability give measurability before dominated full-norm integration.
The literal high-mode zeros, true finite inequalities and actual full
integrability precede the finite-to-infinite limit. No energy law,
full-norm integrability or forcing jet is an input. Endpoint passage and
uniform nonlinear continuation are not claimed.
-/
import EulerLean.Patch.MaterialMovingWienerBounds
import EulerLean.Patch.WienerInfiniteEnergy

noncomputable section
namespace EulerLean.Patch.MaterialInfiniteEnergy
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier WienerProjections
open MaterialCorrectedDynamics WienerFiniteHighBand
open scoped Topology
local notation "E"=>Space ℤ

theorem low_modes {ρ η ε:ℝ} (hρ:0≤ρ) (g:ℝ→E) (c:ℝ→Plane)
    (V:ℝ→Plane→Plane) (μ:ℝ→Plane→ℝ) (s:ℝ) (hHigh:low (g s)=0):
    ∀m:ℤ,|(m:ℝ)|<2→state ρ η ε g V μ s m=0 ∧ remainder hρ η ε g c V μ s m=0:=by
  intro m hm
  have hn:¬2≤|(m:ℝ)|:=not_le.mpr hm
  have hmem:m∉lowSetᶜ:=fun h=>hn ((mem_high_iff m).mp h)
  have hlow:m∈lowSet:=by simpa only [mem_compl_iff,not_not] using hmem
  have hh:high (g s)=g s:=by simpa only [hHigh,zero_add] using low_add_high (g s)
  have hz:=coefficients_high (weight ρ 1) (g s) m
  rw [hh,if_neg hn] at hz
  constructor
  · simp only [state,CircularForcingCorrection.state,Pi.add_apply,inverse,if_neg hn,hz,add_zero]
  · simp only [remainder,WienerActualForcingCorrection.residual,WienerActualForcingCorrection.change,
      Pi.add_apply,ChartAreaNormalRemainder.reduced_low_zero hρ ε (g s) m hlow,
      ChartAreaNormalRemainder.highCoefficients,indicator_of_notMem hmem,inverse,if_neg hn,add_zero]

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
variable {R A M:ℝ} (hA0:0≤A) (hR:0<R) (hηR:η≤R/4) (hM:0≤M)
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
include hA0 hU hV hDiv hCurl hR hηR hM hTube hA hMat hODE

theorem source_integrated_dissipation {a b ρ₀ v βmax:ℝ} (hab:a≤b) (hv:0≤v)
    (hsub:uIcc a b⊆Ioo (0:ℝ) T) (hgap:βmax<ρ)
    (hrange:∀t∈uIcc a b,0≤ρ₀-v*t ∧ ρ₀-v*t≤βmax):
    IntervalIntegrable (fun t=>wienerNorm (ρ₀-v*t) 2 (state ρ η ε g V μ t)) volume a b ∧
    IntervalIntegrable (fun t=>wienerNorm (ρ₀-v*t) 1 (remainder hρ.le η ε g c V μ t)) volume a b ∧
    wienerNorm (ρ₀-v*b) 1 (state ρ η ε g V μ b)+
      ((2/3:ℝ)*v)*(∫t in a..b,wienerNorm (ρ₀-v*t) 2 (state ρ η ε g V μ t))≤
      wienerNorm (ρ₀-v*a) 1 (state ρ η ε g V μ a)+
        ∫t in a..b,wienerNorm (ρ₀-v*t) 1 (remainder hρ.le η ε g c V μ t):=by
  have hActual:=MaterialCorrectedDynamics.actual_equation_and_ac hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hPe hcPe he hCD hMoment hU hV hDiv hCurl hR hηR hM hTube hA hMat hODE
  have hRI:=MaterialCorrectedIntegral.source_remainder_integrable hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hPe hcPe he hCD hMoment hU hV hDiv hCurl hR hηR hM hTube hA hMat hODE (ρ₀:=ρ₀) (v:=v) hsub
  have hBounds (t:ℝ) (ht:t∈uIcc a b):=MaterialMovingWienerBounds.source_bounds hρ hρmax hT.le hη hε
    hg hc hsmall hReal hHigh hPe hcPe he hCD hMoment hU hV hDiv hCurl hA0 hR hηR hTube hA hMat
    (hrange t ht).1 (hrange t ht).2 hgap (hsub ht)
  have hzI (m:ℤ):IntervalIntegrable (fun t=>state ρ η ε g V μ t m) volume a b:=
    (hActual.2 a b hsub m).continuousOn.intervalIntegrable
  have hDfull:IntervalIntegrable (fun t=>wienerNorm (ρ₀-v*t) 2 (state ρ η ε g V μ t)) volume a b:=by
    apply WienerInfiniteEnergy.wiener_norm_intervalIntegrable (M:=MaterialMovingWienerBounds.stateCap βmax ρ A η)
      (fun t=>ρ₀-v*t) (by fun_prop) 2 (state ρ η ε g V μ)
      (fun m=>(intervalIntegrable_iff.mp (hzI m)).aestronglyMeasurable)
    intro t ht
    exact (hBounds t ht).2.2.2.2.1
  have hFfull:IntervalIntegrable (fun t=>wienerNorm (ρ₀-v*t) 1 (remainder hρ.le η ε g c V μ t)) volume a b:=by
    apply WienerInfiniteEnergy.wiener_norm_intervalIntegrable (M:=MaterialMovingWienerBounds.remainderCap βmax ρ A M η)
      (fun t=>ρ₀-v*t) (by fun_prop) 1 (remainder hρ.le η ε g c V μ)
      (fun m=>(intervalIntegrable_iff.mp (hRI.1 m)).aestronglyMeasurable)
    intro t ht
    exact (hBounds t ht).2.2.2.2.2
  have hFD (N:ℕ):IntervalIntegrable
      (fun t=>∑m∈band N,weight (ρ₀-v*t) 2 m*‖state ρ η ε g V μ t m‖) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_finsetSum
    intro m hm
    have hw:ContinuousOn (fun t=>weight (ρ₀-v*t) 2 m) (uIcc a b):=by unfold weight;fun_prop
    exact hw.mul (hActual.2 a b hsub m).continuousOn.norm
  have hIcc:Icc a b=uIcc a b:=(uIcc_of_le hab).symm
  have hLow (t:ℝ) (ht:t∈Icc a b):=low_modes (η:=η) (ε:=ε) hρ.le g c V μ t
    (hHigh t (Ioo_subset_Icc_self (hsub (hIcc ▸ ht))))
  refine ⟨hDfull,hFfull,?_⟩
  apply WienerInfiniteEnergy.integrated_energy_limit hab (state ρ η ε g V μ) (remainder hρ.le η ε g c V μ)
    (fun t ht=>(hBounds t (hIcc ▸ ht)).1) (fun t ht=>(hBounds t (hIcc ▸ ht)).2.1)
    (fun t ht=>(hBounds t (hIcc ▸ ht)).2.2.1)
    (fun t ht m hm=>(hLow t ht m hm).1) (fun t ht m hm=>(hLow t ht m hm).2)
    hFD (fun N=>hRI.2 (band N)) hDfull hFfull
  intro N
  exact MaterialCorrectedIntegral.source_integrated_dissipation hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hPe hcPe he hCD hMoment hU hV hDiv hCurl hR hηR hM hTube hA hMat hODE
    (band N) (fun m hm=>((mem_band_iff N m).mp hm).1) hab hv hsub

end Source
end EulerLean.Patch.MaterialInfiniteEnergy

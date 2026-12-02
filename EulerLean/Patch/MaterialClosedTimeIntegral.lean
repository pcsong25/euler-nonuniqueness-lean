/-
Actual full-norm time integrability through both closed endpoints, PDF87.
The same original material corrected coefficients are continuous on the
closed interval; true strict-gap finite-sum endpoint bounds precede
moving full-norm continuity. The actual coefficient ODE identifies q
with deriv(z)-Lz a.e. before its measurability is used. Interior uniform
bounds give an a.e. full-norm majorant, hence true full time integrability.
No endpoint contour jet, q-integrability or norm-continuity certificate
is an input. Energy endpoint passage is a separate application.
-/
import EulerLean.Patch.MaterialInfiniteEnergy
import EulerLean.Patch.MaterialClosedWienerBounds

noncomputable section
namespace EulerLean.Patch.MaterialClosedTimeIntegral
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

theorem source_integrability {ρ₀ v βmax:ℝ} (hgap:βmax<ρ)
    (hrange:∀t∈Icc (0:ℝ) T,0≤ρ₀-v*t ∧ ρ₀-v*t≤βmax):
    ContinuousOn (fun t=>wienerNorm (ρ₀-v*t) 1 (state ρ η ε g V μ t)) (Icc 0 T) ∧
    IntervalIntegrable (fun t=>wienerNorm (ρ₀-v*t) 2 (state ρ η ε g V μ t)) volume 0 T ∧
    IntervalIntegrable (fun t=>wienerNorm (ρ₀-v*t) 1 (remainder hρ.le η ε g c V μ t)) volume 0 T:=by
  have hβmax:0≤βmax:=(hrange 0 ⟨le_rfl,hT.le⟩).1.trans (hrange 0 ⟨le_rfl,hT.le⟩).2
  have hClosed:=MaterialClosedWienerBounds.source_closed_norms hρ hρmax hT hη hε
    hg hc hsmall hReal hHigh hPe hcPe he hCD hMoment hU hV hDiv hCurl hA0 hR hηR hTube hA hMat
    hβmax hgap (r:=fun t=>ρ₀-v*t) (by fun_prop) (fun t ht=>(hrange t ht).2)
  have hEq:=(MaterialCorrectedDynamics.actual_equation_and_ac hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hPe hcPe he hCD hMoment hU hV hDiv hCurl hR hηR hM hTube hA hMat hODE).1
  have hZI (m:ℤ):IntervalIntegrable (fun t=>state ρ η ε g V μ t m) volume 0 T:=
    (hClosed.1 m).intervalIntegrable_of_Icc hT.le
  have hInterior:∀ᵐt∂((volume:Measure ℝ).restrict (uIoc 0 T)),t∈Ioo (0:ℝ) T:=by
    rw [uIoc_of_le hT.le,←Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=(volume:Measure ℝ)) (a:=0) (b:=T))]
    exact ae_restrict_mem measurableSet_Ioo
  have hqMeas (m:ℤ):AEStronglyMeasurable
      (fun t=>remainder hρ.le η ε g c V μ t m) ((volume:Measure ℝ).restrict (uIoc 0 T)):=by
    have hm: AEStronglyMeasurable
        (fun t=>deriv (fun s=>state ρ η ε g V μ s m) t-frequency ε m*state ρ η ε g V μ t m)
        ((volume:Measure ℝ).restrict (uIoc 0 T)):=
      (aestronglyMeasurable_deriv _ _).sub ((intervalIntegrable_iff.mp (hZI m)).aestronglyMeasurable.const_mul _)
    apply hm.congr
    filter_upwards [hInterior] with t ht
    rw [(hEq t ht m).deriv]
    simp only [CircularMultiplier.diagonal,add_sub_cancel_left]
  have hF:IntervalIntegrable (fun t=>wienerNorm (ρ₀-v*t) 1 (remainder hρ.le η ε g c V μ t)) volume 0 T:=by
    apply WienerEndpointExtension.wiener_norm_intervalIntegrable_ae
      (M:=MaterialMovingWienerBounds.remainderCap βmax ρ A M η) (fun t=>ρ₀-v*t) (by fun_prop) 1 _ hqMeas
    filter_upwards [hInterior] with t ht
    have hb:=MaterialMovingWienerBounds.source_bounds hρ hρmax hT.le hη hε hg hc hsmall hReal hHigh
      hPe hcPe he hCD hMoment hU hV hDiv hCurl hA0 hR hηR hTube hA hMat
      (hrange t (Ioo_subset_Icc_self ht)).1 (hrange t (Ioo_subset_Icc_self ht)).2 hgap ht
    exact hb.2.2.2.2.2
  exact ⟨hClosed.2.2.1,hClosed.2.2.2.intervalIntegrable_of_Icc hT.le,hF⟩

end Source
end EulerLean.Patch.MaterialClosedTimeIntegral

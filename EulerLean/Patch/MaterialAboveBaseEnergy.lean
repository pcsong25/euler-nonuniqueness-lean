/-
Actual compact-interior full energy ABOVE the stored coefficient model,
source PDF87. True moving higher coefficient sums and their actual bounds
first give corrected state summability, moving norm continuity and time
integrability. Original material forcing derivatives give the pointwise
tame residual at the target strip. Actual row integrability gives its
measurability before domination by continuous state norms. Only then are
the SAME original finite energy inequalities passed to the full sum.
There is no initial analytic gap or initial full dissipation premise.
-/
import EulerLean.Patch.MaterialInfiniteEnergy
import EulerLean.Patch.MaterialPointwiseResidualTame
import EulerLean.Patch.MaterialMovingStateRegularity

noncomputable section
namespace EulerLean.Patch.MaterialAboveBaseEnergy
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier WienerProjections
open MaterialCorrectedDynamics WienerFiniteHighBand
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

theorem source_energy {a b ρ₀ v δ:ℝ} {σ:ℝ→ℝ}
    (hab:a≤b) (hv:0≤v) (hδ:0<δ) (hsub:uIcc a b⊆Ioo (0:ℝ) T)
    (hrange:∀t∈uIcc a b,0≤ρ₀-v*t ∧ ρ≤σ t ∧ σ t≤1/4)
    (hSum:∀t∈uIcc a b,Summable (fun m=>weight (σ t) 1 m*
      ‖coefficients (weight ρ 1) (g t) m‖))
    (hCap:∀t∈uIcc a b,wienerNorm (σ t) 1 (coefficients (weight ρ 1) (g t))≤1/1024)
    (hGap:∀t∈uIcc a b,ρ₀-v*t+δ≤σ t):
    ContinuousOn (fun t=>wienerNorm (ρ₀-v*t) 1 (state ρ η ε g V μ t)) (uIcc a b) ∧
    ContinuousOn (fun t=>wienerNorm (ρ₀-v*t) 2 (state ρ η ε g V μ t)) (uIcc a b) ∧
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
  have hReg:=MaterialMovingStateRegularity.source_regularity hT hη hε hg hc hMoment hPe he
    hU hV hDiv hCurl hR hηR hTube hA hA0 (by norm_num : (0:ℝ)≤1/1024) hδ
    (fun _ ht=>Ioo_subset_Icc_self (hsub ht)) (fun t ht=>(hrange t ht).2.2) hSum hCap (by fun_prop) hGap
  have hQ1C:=hReg.2.1
  have hQ2C:=hReg.2.2.1
  have hDfull:=hReg.2.2.2.2
  have hBounds (t:ℝ) (ht:t∈uIcc a b):=
    MaterialPointwiseResidualTame.source_bound hρ hT.le hη hε hg hc hsmall hReal hHigh hPe hcPe he hCD hMoment
      hU hV hDiv hCurl hA0 hM hR hηR hTube hA hMat (hrange t ht).1 (hrange t ht).2.2
      (hrange t ht).2.1 (by linarith only [hGap t ht,hδ]) (hsub ht) (hSum t ht) (hCap t ht)
  have hqMeas:AEStronglyMeasurable
      (fun t=>wienerNorm (ρ₀-v*t) 1 (remainder hρ.le η ε g c V μ t))
      ((volume:Measure ℝ).restrict (uIoc a b)):=by
    have hw (m:ℤ):Measurable (fun t:ℝ=>weight (ρ₀-v*t) 1 m):=by unfold weight;fun_prop
    exact (AEMeasurable.tsum (fun m=>(hw m).aemeasurable.mul
      (intervalIntegrable_iff.mp (hRI.1 m)).aestronglyMeasurable.aemeasurable.norm)).aestronglyMeasurable
  have hMajor:ContinuousOn
      (fun t=>WienerMaterialResidualTame.boundConstant A M*
        ((wienerNorm (ρ₀-v*t) 1 (state ρ η ε g V μ t)+η^2)*
          wienerNorm (ρ₀-v*t) 2 (state ρ η ε g V μ t)+
          η^2*(wienerNorm (ρ₀-v*t) 1 (state ρ η ε g V μ t)+η^2))) (uIcc a b):=
    (((hQ1C.add continuousOn_const).mul hQ2C).add ((hQ1C.add continuousOn_const).const_mul (η^2))).const_mul _
  have hFfull:IntervalIntegrable (fun t=>wienerNorm (ρ₀-v*t) 1 (remainder hρ.le η ε g c V μ t)) volume a b:=by
    apply hMajor.intervalIntegrable.mono_fun hqMeas
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have hn:0≤wienerNorm (ρ₀-v*t) 1 (remainder hρ.le η ε g c V μ t):=
      tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ m).le (norm_nonneg _))
    rw [Real.norm_of_nonneg hn]
    exact (hBounds t (uIoc_subset_uIcc ht)).2.2.2.trans (le_abs_self _)
  have hFD (N:ℕ):IntervalIntegrable
      (fun t=>∑m∈band N,weight (ρ₀-v*t) 2 m*‖state ρ η ε g V μ t m‖) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_finsetSum
    intro m hm
    have hw:ContinuousOn (fun t=>weight (ρ₀-v*t) 2 m) (uIcc a b):=by unfold weight;fun_prop
    exact hw.mul (hActual.2 a b hsub m).continuousOn.norm
  have hIcc:Icc a b=uIcc a b:=(uIcc_of_le hab).symm
  have hLow (t:ℝ) (ht:t∈Icc a b):=MaterialInfiniteEnergy.low_modes (η:=η) (ε:=ε) hρ.le g c V μ t
    (hHigh t (Ioo_subset_Icc_self (hsub (hIcc ▸ ht))))
  refine ⟨hQ1C,hQ2C,hDfull,hFfull,?_⟩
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
end EulerLean.Patch.MaterialAboveBaseEnergy

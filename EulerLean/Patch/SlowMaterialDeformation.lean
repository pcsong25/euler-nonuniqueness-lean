/-
Source-only bounded slow material prefix, source PDF86--87. The actual
slow material representation is constructed ONCE from the given original
transported tag and physical exterior. Its own coefficient path, compact
physical extension and genuine original-centroid identity discharge every
input of the already proved full-energy/nonlinear deformation estimate.
Only the final clock is shortened to the fixed physical bootstrap budget;
no independent path, coefficient/normal ODE, candidate, moment, energy or
higher graph bound is supplied. Uniform continuation is still separate.
-/
import EulerLean.Patch.SlowMaterialPatchRepresentation
import EulerLean.Patch.MaterialDeformationBounds

noncomputable section
namespace EulerLean.Patch.SlowMaterialDeformation
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier MaterialCorrectedDynamics
open WienerProjections
open scoped Topology
local notation "E"=>Space ℤ

theorem exists_bounded_prefix {ρ κ:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hκq:κ≤1/4)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) (hHigh:low g₀=0)
    {Ptime R A η ε eStop : ℝ} (hPtime : 0 < Ptime)
    (hR : 0 < R) (hA : 0 ≤ A) (hη : 0 < η) (hηR : η ≤ R/16) (hε : ε^2=1)
    (hStop0:0<eStop) (hStopCap:eStop≤min (R/32) (1/1024:ℝ)) (hInitial:‖g₀‖≤eStop/8)
    {b : Plane} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn Ptime u X Y)
    {μ : ℝ → Plane → ℝ}
    (htransport : Flow.ExactTransportOn Ptime μ (WienerSlowPhysicalEvolution.initialDensity (hρ.trans hrk).le η b g₀) X)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 Ptime)).prod (volume : Measure Plane)))
    {V : ℝ → Plane → Plane} {U : Set (ℝ × Plane)} (hU : IsOpen U)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) U)
    (hDiv : ∀ p ∈ U,
      LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (hCurl : ∀ p ∈ U, PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2) = 0)
    (hTube : ∀ t ∈ Icc (0 : ℝ) Ptime, ∀ x ∈ Metric.closedBall b (8*R), (t,x) ∈ U)
    (hBound : ∀ t ∈ Icc (0 : ℝ) Ptime, ∀ x ∈ Metric.closedBall b (8*R),
      ‖fderiv ℝ (V t) x‖ ≤ A)
    (hfield : ∀ t ∈ Icc (0 : ℝ) Ptime, ∀ x ∈ Metric.closedBall b R,
      u t x = canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+V t x)
    {M J K Λ ρ₀ δ Pshort:ℝ} (hM:0≤M) (hJ:0≤J) (hInitialNorm:‖g₀‖≤J*η^2)
    (hK:J+16*DiskForcingCoefficients.boundConstant*A<K)
    (hΛ:3*WienerMaterialResidualTame.boundConstant A M*(K+1)≤Λ)
    (hρ₀:0<ρ₀) (hρ₀ρ:ρ₀<ρ) (hδ:0<δ) (hPshort:0<Pshort)
    (hBudget:∀s∈Icc (0:ℝ) Pshort,
      WienerMaterialResidualTame.boundConstant A M*(K+1)*s<K-(J+16*DiskForcingCoefficients.boundConstant*A) ∧
      3*ρ₀/4≤ρ₀-Λ*s)
    (hMat:∀τ∈Ioo (0:ℝ) Ptime,∀z∈Metric.sphere (0:Plane) R,
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (deriv (MaterialDiskForcingTime.firstMoment μ) τ) (τ,MaterialDiskForcingTime.firstMoment μ τ+z)‖≤M):
    ∃T>0,η^2*T≤Ptime ∧ η^2*T≤Pshort ∧ ∃v>0,
      v=(3/2:ℝ)*(32768*|ε| *eStop+2000*A*η^2)+eStop ∧
      ∃g:ℝ→E,∃c:ℝ→Plane,ContDiffOn ℝ 1 g (Ioo 0 T) ∧ Continuous g ∧ Continuous c ∧
      g 0=WienerRadiusRestriction.radiusOperator hrk.le 1 g₀ ∧ c 0=b ∧
      (∀t∈Icc (0:ℝ) T,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g t) m‖) ∧ ‖c t-b‖<R/4) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt c (η • RadialExteriorOperator.mean η (V (η^2*t)) (c t)
        (WienerAreaChartGeometry.radialCoefficients hρ.le (g t))) t) ∧
      (∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (weight ρ 1) (g s) m)
        (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g t)) m+
          ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g t) m+
          WienerSourceNormalRate.forcing hρ.le η (V (η^2*t)) (c t) (g t) m else 0) t) ∧
      ∃Pe:ℝ×Plane→ℝ,ContDiff ℝ (⊤:ℕ∞) Pe ∧ HasCompactSupport Pe ∧
      (∀t∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c t) (2*η),
        StreamTestDerivatives.streamTest Pe (η^2*t,x)=V (η^2*t) x) ∧
      (∀τ∈Icc (0:ℝ) (η^2*T),μ τ=ᵐ[volume] WienerPhysicalDensityFlow.density hρ.le 1 η g c τ ∧
        Integrable (fun x:Plane=>μ τ x • x) volume ∧ MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2)) ∧
      ∀t∈Icc (0:ℝ) T,ρ<κ-v*t ∧
        Summable (fun m=>weight (ρ₀-(Λ*η^2)*t) 1 m*‖coefficients (weight ρ 1) (g t) m‖) ∧
        wienerNorm (ρ₀-(Λ*η^2)*t) 1 (coefficients (weight ρ 1) (g t))<
          (K+16*DiskForcingCoefficients.boundConstant*A)*η^2 ∧
        Summable (fun m=>weight (ρ₀-(Λ*η^2)*t-δ) 2 m*‖coefficients (weight ρ 1) (g t) m‖) ∧
        wienerNorm (ρ₀-(Λ*η^2)*t-δ) 2 (coefficients (weight ρ 1) (g t))≤
          (1+δ⁻¹)*(K+16*DiskForcingCoefficients.boundConstant*A)*η^2:=by
  have hεne:ε≠0:=by intro hz;rw [hz] at hε;norm_num at hε
  obtain ⟨Tall,hTall,hTP,v,hv,hSpeed,hStrip,g,c,hgD,hg,hc,hg0,hc0,hGood,hMoving,hCD,hODE,Pe,N,
      hPe,hcPe,hN,hNU,hTN,he,hRest⟩:=SlowMaterialPatchRepresentation.exists_representation hρ hrk hκq g₀ hReal hHigh
    hPtime hR hA hη hηR hεne hStop0 hStopCap hInitial hflow htransport hμ hU hV hDiv hCurl hTube hBound hfield
  dsimp only at hRest
  have hID:=hRest.2.2.2.2.2
  let T:ℝ:=min Tall (Pshort/η^2)
  have hT:0<T:=lt_min hTall (div_pos hPshort (sq_pos_of_pos hη))
  have hTT:T≤Tall:=min_le_left _ _
  have hShort:η^2*T≤Pshort:=by
    have hh:=(le_div_iff₀ (sq_pos_of_pos hη)).mp (min_le_right Tall (Pshort/η^2))
    simpa only [mul_comm] using hh
  have hTP':η^2*T≤Ptime:=(mul_le_mul_of_nonneg_left hTT (sq_nonneg η)).trans hTP
  have hSub:Icc (0:ℝ) T⊆Icc (0:ℝ) Tall:=Icc_subset_Icc le_rfl hTT
  have hOpen:Ioo (0:ℝ) T⊆Ioo (0:ℝ) Tall:=fun t ht=>⟨ht.1,ht.2.trans_le hTT⟩
  have hMoment:∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
      MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2):=by
    intro τ hτ
    exact (hID τ ⟨hτ.1,hτ.2.trans (mul_le_mul_of_nonneg_left hTT (sq_nonneg η))⟩).2.2
  have hBall (τ:ℝ) (hτ:τ∈Ioo (0:ℝ) (η^2*T)) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) R):
      MaterialDiskForcingTime.firstMoment μ τ+z∈Metric.closedBall b (8*R):=by
    have hs:=WienerPhysicalDensityFlow.clock_mem hη (Ioo_subset_Icc_self hτ)
    have hcB:‖c (τ/η^2)-b‖<R/4:=(hGood _ (hSub hs)).2.2.2.2
    have hzB:‖z‖≤R:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    rw [Metric.mem_closedBall,dist_eq_norm,(hMoment τ (Ioo_subset_Icc_self hτ)).2]
    have hh:=norm_add_le (c (τ/η^2)-b) z
    rw [show c (τ/η^2)+z-b=(c (τ/η^2)-b)+z from by abel]
    linarith only [hh,hcB,hzB,hR]
  have hDiv':∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0:=by
    intro p hp;simpa only [PlanarDivCurl.divergenceMap_apply] using hDiv p hp
  have hCd:=DiskForcingCoefficients.boundConstant_pos.le
  have hK0:0≤J+16*DiskForcingCoefficients.boundConstant*A:=by positivity
  have hKn:0≤K:=hK0.trans hK.le
  have hC0:0≤WienerMaterialResidualTame.boundConstant A M:=
    zero_le_one.trans (WienerMaterialResidualTame.one_le_boundConstant hA hM)
  have hΛ0:0≤Λ:=(by positivity : 0≤3*WienerMaterialResidualTame.boundConstant A M*(K+1)).trans hΛ
  have hPhys (t:ℝ) (ht:t∈Icc (0:ℝ) T):η^2*t∈Icc (0:ℝ) Pshort:=
    ⟨mul_nonneg (sq_nonneg η) ht.1,(mul_le_mul_of_nonneg_left ht.2 (sq_nonneg η)).trans hShort⟩
  have hInitialg:‖g 0‖≤J*η^2:=by
    rw [hg0]
    exact (WienerChartRadiusCompatibility.norm_radius_le hrk.le g₀).trans hInitialNorm
  have hGraph:=MaterialDeformationBounds.source_graph_bounds (ρ₀:=ρ₀) hρ (hrk.le.trans hκq) hT hη hε
    hg.continuousOn (hgD.mono hOpen) hc.continuousOn
    (fun t ht=>(hGood t (hSub ht)).2.2.1) (fun t ht=>(hGood t (hSub ht)).1)
    (fun t ht=>(hGood t (hSub ht)).2.1) (fun t ht=>(hGood t (hSub ht)).2.2.2.1)
    hPe hcPe (fun s hs x hx=>he (hTN s (hSub hs) x hx)) (fun t ht=>hCD t (hOpen ht)) hMoment
    hU hV hDiv' hCurl hA hR (by linarith : η≤R/4) hM
    (fun τ hτ z hz=>hTube τ ⟨hτ.1.le,hτ.2.le.trans hTP'⟩ _ (hBall τ hτ z hz))
    (fun τ hτ z hz=>hBound τ ⟨hτ.1.le,hτ.2.le.trans hTP'⟩ _ (hBall τ hτ z (Metric.sphere_subset_closedBall hz)))
    (fun τ hτ z hz=>hMat τ ⟨hτ.1,hτ.2.trans_le hTP'⟩ z hz)
    (fun t ht=>hODE t (hOpen ht)) hδ hJ hInitialg hK hΛ hρ₀ρ
    (fun t ht=>⟨by
      have hh:=(hBudget (η^2*t) (hPhys t ht)).2
      nlinarith only [hh,hρ₀],by
      have hh:=mul_nonneg hΛ0 (mul_nonneg (sq_nonneg η) ht.1)
      nlinarith only [hh]⟩)
    (hBudget (η^2*T) ⟨mul_nonneg (sq_nonneg η) hT.le,hShort⟩).1
  refine ⟨T,hT,hTP',hShort,v,hv,hSpeed,g,c,hgD.mono hOpen,hg,hc,hg0,hc0,
    (fun t ht=>hGood t (hSub ht)),(fun t ht=>hCD t (hOpen ht)),
    (fun t ht=>hODE t (hOpen ht)),Pe,hPe,hcPe,
    (fun t ht x hx=>he (hTN t (hSub ht) x hx)),?_,?_⟩
  · intro τ hτ
    exact ⟨(hID τ ⟨hτ.1,hτ.2.trans (mul_le_mul_of_nonneg_left hTT (sq_nonneg η))⟩).1,hMoment τ hτ⟩
  · intro t ht
    exact ⟨(hStrip t (hSub ht)).1,hGraph t ht⟩

end EulerLean.Patch.SlowMaterialDeformation

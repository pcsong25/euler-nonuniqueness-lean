import EulerLean.Patch.WienerUniformRestartAt
import EulerLean.Patch.MaterialInheritedBootstrap
import EulerLean.Patch.MaterialTimeShift
import EulerLean.Patch.WienerIntrinsicProfile

/-!
# Actual uniform restart with the inherited positive correction

Source PDF86--87. The original material constructor is called ONCE.
Its exact uniform horizon and SAME shape/center/compact stream are kept.
Only after its genuine original-tag and first-moment identities are
available are material derivative bounds along the ORIGINAL density
translated to the restarted source. The min-prefix inherits the literal
initial corrected value, without replacing it by a raw graph triangle
bound. Actual first contact then gives the strict corrected cap and true
closed energy/dissipation on this same constructed path. Genuine
order1 subtraction of the inverse force also gives the sharp raw graph
cap BEFORE any available-radius state is chosen.

The initial profile, numerical remaining budget and local physical tube
are honest restart data. No incoming contour path, ODE, centroid path,
forcing continuity, energy law or dissipation integrability is assumed.
Global continuation remains a separate application.
-/

noncomputable section
namespace EulerLean.Patch.WienerInheritedRestart
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier
open WienerProjections WienerAreaChart WienerAreaChartGeometry
open scoped Topology
local notation "E"=>Space ℤ

theorem exists_representation {ρ κ:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hκq:κ≤1/4)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) (hHigh:low g₀=0)
    {H t₀ Ptime R A M η ε Ubound eStop K Λ Smax:ℝ}
    (ht₀:0≤t₀) (hPtime:0<Ptime) (hEnd:t₀+Ptime≤H)
    (hR:0<R) (hA:0≤A) (hM:0≤M) (hη:0<η) (hηR:η≤R/16) (hε:ε^2=1)
    (hStop0:0<eStop) (hStopCap:eStop≤min (R/64) (1/1024:ℝ)) (hInitial:‖g₀‖≤eStop/8)
    (hK:0≤K) (hSmax:0<Smax) (hRange:0≤κ-(Λ*η^2)*Smax)
    (hSpeed:(3/2:ℝ)*(32768*|ε| *eStop+2000*A*η^2)+eStop<Λ*η^2)
    (hΛ:3*WienerMaterialResidualTame.boundConstant A M*(K+1)≤Λ)
    {b:Plane} {u X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
    (hInitialAE:μ t₀=ᵐ[volume] WienerSlowPhysicalEvolution.initialDensity (hρ.trans hrk).le η b g₀)
    (hμ:AEMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    (hTube:∀t∈Icc t₀ (t₀+Ptime),∀x∈Metric.closedBall b (8*R),(t,x)∈U)
    (hBound:∀t∈Icc t₀ (t₀+Ptime),∀x∈Metric.closedBall b (8*R),‖fderiv ℝ (V t) x‖≤A)
    (hSpeed0:0≤Ubound)
    (hSpeedBound:∀t∈Icc t₀ (t₀+Ptime),∀x∈Metric.closedBall b (8*R),‖V t x‖≤Ubound)
    (hfield:∀t∈Icc t₀ (t₀+Ptime),∀x∈Metric.closedBall b R,
      u t x=canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+V t x)
    (hMat:∀t∈Ioo t₀ (t₀+Ptime),∀z∈Metric.sphere (0:Plane) R,
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (deriv (MaterialDiskForcingTime.firstMoment μ) t)
        (t,MaterialDiskForcingTime.firstMoment μ t+z)‖≤M)
    (hBudget:wienerNorm κ 1 (CircularForcingCorrection.state ε (coefficients (weight κ 1) g₀)
        (MaterialDiskForcingTime.forcing η V μ (t₀/η^2)))+
      WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4*Smax<K*η^2):
    ∃T>0,T=WienerUniformRestartNormal.horizon ε κ ρ Ptime (R/4) A η Ubound eStop ∧
      η^2*T≤Ptime ∧ ∃v>0,v=(3/2:ℝ)*(32768*|ε| *eStop+2000*A*η^2)+eStop ∧
      ∃g:ℝ→E,∃c:ℝ→Plane,∃Pe:ℝ×Plane→ℝ,
      let S:=min T Smax
      let Vₗ:=fun t=>V (t₀+t)
      let μₗ:=fun t=>μ (t₀+t)
      let z:=MaterialCorrectedDynamics.state ρ η ε g Vₗ μₗ
      let Q:=fun s=>wienerNorm (κ-(Λ*η^2)*s) 1 (z s)
      let D:=fun s=>wienerNorm (κ-(Λ*η^2)*s) 2 (z s)
      0<S ∧ Continuous g ∧ Continuous c ∧ ContDiffOn ℝ 1 g (Ioo 0 S) ∧
      g 0=WienerRadiusRestriction.radiusOperator hrk.le 1 g₀ ∧ c 0=b ∧
      ContDiff ℝ (⊤:ℕ∞) Pe ∧ HasCompactSupport Pe ∧
      (∀s∈Icc (0:ℝ) S,∀x∈Metric.closedBall (c s) (2*η),
        StreamTestDerivatives.streamTest Pe (η^2*s,x)=Vₗ (η^2*s) x) ∧
      (∀s∈Ioo (0:ℝ) S,HasDerivAt c (η • RadialExteriorOperator.mean η (Vₗ (η^2*s)) (c s)
        (radialCoefficients hρ.le (g s))) s) ∧
      (∀s∈Ioo (0:ℝ) S,∀m:ℤ,HasDerivAt (fun t=>coefficients (weight ρ 1) (g t) m)
        (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g s)) m+
          ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g s) m+
          WienerSourceNormalRate.forcing hρ.le η (Vₗ (η^2*s)) (c s) (g s) m else 0) s) ∧
      (∀s∈Icc (0:ℝ) S,WienerReality.reality (g s)=g s ∧ low (g s)=0 ∧ ‖g s‖≤1/1024 ∧
        Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g s) m‖) ∧ ‖c s-b‖<R/4) ∧
      (∀s∈Icc (0:ℝ) S,Summable (fun m=>weight (κ-v*s) 1 m*‖coefficients (weight ρ 1) (g s) m‖) ∧
        wienerNorm (κ-v*s) 1 (coefficients (weight ρ 1) (g s))≤min (‖g₀‖+2000*A*η^2*s) eStop) ∧
      (∀s∈Icc (0:ℝ) S,Summable (fun m=>weight (κ-(Λ*η^2)*s) 1 m*‖coefficients (weight ρ 1) (g s) m‖) ∧
        wienerNorm (κ-(Λ*η^2)*s) 1 (coefficients (weight ρ 1) (g s))<
          (K+16*DiskForcingCoefficients.boundConstant*A)*η^2) ∧
      (∀t∈Icc (0:ℝ) (η^2*S),μ (t₀+t)=ᵐ[volume] WienerPhysicalDensityFlow.density hρ.le 1 η g c t ∧
        canonicalVelocity (μ (t₀+t))=canonicalVelocity (WienerPhysicalDensityFlow.density hρ.le 1 η g c t) ∧
        Integrable (fun x:Plane=>μ (t₀+t) x • x) volume ∧ (∫x:Plane,μ (t₀+t) x • x)=c (t/η^2)) ∧
      (∀s∈Icc (0:ℝ) S,z s=WienerIntrinsicProfile.corrected η ε V μ (t₀/η^2+s)) ∧
      (∀s∈Icc (0:ℝ) S,Summable (fun m=>weight (κ-(Λ*η^2)*s) 1 m*‖z s m‖)) ∧
      ContinuousOn Q (Icc 0 S) ∧ (∀s∈Icc (0:ℝ) S,Q s<K*η^2) ∧
      IntervalIntegrable D volume 0 S ∧
      ∀a∈Icc (0:ℝ) S,∀d∈Icc a S,
        Q d+(Λ/3)*η^2*(∫s in a..d,D s)≤Q a+
          WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4*(d-a) ∧
        Q d≤Q a+WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4*(d-a):=by
  have hεne:ε≠0:=by intro he;rw [he] at hε;norm_num at hε
  obtain ⟨T,hT,hExact,hTP,v,hv,hvEq,hStrip,g,c,hgD,hg,hc,hg0,hc0,hGood,hMoving,hCD,hODE,
      Pe,N,hPe,hcPe,hN,hNU,hTN,heA,_,_,_,_,_,hTag⟩:=
    WienerUniformRestartAt.exists_representation hρ hrk hκq g₀ hReal hHigh ht₀ hPtime hEnd
      hR hA hη hηR hεne hStop0 hStopCap hInitial hflow htransport hInitialAE hμ
      hU hV hDiv hCurl hTube hBound hSpeed0 hSpeedBound hfield
  let S:=min T Smax
  let Vₗ:ℝ→Plane→Plane:=fun t=>V (t₀+t)
  let μₗ:ℝ→Plane→ℝ:=fun t=>μ (t₀+t)
  let Uₗ:Set (ℝ×Plane):=(fun p:ℝ×Plane=>(t₀+p.1,p.2)) ⁻¹' U
  have hS:0<S:=lt_min hT hSmax
  have hST:S≤T:=min_le_left _ _
  have hSM:S≤Smax:=min_le_right _ _
  have hIcc:Icc (0:ℝ) S⊆Icc 0 T:=Icc_subset_Icc le_rfl hST
  have hIoo:Ioo (0:ℝ) S⊆Ioo 0 T:=Ioo_subset_Ioo le_rfl hST
  have hPhysical:η^2*S≤Ptime:=(mul_le_mul_of_nonneg_left hST (sq_nonneg η)).trans hTP
  have hτ (t:ℝ) (ht:t∈Icc (0:ℝ) (η^2*S)):t₀+t∈Icc t₀ (t₀+Ptime):=
    ⟨le_add_of_nonneg_right ht.1,by linarith only [ht.2,hPhysical]⟩
  have hτI (t:ℝ) (ht:t∈Ioo (0:ℝ) (η^2*S)):t₀+t∈Ioo t₀ (t₀+Ptime):=
    ⟨by linarith only [ht.1],by linarith only [ht.2,hPhysical]⟩
  have hTagS:=fun t (ht:t∈Icc (0:ℝ) (η^2*S))=>hTag t
    ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_left hST (sq_nonneg η))⟩
  have hMoment:∀t∈Icc (0:ℝ) (η^2*S),Integrable (fun x:Plane=>μₗ t x • x) volume ∧
      MaterialDiskForcingTime.firstMoment μₗ t=c (t/η^2):=fun t ht=>(hTagS t ht).2.2
  have hBall (t:ℝ) (ht:t∈Icc (0:ℝ) (η^2*S)) (z:Plane) (hz:‖z‖≤R):
      MaterialDiskForcingTime.firstMoment μₗ t+z∈Metric.closedBall b (8*R):=by
    have hs:=WienerPhysicalDensityFlow.clock_mem hη ht
    have hNear:‖c (t/η^2)-b‖<R/4:=(hGood _ (hIcc hs)).2.2.2.2
    rw [(hMoment t ht).2,Metric.mem_closedBall,dist_eq_norm]
    have hh:=norm_add_le (c (t/η^2)-b) z
    have he:c (t/η^2)+z-b=(c (t/η^2)-b)+z:=by abel
    rw [he]
    linarith only [hh,hNear,hz,hR]
  have hMap:ContDiff ℝ (⊤:ℕ∞) (fun p:ℝ×Plane=>(t₀+p.1,p.2)):=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hUₗ:IsOpen Uₗ:=hU.preimage hMap.continuous
  have hVₗ:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry Vₗ) Uₗ:=hV.comp hMap.contDiffOn (fun _ hp=>hp)
  have hDivₗ:∀p∈Uₗ,PlanarDivCurl.divergenceMap (fderiv ℝ (Vₗ p.1) p.2)=0:=by
    intro p hp
    rw [PlanarDivCurl.divergenceMap_apply]
    exact hDiv (t₀+p.1,p.2) hp
  have hCurlₗ:∀p∈Uₗ,PlanarConvection.curlMap (fderiv ℝ (Vₗ p.1) p.2)=0:=fun p hp=>hCurl (t₀+p.1,p.2) hp
  have he:∀s∈Icc (0:ℝ) S,∀x∈Metric.closedBall (c s) (2*η),
      StreamTestDerivatives.streamTest Pe (η^2*s,x)=Vₗ (η^2*s) x:=
    fun s hs x hx=>heA (hTN s (hIcc hs) x hx)
  have hTubeₗ:∀t∈Ioo (0:ℝ) (η^2*S),∀z∈Metric.closedBall (0:Plane) R,
      (t,MaterialDiskForcingTime.firstMoment μₗ t+z)∈Uₗ:=by
    intro t ht z hz
    exact hTube _ (hτ t (Ioo_subset_Icc_self ht)) _
      (hBall t (Ioo_subset_Icc_self ht) z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz))
  have hAₗ:∀t∈Ioo (0:ℝ) (η^2*S),∀z∈Metric.sphere (0:Plane) R,
      ‖fderiv ℝ (Vₗ t) (MaterialDiskForcingTime.firstMoment μₗ t+z)‖≤A:=by
    intro t ht z hz
    exact hBound _ (hτ t (Ioo_subset_Icc_self ht)) _
      (hBall t (Ioo_subset_Icc_self ht) z (by simpa only [Metric.mem_closedBall,dist_zero_right] using (Metric.sphere_subset_closedBall hz)))
  have hMatₗ:∀t∈Ioo (0:ℝ) (η^2*S),∀z∈Metric.sphere (0:Plane) R,
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry Vₗ)
        (deriv (MaterialDiskForcingTime.firstMoment μₗ) t)
        (t,MaterialDiskForcingTime.firstMoment μₗ t+z)‖≤M:=by
    intro t ht z hz
    simpa only [Vₗ,μₗ,MaterialTimeShift.deriv_firstMoment,MaterialTimeShift.firstMoment,
      MaterialTimeShift.materialJacobian] using hMat _ (hτI t ht) z hz
  have hSpeedLocal:v<Λ*η^2:=by simpa only [hvEq] using hSpeed
  have hTime:0≤Λ*η^2:=hv.le.trans hSpeedLocal.le
  have hCoeff0:coefficients (weight ρ 1) (g 0)=coefficients (weight κ 1) g₀:=by
    rw [hg0,WienerRadiusRestriction.physical_coefficients_radiusOperator]
  have hNorm0:wienerNorm κ 1 (coefficients (weight ρ 1) (g 0))=‖g₀‖:=by
    rw [hCoeff0,←norm_eq_wienerNorm]
  have hRawSum:=fun s (hs:s∈Icc (0:ℝ) S)=>(hMoving s (hIcc hs)).1
  have hRawCap:∀s∈Icc (0:ℝ) S,wienerNorm (κ-v*s) 1 (coefficients (weight ρ 1) (g s))≤1/1024:=
    fun s hs=>((hMoving s (hIcc hs)).2.trans (min_le_right _ _)).trans (hStopCap.trans (min_le_right _ _))
  have hGrowth:∀s∈Icc (0:ℝ) S,wienerNorm (κ-v*s) 1 (coefficients (weight ρ 1) (g s))≤
      wienerNorm κ 1 (coefficients (weight ρ 1) (g 0))+2000*A*η^2*s:=by
    intro s hs
    rw [hNorm0]
    exact (hMoving s (hIcc hs)).2.trans (min_le_left _ _)
  have hInitialState:MaterialCorrectedDynamics.state ρ η ε g Vₗ μₗ 0=
      CircularForcingCorrection.state ε (coefficients (weight κ 1) g₀)
        (MaterialDiskForcingTime.forcing η V μ (t₀/η^2)):=by
    unfold MaterialCorrectedDynamics.state
    rw [hCoeff0]
    have hh:=WienerIntrinsicProfile.forcing_shift hη t₀ 0 V μ
    simpa only [add_zero,Vₗ,μₗ] using congrArg (CircularForcingCorrection.state ε (coefficients (weight κ 1) g₀)) hh.symm
  have hBudgetS:wienerNorm κ 1 (MaterialCorrectedDynamics.state ρ η ε g Vₗ μₗ 0)+
      WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4*S<K*η^2:=by
    rw [hInitialState]
    have hn:0≤WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4:=by
      have hc:=zero_le_one.trans (WienerMaterialResidualTame.one_le_boundConstant hA hM)
      positivity
    have ht:=mul_le_mul_of_nonneg_left hSM hn
    linarith only [ht,hBudget]
  have hRangeLocal:∀s∈Icc (0:ℝ) S,0≤κ-(Λ*η^2)*s ∧ρ≤κ-v*s:=by
    intro s hs
    refine ⟨?_,(hStrip s (hIcc hs)).1.le⟩
    have hh:=mul_le_mul_of_nonneg_left (hs.2.trans hSM) hTime
    linarith only [hRange,hh]
  have hCont:=MaterialMovingInitialContinuity.source_continuity hS hη hε hκq hv.le hSpeedLocal
    hg.continuousOn hc.continuousOn hRawSum hRawCap hGrowth hMoment hPe he hUₗ hVₗ hDivₗ hCurlₗ
    hA hR (by linarith only [hηR,hR]:η≤R/4) hTubeₗ hAₗ
  have hBoot:=MaterialInheritedBootstrap.source_bootstrap hρ (hrk.le.trans hκq) hS hη hε
    hg.continuousOn (hgD.mono hIoo) hc.continuousOn
    (fun s hs=>(hGood s (hIcc hs)).2.2.1) (fun s hs=>(hGood s (hIcc hs)).1)
    (fun s hs=>(hGood s (hIcc hs)).2.1) (fun s hs=>(hGood s (hIcc hs)).2.2.2.1)
    hPe hcPe he (fun s hs=>hCD s (hIoo hs)) hMoment hUₗ hVₗ hDivₗ hCurlₗ
    hA hR (by linarith only [hηR,hR]:η≤R/4) hM hTubeₗ hAₗ hMatₗ (fun s hs=>hODE s (hIoo hs))
    hκq hv.le hSpeedLocal hK hRawSum hRawCap hGrowth hΛ hRangeLocal hBudgetS
  have hGraph (s:ℝ) (hs:s∈Icc (0:ℝ) S):
      Summable (fun m=>weight (κ-(Λ*η^2)*s) 1 m*‖coefficients (weight ρ 1) (g s) m‖) ∧
      wienerNorm (κ-(Λ*η^2)*s) 1 (coefficients (weight ρ 1) (g s))<
        (K+16*DiskForcingCoefficients.boundConstant*A)*η^2:=by
    let β:=κ-(Λ*η^2)*s
    have hβ:β≤1/4:=by dsimp only [β];nlinarith only [hκq,mul_nonneg hTime hs.1]
    have hf:=MaterialClosedDiskForcing.forcing_bound hS hη hc.continuousOn hMoment hPe he
      hUₗ hVₗ hDivₗ hCurlₗ hR (by linarith only [hηR,hR]:η≤R/4) hTubeₗ hAₗ hβ s hs
    have hi:=inverse_gain hε (MaterialDiskForcingTime.forcing η Vₗ μₗ s) hf.1
    have hInv:wienerNorm β 1 (inverse ε (MaterialDiskForcingTime.forcing η Vₗ μₗ s))≤
        4*wienerNorm β 1 (MaterialDiskForcingTime.forcing η Vₗ μₗ s):=by
      linarith only [hi.2.2,RegularLogRemainderDifference.wienerNorm_nonneg β 2
        (inverse ε (MaterialDiskForcingTime.forcing η Vₗ μₗ s))]
    have hSub:=RadialExteriorMonomialBounds.sub_bound (hCont.1 s hs) hi.1
    have hE:MaterialCorrectedDynamics.state ρ η ε g Vₗ μₗ s-
        inverse ε (MaterialDiskForcingTime.forcing η Vₗ μₗ s)=coefficients (weight ρ 1) (g s):=by
      change coefficients (weight ρ 1) (g s)+inverse ε (MaterialDiskForcingTime.forcing η Vₗ μₗ s)-
        inverse ε (MaterialDiskForcingTime.forcing η Vₗ μₗ s)=_
      exact add_sub_cancel_right _ _
    rw [hE] at hSub
    refine ⟨hSub.1,?_⟩
    have hF:=mul_le_mul_of_nonneg_left hf.2 (by norm_num:(0:ℝ)≤4)
    nlinarith only [hSub.2,hInv,hF,hBoot.1 s hs]
  refine ⟨T,hT,hExact,hTP,v,hv,hvEq,g,c,Pe,hS,hg,hc,hgD.mono hIoo,hg0,hc0,hPe,hcPe,
    he,(fun s hs=>hCD s (hIoo hs)),(fun s hs=>hODE s (hIoo hs)),
    (fun s hs=>hGood s (hIcc hs)),(fun s hs=>hMoving s (hIcc hs)),hGraph,hTagS,?_,hCont.1,hCont.2,hBoot⟩
  intro s hs
  have ht:η^2*s∈Icc (0:ℝ) (η^2*S):=
    ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩
  have hRep:WienerIntrinsicProfile.Represents η (μ (t₀+η^2*s)) ρ (c s) (g s):=by
    refine ⟨hρ.le,(hGood s (hIcc hs)).2.2.1.trans (by norm_num),
      (hGood s (hIcc hs)).2.1,(hGood s (hIcc hs)).1,?_⟩
    filter_upwards [(hTagS (η^2*s) ht).1] with x hx
    rw [hx]
    unfold WienerPhysicalDensityFlow.density
    rw [mul_div_cancel_left₀ s (pow_ne_zero 2 hη.ne'),one_mul]
  exact (WienerIntrinsicProfile.corrected_restart_eq hη hRep).symm

end EulerLean.Patch.WienerInheritedRestart

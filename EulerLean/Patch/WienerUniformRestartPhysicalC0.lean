import EulerLean.Patch.WienerSlowPhysicalEvolution
import EulerLean.Patch.WienerUniformRestartNormal
import EulerLean.Patch.WienerPhysicalPatchTransportC0

/-!
# Actual C0 exterior transport on the uniform restart horizon

Source PDF pp.82--87. The genuine uniform normal producer selects ONE
shape and center on its EXACT explicit horizon before all small initial
states. The existing C0 physical field/boundary transport mechanism retains
that SAME horizon, modes, phase, sign, moving-strip bound and eta-squared
clock. No subsequent lifespan shrink or new path selection occurs.

Pe has a fixed compact spatial carrier, spatially smooth slices, and
continuous actual spatial gradient/Hessian on the closed time slab. No
joint time-infinity is assumed. Actual weighted first integrability precedes
the closed-time centroid identity. No contour, boundary image, transport,
flow, temporal jet, uniform lifetime or desired comparison is an input.
Honest initial chart, local curl/gradient, ball and speed bounds remain.
This is a local uniform nonzero-graph transport producer; matching to an
original tag, uniform continuation and source comparison remain separate.
-/

noncomputable section
namespace EulerLean.Patch.WienerUniformRestartPhysicalC0
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerAreaChart
open WienerAreaChartGeometry WienerSlowPhysicalEvolution
open scoped Topology ENNReal
local notation "E" => Space ℤ

theorem exists_local_evolution (ε:ℝ) {ρ κ:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hκq:κ≤1/4)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) (hHigh:low g₀=0) {Ptime:ℝ} (hPtime:0<Ptime)
    {Pe:ℝ×Plane→ℝ} {K:Set Plane} (hK:IsCompact K)
    (hs:∀τ∈Icc (0:ℝ) Ptime,∀x∉K,Pe (τ,x)=0)
    (hPe:∀τ∈Icc (0:ℝ) Ptime,ContDiff ℝ (⊤:ℕ∞) (fun x=>Pe (τ,x)))
    (hG:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Pe (p.1,x)) p.2)
      (Icc (0:ℝ) Ptime ×ˢ univ))
    (hH:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Pe (p.1,x))) p.2)
      (Icc (0:ℝ) Ptime ×ˢ univ))
    {S:Set Plane} (hS:IsOpen S) (hconv:Convex ℝ S)
    (hCurl:∀t∈Icc (0:ℝ) Ptime,∀x∈S,
      PlanarConvection.curlMap (fderiv ℝ (fun y=>StreamTestDerivatives.streamTest Pe (t,y)) x)=0)
    {b:Plane} {r R A η Ubound eStop:ℝ} (hr:0<r) (hR:0<R) (hA0:0≤A)
    (hBalls:∀c∈Metric.closedBall b r,Metric.closedBall c R⊆S)
    (hA:∀t∈Icc (0:ℝ) Ptime,∀x∈S,
      ‖fderiv ℝ (fun y=>StreamTestDerivatives.streamTest Pe (t,y)) x‖≤A)
    (hSpeed0:0≤Ubound)
    (hSpeed:∀t∈Icc (0:ℝ) Ptime,∀c∈Metric.closedBall b r,
      ‖StreamTestDerivatives.streamTest Pe (t,c)‖≤Ubound)
    (hη:0<η) (hηR:η≤R/4) (hStop0:0<eStop)
    (hStopCap:eStop≤min (r/16) (1/1024:ℝ)) (hInitial:‖g₀‖≤eStop/8) :
    ∃T>0,T=WienerUniformRestartNormal.horizon ε κ ρ Ptime r A η Ubound eStop ∧
      η^2*T≤Ptime ∧ ∃v>0,
      v=(3/2:ℝ)*(32768*|ε| *eStop+2000*A*η^2)+eStop ∧
      (∀t∈Icc (0:ℝ) T,ρ<κ-v*t ∧ κ-v*t≤κ) ∧ ∃g:ℝ→E,∃c:ℝ→Plane,
      ContDiffOn ℝ 1 g (Ioo 0 T) ∧ Continuous g ∧ Continuous c ∧
      g 0=WienerRadiusRestriction.radiusOperator hrk.le 1 g₀ ∧ c 0=b ∧
      (∀t∈Icc (0:ℝ) T,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m=>CircularMultiplier.weight ρ 2 m*
          ‖coefficients (CircularMultiplier.weight ρ 1) (g t) m‖) ∧ ‖c t-b‖<r) ∧
      (∀t∈Icc (0:ℝ) T,Summable (fun m=>CircularMultiplier.weight (κ-v*t) 1 m*
          ‖coefficients (CircularMultiplier.weight ρ 1) (g t) m‖) ∧
        CircularMultiplier.wienerNorm (κ-v*t) 1 (coefficients (CircularMultiplier.weight ρ 1) (g t))≤
          min (‖g₀‖+2000*A*η^2*t) eStop) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt c
        (η • WienerCoreIntervalField.mean hρ.le η Pe g c t) t) ∧
      (∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (CircularMultiplier.weight ρ 1) (g s) m)
        (if 2≤|(m:ℝ)| then CircularMultiplier.diagonal ε (coefficients (CircularMultiplier.weight ρ 1) (g t)) m+
          ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g t) m+
          WienerSourceNormalRate.forcing hρ.le η (fun x=>StreamTestDerivatives.streamTest Pe (η^2*t,x))
            (c t) (g t) m else 0) t) ∧
      let μ:=WienerPhysicalDensityFlow.density hρ.le 1 η g c
      let ω:=WienerPhysicalDensityFlow.density hρ.le ε η g c
      let u:=PrescribedPatchWeakTransport.drift ω (StreamTestDerivatives.streamTest Pe)
      let X:=IntervalContinuousFlow.forward (η^2*T) u
      let Y:=IntervalContinuousFlow.inverse (η^2*T) u
      Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) u X Y ∧
        Flow.ExactTransportOn (η^2*T) μ (initialDensity (hρ.trans hrk).le η b g₀) X ∧
        Flow.ExactTransportOn (η^2*T) ω (fun x=>ε*initialDensity (hρ.trans hrk).le η b g₀ x) X ∧
        AEStronglyMeasurable (Function.uncurry μ)
          (((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)) ∧
        AEStronglyMeasurable (Function.uncurry ω)
          (((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)) ∧
        ∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
          (∫x:Plane,μ τ x • x)=c (τ/η^2) := by
  let V:ℝ→Plane→Plane:=fun t x=>StreamTestDerivatives.streamTest Pe (t,x)
  have hVs (t:ℝ) (ht:t∈Icc (0:ℝ) Ptime):ContDiff ℝ (⊤:ℕ∞) (V t):=by
    change ContDiff ℝ (⊤:ℕ∞) (fun x:Plane=>Complex.I*((InnerProductSpace.toDual ℝ Plane).symm
      (fderiv ℝ (fun y:Plane=>Pe (t,y)) x)))
    exact contDiff_const.mul ((InnerProductSpace.toDual ℝ Plane).symm.contDiff.comp
      (contDiff_infty_iff_fderiv.mp (hPe t ht)).2)
  have hVC:ContinuousOn (Function.uncurry V) (Icc 0 Ptime ×ˢ S):=
    (CompactStreamVorticityC0Path.continuous_field hG).mono (fun p hp=>⟨hp.1,mem_univ _⟩)
  have hDV:∀t∈Icc (0:ℝ) Ptime,DifferentiableOn ℝ (V t) S:=
    fun t ht=>(hVs t ht).differentiable (by simp) |>.differentiableOn
  have hDivS:∀t∈Icc (0:ℝ) Ptime,∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0:=by
    intro t ht x _
    simpa only [PlanarDivCurl.divergenceMap_apply,V,ConvectionIntegration.streamTest,
      StreamTestDerivatives.streamTest,Function.comp_def,id_eq] using!
      ConvectionIntegration.trace_fderiv_streamTest (hPe t ht) x
  obtain ⟨T,hT,hExact,hTP,v,hv,hRate,hStrip,g,c,hgC1,hg,hc,hg0,hc0,hGood,hMoving,hHD⟩:=
    WienerUniformRestartNormal.exists_local_evolution ε hρ hrk hκq g₀ hReal hHigh hPtime
      hS hconv hVC hDV hDivS hCurl hr hR hA0 hBalls hA hSpeed0 hSpeed hη hηR hStop0 hStopCap hInitial
  have hSmall (s:ℝ) (ht:s∈Icc (0:ℝ) T):‖g s‖<1/64:=
    (hGood s ht).2.2.1.trans_lt (by norm_num)
  have hSub:Icc (0:ℝ) (η^2*T)⊆Icc (0:ℝ) Ptime:=Icc_subset_Icc le_rfl hTP
  obtain ⟨_,hWC,U,hU,Ao,hAo,C,hC,hRange,hSpeedCore,_,hMod⟩:=
    WienerCoreIntervalFieldC0.properties hρ hT.le hη hg.continuousOn
      (fun s ht=>(hGood s ht).2.2.1) (fun s ht=>(hGood s ht).1) (fun s ht=>(hGood s ht).2.1)
      hK (fun t ht=>hs t (hSub ht)) (fun t ht=>hPe t (hSub ht))
      (hG.mono (fun p hp=>⟨hSub hp.1,hp.2⟩)) (hH.mono (fun p hp=>⟨hSub hp.1,hp.2⟩)) hc.continuousOn ε
  have hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • WienerCoreIntervalField.mean hρ.le η Pe g c s) s:=
    fun s ht=>(hHD s ht).1
  have hBD:∀s∈Icc (0:ℝ) T,
      IntervalContinuousFlow.forward T (WienerCoreIntervalField.field hρ.le η ε Pe g c) s ''
        Set.range (RadialDomain.contour (WienerCoreIntervalField.radius hρ.le g 0))=
      Set.range (RadialDomain.contour (WienerCoreIntervalField.radius hρ.le g s)):=by
    apply WienerOsgoodBoundaryImage.boundary_image hρ hT hU hAo hC hRange.le
      hWC hSpeedCore hMod hg.continuousOn hgC1 hSmall
    intro s ht θ
    exact (hHD s ht).2 θ
  obtain ⟨hμT,hωT⟩:=WienerPhysicalPatchTransportC0.exactTransport hρ hη hT ε hg.continuousOn hc.continuousOn
    (fun s ht=>(hGood s ht).2.2.1) (fun s ht=>(hGood s ht).1) (fun s ht=>(hGood s ht).2.1)
    hK (fun t ht=>hs t (hSub ht)) (fun t ht=>hPe t (hSub ht))
    (hG.mono (fun p hp=>⟨hSub hp.1,hp.2⟩)) (hH.mono (fun p hp=>⟨hSub hp.1,hp.2⟩)) hCD hBD
  have hCoef:∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (CircularMultiplier.weight ρ 1) (g s) m)
      (if 2≤|(m:ℝ)| then CircularMultiplier.diagonal ε (coefficients (CircularMultiplier.weight ρ 1) (g t)) m+
        ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g t) m+
        WienerSourceNormalRate.forcing hρ.le η (V (η^2*t)) (c t) (g t) m else 0) t:=by
    intro t ht
    have hgt:HasDerivAt g (deriv g t) t:=
      ((hgC1.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
    have hHigh:∀ᶠs in 𝓝 t,low (g s)=0:=by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s ht
      exact (hGood s (Ioo_subset_Icc_self ht)).2.1
    have hReal:∀ᶠs in 𝓝 t,WienerReality.reality (g s)=g s:=by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s ht
      exact (hGood s (Ioo_subset_Icc_self ht)).1
    have htime:η^2*t∈Icc (0:ℝ) Ptime:=hSub ⟨mul_nonneg (sq_nonneg η) ht.1.le,
      mul_le_mul_of_nonneg_left ht.2.le (sq_nonneg η)⟩
    have hball:Metric.closedBall (c t) R⊆S:=hBalls _ (by
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact (hGood t (Ioo_subset_Icc_self ht)).2.2.2.2.le)
    exact WienerNormalCoefficientRecovery.coefficient_equation hρ.le (hrk.le.trans hκq) hgt
      ((hGood t (Ioo_subset_Icc_self ht)).2.2.1.trans_lt (by norm_num)) hHigh hReal
      (hGood t (Ioo_subset_Icc_self ht)).2.2.2.1 hS (hDV _ htime) (hDivS _ htime) (hCurl _ htime)
      hR hball (fun x hx=>hA _ htime _ (hball (Metric.sphere_subset_closedBall hx))) hη hηR ε
      (hHD t ht).2
  have hInitial64:‖g₀‖≤1/64:=hInitial.trans (by
    have hh:=hStopCap.trans (min_le_right (r/16) (1/1024:ℝ));linarith)
  have hμ0:WienerPhysicalDensityFlow.density hρ.le 1 η g c 0=
      initialDensity (hρ.trans hrk).le η b g₀:=by
    funext x
    change 1*TranslatedRadialDensityPath.density η (c (0/η^2))
      (WienerRadialChart.radius hρ.le (coordinate hρ.le (g (0/η^2)))) x=_
    simp only [zero_div,one_mul,hg0,hc0]
    exact congrFun (initialDensity_radius hρ.le (hρ.trans hrk).le hrk.le η b g₀ hInitial64) x
  have hω0:WienerPhysicalDensityFlow.density hρ.le ε η g c 0=
      fun x=>ε*initialDensity (hρ.trans hrk).le η b g₀ x:=by
    funext x
    change ε*TranslatedRadialDensityPath.density η (c (0/η^2))
      (WienerRadialChart.radius hρ.le (coordinate hρ.le (g (0/η^2)))) x=_
    simp only [zero_div,hg0,hc0]
    exact congrArg (fun f:Plane→ℝ=>ε*f x)
      (initialDensity_radius hρ.le (hρ.trans hrk).le hrk.le η b g₀ hInitial64)
  rw [hμ0] at hμT
  rw [hω0] at hωT
  refine ⟨T,hT,hExact,hTP,v,hv,hRate,hStrip,g,c,hgC1,hg,hc,hg0,hc0,hGood,hMoving,hCD,hCoef,?_,hμT,hωT,?_,?_,?_⟩
  · exact (WienerPhysicalDensityFlowC0.regularFlow hρ hη hg.continuousOn hc.continuousOn hSmall hT hK
      (fun t ht=>hs t (hSub ht)) (fun t ht=>hPe t (hSub ht))
      (hH.mono (fun p hp=>⟨hSub hp.1,hp.2⟩)) (ε:=ε)).1
  · exact WienerPhysicalDensityFlow.aestronglyMeasurable_density hρ hη hg.continuousOn hc.continuousOn hSmall (ε:=1)
  · exact WienerPhysicalDensityFlow.aestronglyMeasurable_density hρ hη hg.continuousOn hc.continuousOn hSmall (ε:=ε)
  · intro τ hτ
    have ht:=WienerPhysicalDensityFlow.clock_mem hη hτ
    simpa only [one_smul] using WienerPhysicalCentroid.physical_density_first_moment hρ.le hη 1 g c
      ((hSmall _ ht).le) (hGood _ ht).2.1 (hGood _ ht).1

end EulerLean.Patch.WienerUniformRestartPhysicalC0

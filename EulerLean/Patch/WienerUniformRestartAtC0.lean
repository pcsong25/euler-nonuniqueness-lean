import EulerLean.Patch.WienerUniformRestartMaterialC0
import EulerLean.Euler.RestartedCanonicalScaling
import EulerLean.Patch.SourceInitialRearrangement

/-!
# Actual C0 graph restart on the original physical clock

Source PDF pp.86--87. Restart the original RLF and exact transported tag
at the ACTUAL time t0. Transfer the genuine available-strip initial
profile by AE congruence before calling the uniform C0 material producer
ONCE. The SAME compact scalar exterior is shifted in time only; true
closed spatial gradient/Hessian C0 is composed with this translation.

The exact numerical horizon, graph, center, moving strip, physical maps,
coefficient jets and eta-squared clock survive. The conclusion identifies
the original tag at t0+t, so no inherited physical age or phase is reset.
No temporal infinity, original future carrier or uniform continuation is
assumed. The original current graph and local exterior data are honest
restart inputs; global continuation remains separate.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerUniformRestartAtC0
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerAreaChart
open WienerAreaChartGeometry
open scoped Topology
local notation "E" => Space ℤ


theorem exists_representation {ρ κ:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hκq:κ≤1/4)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) (hHigh:low g₀=0)
    {H t₀ Ptime R A η ε Ubound eStop : ℝ} (ht₀ : 0≤t₀)
    (hPtime : 0<Ptime) (hEnd : t₀+Ptime≤H)
    (hR : 0 < R) (hA : 0 ≤ A) (hη : 0 < η) (hηR : η ≤ R/16) (hε : ε ≠ 0)
    (hStop0:0<eStop) (hStopCap:eStop≤min (R/64) (1/1024:ℝ)) (hInitial:‖g₀‖≤eStop/8)
    {b : Plane} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ : ℝ → Plane → ℝ}
    {μ₀ : Plane→ℝ} (htransport : Flow.ExactTransportOn H μ μ₀ X)
    (hInitialAE : μ t₀=ᵐ[volume]
      WienerSlowPhysicalEvolution.initialDensity (hρ.trans hrk).le η b g₀)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 H)).prod (volume : Measure Plane)))
    {Pe : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hsPe : ∀ t∈Icc t₀ (t₀+Ptime), ∀ x∉K, Pe (t,x)=0)
    (hPe : ∀ t∈Icc t₀ (t₀+Ptime), ContDiff ℝ (⊤:ℕ∞) (fun x=>Pe (t,x)))
    (hG : ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Pe (p.1,x)) p.2)
      (Icc t₀ (t₀+Ptime) ×ˢ univ))
    (hH : ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Pe (p.1,x))) p.2)
      (Icc t₀ (t₀+Ptime) ×ˢ univ))
    (hCurl : ∀ t∈Icc t₀ (t₀+Ptime), ∀ x∈Metric.ball b (4*R),
      PlanarConvection.curlMap
        (fderiv ℝ (fun y=>StreamTestDerivatives.streamTest Pe (t,y)) x)=0)
    (hBound : ∀ t∈Icc t₀ (t₀+Ptime), ∀ x∈Metric.ball b (4*R),
      ‖fderiv ℝ (fun y=>StreamTestDerivatives.streamTest Pe (t,y)) x‖≤A)
    (hSpeed0 : 0≤Ubound)
    (hSpeedBound : ∀ t∈Icc t₀ (t₀+Ptime), ∀ x∈Metric.closedBall b (R/4),
      ‖StreamTestDerivatives.streamTest Pe (t,x)‖≤Ubound)
    (hfield : ∀ t∈Icc t₀ (t₀+Ptime), ∀ x∈Metric.closedBall b R,
      u t x=canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+
        StreamTestDerivatives.streamTest Pe (t,x)) :
    ∃ T > 0,T=WienerUniformRestartNormal.horizon ε κ ρ Ptime (R/4) A η Ubound eStop ∧ η^2*T ≤ Ptime ∧ ∃v>0,
      v=(3/2:ℝ)*(32768*|ε| *eStop+2000*A*η^2)+eStop ∧
      (∀t∈Icc (0:ℝ) T,ρ<κ-v*t ∧ κ-v*t≤κ) ∧ ∃ g : ℝ → E, ∃ c : ℝ → Plane,
      ContDiffOn ℝ 1 g (Ioo 0 T) ∧ Continuous g ∧ Continuous c ∧ g 0=WienerRadiusRestriction.radiusOperator hrk.le 1 g₀ ∧ c 0=b ∧
      (∀ t ∈ Icc (0 : ℝ) T, WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m => CircularMultiplier.weight ρ 2 m*
          ‖coefficients (CircularMultiplier.weight ρ 1) (g t) m‖) ∧ ‖c t-b‖<R/4) ∧
      (∀t∈Icc (0:ℝ) T,Summable (fun m=>CircularMultiplier.weight (κ-v*t) 1 m*
          ‖coefficients (CircularMultiplier.weight ρ 1) (g t) m‖) ∧
        CircularMultiplier.wienerNorm (κ-v*t) 1 (coefficients (CircularMultiplier.weight ρ 1) (g t))≤
          min (‖g₀‖+2000*A*η^2*t) eStop) ∧
      (∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt c
        (η • WienerCoreIntervalField.mean hρ.le η (fun p=>Pe (t₀+p.1,p.2)) g c t) t) ∧
      (∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (CircularMultiplier.weight ρ 1) (g s) m)
        (if 2≤|(m:ℝ)| then CircularMultiplier.diagonal ε (coefficients (CircularMultiplier.weight ρ 1) (g t)) m+
          ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g t) m+
          WienerSourceNormalRate.forcing hρ.le η (fun x=>StreamTestDerivatives.streamTest (fun p=>Pe (t₀+p.1,p.2)) (η^2*t,x)) (c t) (g t) m else 0) t) ∧
      let μA := WienerPhysicalDensityFlow.density hρ.le 1 η g c
      let ωA := WienerPhysicalDensityFlow.density hρ.le ε η g c
      let uA := PrescribedPatchWeakTransport.drift ωA (StreamTestDerivatives.streamTest (fun p=>Pe (t₀+p.1,p.2)))
      let XA := IntervalContinuousFlow.forward (η^2*T) uA
      let YA := IntervalContinuousFlow.inverse (η^2*T) uA
      Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) uA XA YA ∧
      Flow.ExactTransportOn (η^2*T) μA (WienerSlowPhysicalEvolution.initialDensity (hρ.trans hrk).le η b g₀) XA ∧
      Flow.ExactTransportOn (η^2*T) ωA (fun x => ε*WienerSlowPhysicalEvolution.initialDensity (hρ.trans hrk).le η b g₀ x) XA ∧
      AEStronglyMeasurable (Function.uncurry μA)
        (((volume : Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume : Measure Plane)) ∧
      AEStronglyMeasurable (Function.uncurry ωA)
        (((volume : Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume : Measure Plane)) ∧
      ∀ t ∈ Icc (0 : ℝ) (η^2*T), μ (t₀+t) =ᵐ[volume] μA t ∧
        canonicalVelocity (μ (t₀+t)) = canonicalVelocity (μA t) ∧
        Integrable (fun x : Plane => μ (t₀+t) x • x) volume ∧ (∫ x : Plane, μ (t₀+t) x • x)=c (t/η^2) := by
  let ν := Flow.RestartedIntervalFlow.density t₀ μ
  let u₀ := Flow.RestartedIntervalFlow.velocity t₀ u
  let X₀ := Flow.RestartedIntervalFlow.forward t₀ X Y
  let Y₀ := Flow.RestartedIntervalFlow.inverse t₀ X Y
  let Pe₀ : ℝ×Plane→ℝ := fun p=>Pe (t₀+p.1,p.2)
  have hflow₀ := Flow.RestartedIntervalFlow.regularFlow hflow ht₀ hPtime.le hEnd
  have hTr := Flow.RestartedIntervalFlow.exactTransport hflow ht₀ hPtime.le hEnd htransport
  have hTr₀ : Flow.ExactTransportOn Ptime ν
      (WienerSlowPhysicalEvolution.initialDensity (hρ.trans hrk).le η b g₀) X₀ :=
    (SourceInitialRearrangement.exactTransportOn_congr_initial hInitialAE).mp hTr
  have hq := MeasureTheory.QuasiMeasurePreserving.prodMap
    (Euler.RestartedCanonicalScaling.quasiMeasurePreserving_shift ht₀ hEnd)
    (Measure.QuasiMeasurePreserving.id (volume:Measure Plane))
  have hν : AEMeasurable (Function.uncurry ν)
      (((volume:Measure ℝ).restrict (Icc 0 Ptime)).prod (volume:Measure Plane)) :=
    hμ.comp_quasiMeasurePreserving hq
  have ht (t:ℝ) (ht:t∈Icc (0:ℝ) Ptime) : t₀+t∈Icc t₀ (t₀+Ptime) :=
    ⟨le_add_of_nonneg_right ht.1,by linarith only [ht.2]⟩
  have hMap : Continuous (fun p:ℝ×Plane=>(t₀+p.1,p.2)) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  have hMaps : MapsTo (fun p:ℝ×Plane=>(t₀+p.1,p.2))
      (Icc (0:ℝ) Ptime ×ˢ univ) (Icc t₀ (t₀+Ptime) ×ˢ univ) :=
    fun p hp=>⟨ht p.1 hp.1,hp.2⟩
  have hG₀ : ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Pe₀ (p.1,x)) p.2)
      (Icc (0:ℝ) Ptime ×ˢ univ) := hG.comp hMap.continuousOn hMaps
  have hH₀ : ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Pe₀ (p.1,x))) p.2)
      (Icc (0:ℝ) Ptime ×ˢ univ) := hH.comp hMap.continuousOn hMaps
  have hResult := WienerUniformRestartMaterialC0.exists_representation hρ hrk hκq g₀ hReal hHigh
    hPtime hR hA hη hηR hε hStop0 hStopCap hInitial hflow₀ hTr₀ hν hK
    (fun t ht' x hx=>hsPe (t₀+t) (ht t ht') x hx)
    (fun t ht'=>hPe (t₀+t) (ht t ht')) hG₀ hH₀
    (fun t ht' x hx=>hCurl (t₀+t) (ht t ht') x hx)
    (fun t ht' x hx=>hBound (t₀+t) (ht t ht') x hx) hSpeed0
    (fun t ht' x hx=>hSpeedBound (t₀+t) (ht t ht') x hx)
    (fun t ht' x hx=>hfield (t₀+t) (ht t ht') x hx)
  exact hResult

end EulerLean.Patch.WienerUniformRestartAtC0

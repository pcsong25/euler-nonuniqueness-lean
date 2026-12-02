import EulerLean.Patch.WienerUniformRestartPhysicalC0
import EulerLean.Patch.EntireExteriorC0TagIdentification
import EulerLean.Patch.OriginalWienerTagIdentification
import EulerLean.Patch.InitialClusterEnergy

/-!
# Original material tag on the exact uniform C0 restart horizon

Source PDF pp.86--87. ONE actual uniform C0 physical producer gives the
shape, center, explicit horizon, moving strip, coefficient jets and SAME
physical flow. Its literal radial carrier lies strictly inside the local
matching ball. Whole-interval C0 nonlinear identification then identifies
the original transported tag on the ENTIRE unchanged physical horizon.

The same compact scalar exterior has spatially smooth slices and closed
continuous spatial gradient/Hessian. No temporal infinity, original future
carrier, desired tag identity or new phase is input. Actual initial chart
properties and current weighted first integrability are proved before the
original centroid identity. Local curl, gradient, speed and initial small
chart bounds remain honest data. Uniform continuation and comparison are
separate obligations.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerUniformRestartMaterialC0
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerAreaChart
open WienerAreaChartGeometry
open scoped Topology
local notation "E" => Space ℤ


theorem exists_representation {ρ κ:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hκq:κ≤1/4)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) (hHigh:low g₀=0)
    {Ptime R A η ε Ubound eStop : ℝ} (hPtime : 0 < Ptime)
    (hR : 0 < R) (hA : 0 ≤ A) (hη : 0 < η) (hηR : η ≤ R/16) (hε : ε ≠ 0)
    (hStop0:0<eStop) (hStopCap:eStop≤min (R/64) (1/1024:ℝ)) (hInitial:‖g₀‖≤eStop/8)
    {b : Plane} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn Ptime u X Y)
    {μ : ℝ → Plane → ℝ}
    (htransport : Flow.ExactTransportOn Ptime μ (WienerSlowPhysicalEvolution.initialDensity (hρ.trans hrk).le η b g₀) X)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 Ptime)).prod (volume : Measure Plane)))
    {Pe : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hsPe : ∀ t∈Icc (0:ℝ) Ptime, ∀ x∉K, Pe (t,x)=0)
    (hPe : ∀ t∈Icc (0:ℝ) Ptime, ContDiff ℝ (⊤:ℕ∞) (fun x=>Pe (t,x)))
    (hG : ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Pe (p.1,x)) p.2)
      (Icc (0:ℝ) Ptime ×ˢ univ))
    (hH : ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Pe (p.1,x))) p.2)
      (Icc (0:ℝ) Ptime ×ˢ univ))
    (hCurl : ∀ t∈Icc (0:ℝ) Ptime, ∀ x∈Metric.ball b (4*R),
      PlanarConvection.curlMap
        (fderiv ℝ (fun y=>StreamTestDerivatives.streamTest Pe (t,y)) x)=0)
    (hBound : ∀ t∈Icc (0:ℝ) Ptime, ∀ x∈Metric.ball b (4*R),
      ‖fderiv ℝ (fun y=>StreamTestDerivatives.streamTest Pe (t,y)) x‖≤A)
    (hSpeed0 : 0≤Ubound)
    (hSpeedBound : ∀ t∈Icc (0:ℝ) Ptime, ∀ x∈Metric.closedBall b (R/4),
      ‖StreamTestDerivatives.streamTest Pe (t,x)‖≤Ubound)
    (hfield : ∀ t∈Icc (0:ℝ) Ptime, ∀ x∈Metric.closedBall b R,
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
        (η • WienerCoreIntervalField.mean hρ.le η Pe g c t) t) ∧
      (∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (CircularMultiplier.weight ρ 1) (g s) m)
        (if 2≤|(m:ℝ)| then CircularMultiplier.diagonal ε (coefficients (CircularMultiplier.weight ρ 1) (g t)) m+
          ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g t) m+
          WienerSourceNormalRate.forcing hρ.le η (fun x=>StreamTestDerivatives.streamTest Pe (η^2*t,x)) (c t) (g t) m else 0) t) ∧
      let μA := WienerPhysicalDensityFlow.density hρ.le 1 η g c
      let ωA := WienerPhysicalDensityFlow.density hρ.le ε η g c
      let uA := PrescribedPatchWeakTransport.drift ωA (StreamTestDerivatives.streamTest Pe)
      let XA := IntervalContinuousFlow.forward (η^2*T) uA
      let YA := IntervalContinuousFlow.inverse (η^2*T) uA
      Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) uA XA YA ∧
      Flow.ExactTransportOn (η^2*T) μA (WienerSlowPhysicalEvolution.initialDensity (hρ.trans hrk).le η b g₀) XA ∧
      Flow.ExactTransportOn (η^2*T) ωA (fun x => ε*WienerSlowPhysicalEvolution.initialDensity (hρ.trans hrk).le η b g₀ x) XA ∧
      AEStronglyMeasurable (Function.uncurry μA)
        (((volume : Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume : Measure Plane)) ∧
      AEStronglyMeasurable (Function.uncurry ωA)
        (((volume : Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume : Measure Plane)) ∧
      ∀ t ∈ Icc (0 : ℝ) (η^2*T), μ t =ᵐ[volume] μA t ∧
        canonicalVelocity (μ t) = canonicalVelocity (μA t) ∧
        Integrable (fun x : Plane => μ t x • x) volume ∧ (∫ x : Plane, μ t x • x)=c (t/η^2) := by
  let S := Metric.ball b (4*R)
  have hBalls : ∀ c' ∈ Metric.closedBall b (R/4), Metric.closedBall c' R ⊆ S := by
    intro c' hc' x hx
    have hh := dist_triangle x c' b
    have hcB : dist c' b ≤ R/4 := hc'
    have hxB : dist x c' ≤ R := hx
    change dist x b < 4*R
    linarith
  obtain ⟨T,hT,hExact,hTP,v,hv,hRate,hStrip,g,c,hgC1,hg,hcPath,hg0,hc0,
      hGood,hMoving,hCD,hCoef,hFlow,hTr,hTrSigned,hμA,hωA,hFirstA⟩ :=
    WienerUniformRestartPhysicalC0.exists_local_evolution ε hρ hrk hκq g₀ hReal hHigh
      hPtime hK hsPe hPe hG hH Metric.isOpen_ball (convex_ball b (4*R)) hCurl
      (by positivity : 0<R/4) hR hA hBalls hBound hSpeed0 hSpeedBound hη
      (by linarith : η≤R/4) hStop0
      (by simpa only [div_div,show (4:ℝ)*16=64 from by norm_num] using hStopCap) hInitial
  have hInitial64:‖g₀‖≤1/64:=hInitial.trans (by
    have hh:=hStopCap.trans (min_le_right (R/64) (1/1024:ℝ));linarith)
  have hInit:=WienerSlowPhysicalEvolution.initialDensity_properties
    (hρ.trans hrk).le hη b g₀ hInitial64
  have hpos:∀ᵐx∂(volume:Measure Plane),0 ≤ WienerSlowPhysicalEvolution.initialDensity
      (hρ.trans hrk).le η b g₀ x:=Eventually.of_forall hInit.2.2.1
  have hsInit:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall b (2*η)→
      WienerSlowPhysicalEvolution.initialDensity (hρ.trans hrk).le η b g₀ x=0:=
    Eventually.of_forall hInit.2.2.2
  have hphysical : 0<η^2*T := mul_pos (sq_pos_of_pos hη) hT
  have hSub : Icc (0:ℝ) (η^2*T) ⊆ Icc (0:ℝ) Ptime := Icc_subset_Icc le_rfl hTP
  have hμshort := hμ.mono_measure (show
      (((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)) ≤
        (((volume:Measure ℝ).restrict (Icc 0 Ptime)).prod (volume:Measure Plane)) from
    Measure.prod_mono (Measure.restrict_mono hSub le_rfl) le_rfl)
  let μA := WienerPhysicalDensityFlow.density hρ.le 1 η g c
  have hω : PrescribedExteriorTagTransport.density ε μA =
      WienerPhysicalDensityFlow.density hρ.le ε η g c := by
    funext t x
    simp only [PrescribedExteriorTagTransport.density,μA,WienerPhysicalDensityFlow.density,one_mul]
  have hFlowA : Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T)
      (PrescribedPatchWeakTransport.drift (PrescribedExteriorTagTransport.density ε μA)
        (StreamTestDerivatives.streamTest Pe))
      (IntervalContinuousFlow.forward (η^2*T) (PrescribedPatchWeakTransport.drift
        (WienerPhysicalDensityFlow.density hρ.le ε η g c) (StreamTestDerivatives.streamTest Pe)))
      (IntervalContinuousFlow.inverse (η^2*T) (PrescribedPatchWeakTransport.drift
        (WienerPhysicalDensityFlow.density hρ.le ε η g c) (StreamTestDerivatives.streamTest Pe))) := by
    simpa only [hω] using hFlow
  have hsA : ∀t∈Icc (0:ℝ) (η^2*T), ∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall b (R/2) → μA t x=0 := by
    intro t ht
    apply Eventually.of_forall
    intro x hout
    by_contra hn
    have hcB := (hGood _ (WienerPhysicalDensityFlow.clock_mem hη ht)).2.2.2.2
    have hball : x∈Metric.closedBall (c (t/η^2)) (2*η) := by
      by_contra hOutside
      apply hn
      change 1*TranslatedRadialDensityPath.density η (c (t/η^2))
        (WienerRadialChart.radius hρ.le (coordinate hρ.le (g (t/η^2)))) x=0
      rw [one_mul]
      apply WienerPhysicalCentroid.physical_carrier hη
        (fun θ=>(WienerRadiusGeometry.radius_bounds hρ.le _
          ((hGood _ (WienerPhysicalDensityFlow.clock_mem hη ht)).2.2.1.trans (by norm_num)) θ).2)
      simpa only [mul_comm η 2] using hOutside
    apply hout
    exact Metric.closedBall_subset_closedBall' (by
      rw [dist_eq_norm]
      linarith) hball
  have hID := EntireExteriorC0TagIdentification.eq_of_actual_candidate hphysical hε
    ⟨(by positivity : 0≤2*η),(by linarith : 2*η<R)⟩
    ⟨(by positivity : 0≤R/2),(by linarith : R/2<R)⟩
    (hflow.restrict hphysical.le hTP) (htransport.restrict hTP)
    (hInit.1 1) (hInit.1 ⊤) hInit.2.1 hpos hsInit hμshort hK
    (fun t ht=>hsPe t (hSub ht)) (fun t ht=>hPe t (hSub ht))
    (hG.mono (fun p hp=>⟨hSub hp.1,hp.2⟩))
    (hH.mono (fun p hp=>⟨hSub hp.1,hp.2⟩))
    (fun t ht=>hfield t (hSub ht)) hFlowA hTr hμA.aemeasurable hsA
  refine ⟨T,hT,hExact,hTP,v,hv,hRate,hStrip,g,c,hgC1,hg,hcPath,hg0,hc0,
    hGood,hMoving,hCD,hCoef,hFlow,hTr,hTrSigned,hμA,hωA,?_⟩
  intro t ht
  have hs := WienerPhysicalDensityFlow.clock_mem hη ht
  have hfirst := OriginalWienerTagIdentification.first_moment_of_identification hρ.le
    hη g c ((hGood _ hs).2.2.1.trans (by norm_num)) (hGood _ hs).2.1 (hGood _ hs).1 (hID t ht).1
  exact ⟨(hID t ht).1,(hID t ht).2,hfirst.1,hfirst.2⟩

end EulerLean.Patch.WienerUniformRestartMaterialC0

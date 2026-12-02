/-
ONE slow nonzero-initial source-only coefficient/physical construction,
source PDF86--87. The slow near-normal producer is called ONCE; its SAME
g/c, exact slope and literal moving norm survive physical transport and
actual normal-to-coefficient recovery. The physical compact exterior is
constructed from ORIGINAL physical spacetime smoothness after selecting
that center, without inferring smoothness in a moving frame.
The initial density is the actual available-kappa radial chart, with
profile equality under restriction proved before transport is rewritten.
All RLF/transport, coefficient jets and weighted centroid are conclusions.
No uniform lifespan, material budget on approximants or continuation is
claimed; these are later applications to this SAME selected material path.
-/
import EulerLean.Patch.WienerNormalTransport
import EulerLean.Patch.WienerNormalCoefficientRecovery
import EulerLean.Patch.WienerSlowNearInitialNormalEvolution

noncomputable section
namespace EulerLean.Patch.WienerSlowPhysicalEvolution
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerAreaChart
open WienerAreaChartGeometry
open scoped Topology
local notation "E" => Space ℤ


def initialDensity {κ:ℝ} (hκ:0≤κ) (η:ℝ) (b:Plane) (g₀:E):Plane→ℝ:=
  TranslatedRadialDensityPath.density η b
    (WienerRadialChart.radius hκ (WienerAreaChart.coordinate hκ g₀))

theorem initialDensity_radius {ρ κ:ℝ} (hρ:0≤ρ) (hκ:0≤κ) (hrk:ρ≤κ)
    (η:ℝ) (b:Plane) (g₀:E) (hg:‖g₀‖≤1/64):
    initialDensity hρ η b (WienerRadiusRestriction.radiusOperator hrk 1 g₀)=
      initialDensity hκ η b g₀:=by
  have he:=WienerChartRadiusCompatibility.physical_radial_coefficients hρ hκ hrk g₀ hg
  change TranslatedRadialDensityPath.density η b (FourierRadialConstraints.profile
    (radialCoefficients hρ (WienerRadiusRestriction.radiusOperator hrk 1 g₀)))=_
  rw [he]
  rfl

theorem initialDensity_properties {κ η:ℝ} (hκ:0≤κ) (hη:0<η)
    (b:Plane) (g₀:E) (hg:‖g₀‖≤1/64):
    (∀p:ENNReal,MemLp (initialDensity hκ η b g₀) p volume) ∧
      HasCompactSupport (initialDensity hκ η b g₀) ∧
      (∀x,0 ≤ initialDensity hκ η b g₀ x) ∧
      ∀x,x∉Metric.closedBall b (2*η)→initialDensity hκ η b g₀ x=0:=by
  let R:=WienerRadialChart.radius hκ (WienerAreaChart.coordinate hκ g₀)
  have hRC:Continuous R:=(WienerAreaChartGeometry.contDiff_one_radius hκ g₀).continuous
  have hR:Continuous (Function.uncurry (fun _:Unit=>R)):=hRC.comp continuous_snd
  have hB (θ:ℝ):R θ≤2:=(WienerRadiusGeometry.radius_bounds hκ g₀ hg θ).2
  have hs (x:Plane) (hx:x∉Metric.closedBall b (2*η)):initialDensity hκ η b g₀ x=0:=by
    apply WienerPhysicalCentroid.physical_carrier hη hB b x
    simpa only [mul_comm η 2] using hx
  refine ⟨fun p=>TranslatedRadialDensityPath.memLp hη hR (c:=fun _:Unit=>b) () p,?_,?_,hs⟩
  · apply (isCompact_closedBall b (2*η)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra hout
    exact hx (hs x hout)
  · intro x
    change 0≤TranslatedRadialDensityPath.density η b R x
    rw [TranslatedRadialDensityPath.density_eq]
    exact mul_nonneg (sq_nonneg _) (RadialPatchMeanContinuity.density_nonneg_le _ _).1

theorem exists_local_evolution (ε:ℝ) {ρ κ:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hκq:κ≤1/4)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) (hHigh:low g₀=0) {Ptime:ℝ} (hPtime:0<Ptime)
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    {S:Set Plane} (hS:IsOpen S) (hconv:Convex ℝ S)
    (hCover:Icc (0:ℝ) Ptime ×ˢ S ⊆ U)
    (hCurl:∀t∈Icc (0:ℝ) Ptime,∀x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b:Plane} {r R A η eStop:ℝ} (hr:0<r) (hR:0<R) (hA0:0≤A)
    (hBalls:∀c∈Metric.closedBall b r,Metric.closedBall c R⊆S)
    (hA:∀t∈Icc (0:ℝ) Ptime,∀x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη:0<η) (hηR:η≤R/4) (hStop0:0<eStop)
    (hStopCap:eStop≤min (r/8) (1/1024:ℝ)) (hInitial:‖g₀‖≤eStop/8):
    ∃T>0,η^2*T≤Ptime ∧ ∃v>0,
      v=(3/2:ℝ)*(32768*|ε| *eStop+2000*A*η^2)+eStop ∧
      (∀t∈Icc (0:ℝ) T,ρ<κ-v*t ∧ κ-v*t≤κ) ∧ ∃g:ℝ→E,∃c:ℝ→Plane,
      ContDiffOn ℝ 1 g (Ioo 0 T) ∧ Continuous g ∧ Continuous c ∧ g 0=WienerRadiusRestriction.radiusOperator hrk.le 1 g₀ ∧ c 0=b ∧
      (∀t∈Icc (0:ℝ) T,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m=>CircularMultiplier.weight ρ 2 m*
          ‖coefficients (CircularMultiplier.weight ρ 1) (g t) m‖) ∧ ‖c t-b‖<r) ∧
      (∀t∈Icc (0:ℝ) T,Summable (fun m=>CircularMultiplier.weight (κ-v*t) 1 m*
          ‖coefficients (CircularMultiplier.weight ρ 1) (g t) m‖) ∧
        CircularMultiplier.wienerNorm (κ-v*t) 1 (coefficients (CircularMultiplier.weight ρ 1) (g t))≤
          min (‖g₀‖+2000*A*η^2*t) eStop) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt c
        (η • RadialExteriorOperator.mean η (V (η^2*t)) (c t) (radialCoefficients hρ.le (g t))) t) ∧
      (∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (CircularMultiplier.weight ρ 1) (g s) m)
        (if 2≤|(m:ℝ)| then CircularMultiplier.diagonal ε (coefficients (CircularMultiplier.weight ρ 1) (g t)) m+
          ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g t) m+
          WienerSourceNormalRate.forcing hρ.le η (V (η^2*t)) (c t) (g t) m else 0) t) ∧
      ∃Pe:ℝ×Plane→ℝ,∃N:Set (ℝ×Plane),
        ContDiff ℝ (⊤:ℕ∞) Pe ∧ HasCompactSupport Pe ∧ IsOpen N ∧ N⊆U ∧
        (∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),(η^2*s,x)∈N) ∧
        EqOn (StreamTestDerivatives.streamTest Pe) (Function.uncurry V) N ∧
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
  have hVC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) Ptime ×ˢ S):=
    hV.continuousOn.mono hCover
  have hDV:∀t∈Icc (0:ℝ) Ptime,DifferentiableOn ℝ (V t) S:=by
    intro t ht x hx
    have hAt:=hV.contDiffAt (hU.mem_nhds (hCover (show (t,x)∈Icc (0:ℝ) Ptime ×ˢ S from ⟨ht,hx⟩)))
    have hComp:=hAt.comp x (contDiffAt_const.prodMk contDiffAt_id)
    exact (hComp.differentiableAt (by simp)).differentiableWithinAt
  have hDivS:∀t∈Icc (0:ℝ) Ptime,∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0:=by
    intro t ht x hx
    simpa only [PlanarDivCurl.divergenceMap_apply] using hDiv (t,x) (hCover ⟨ht,hx⟩)
  obtain ⟨T,hT,hTP,v,hv,hSpeed,hStrip,g,c,hgC1,hg,hc,hg0,hc0,hGood,hMoving,hHD⟩:=
    WienerSlowNearInitialNormalEvolution.exists_local_evolution ε hρ hrk hκq g₀ hReal hHigh hPtime hS hconv hVC hDV hDivS hCurl
      hr hR hA0 hBalls hA hη hηR hStop0 hStopCap hInitial
  have hSmall (s:ℝ) (hs:s∈Icc (0:ℝ) T):‖g s‖<1/64:=
    (hGood s hs).2.2.1.trans_lt (by norm_num)
  have hTube:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (4*η),(η^2*s,x)∈U:=by
    intro s hs x hx
    have ht:η^2*s∈Icc (0:ℝ) Ptime:=
      ⟨mul_nonneg (sq_nonneg η) hs.1,(mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)).trans hTP⟩
    have hb:c s∈Metric.closedBall b r:=by
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact (hGood s hs).2.2.2.2.le
    exact hCover ⟨ht,hBalls _ hb (Metric.closedBall_subset_closedBall (by linarith) hx)⟩
  have hCoef:∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (CircularMultiplier.weight ρ 1) (g s) m)
      (if 2≤|(m:ℝ)| then CircularMultiplier.diagonal ε (coefficients (CircularMultiplier.weight ρ 1) (g t)) m+
        ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g t) m+
        WienerSourceNormalRate.forcing hρ.le η (V (η^2*t)) (c t) (g t) m else 0) t:=by
    intro t ht
    have hgt:HasDerivAt g (deriv g t) t:=
      ((hgC1.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
    have hHigh:∀ᶠs in 𝓝 t,low (g s)=0:=by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hGood s (Ioo_subset_Icc_self hs)).2.1
    have hReal:∀ᶠs in 𝓝 t,WienerReality.reality (g s)=g s:=by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hGood s (Ioo_subset_Icc_self hs)).1
    have htime:η^2*t∈Icc (0:ℝ) Ptime:=
      ⟨mul_nonneg (sq_nonneg η) ht.1.le,(mul_le_mul_of_nonneg_left ht.2.le (sq_nonneg η)).trans hTP⟩
    have hball:Metric.closedBall (c t) R⊆S:=hBalls _ (by
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact (hGood t (Ioo_subset_Icc_self ht)).2.2.2.2.le)
    exact WienerNormalCoefficientRecovery.coefficient_equation hρ.le (hrk.le.trans hκq) hgt
      ((hGood t (Ioo_subset_Icc_self ht)).2.2.1.trans_lt (by norm_num)) hHigh hReal
      (hGood t (Ioo_subset_Icc_self ht)).2.2.2.1 hS (hDV _ htime) (hDivS _ htime) (hCurl _ htime)
      hR hball (fun x hx=>hA _ htime _ (hball (Metric.sphere_subset_closedBall hx))) hη hηR ε
      (hHD t ht).2
  obtain ⟨Pe,N,hPe,hcPe,hN,hNU,hTN,hEq,hFlow,hμT,hωT,hμASM,hωASM,hFirst⟩:=
    WienerNormalTransport.exists_transport hρ hη hT ε hgC1 hg.continuousOn hc.continuousOn
      (fun s hs=>(hGood s hs).2.2.1) (fun s hs=>(hGood s hs).1)
      (fun s hs=>(hGood s hs).2.1) hU hV hDiv hTube
      (fun s hs=>(hHD s hs).1) (fun s hs=>(hHD s hs).2)
  have hInitial64:‖g₀‖≤1/64:=hInitial.trans (by
    have hh:=hStopCap.trans (min_le_right (r/8) (1/1024:ℝ));linarith)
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
  exact ⟨T,hT,hTP,v,hv,hSpeed,hStrip,g,c,hgC1,hg,hc,hg0,hc0,hGood,hMoving,(fun s hs=>(hHD s hs).1),hCoef,
    Pe,N,hPe,hcPe,hN,hNU,hTN,hEq,hFlow,hμT,hωT,hμASM,hωASM,hFirst⟩

end EulerLean.Patch.WienerSlowPhysicalEvolution

import EulerLean.Patch.PrescribedExteriorC0LocalProfileGraph
import EulerLean.Euler.RestartedCanonicalScaling
import EulerLean.Patch.SourceInitialRearrangement

/-!
# A genuine positive-physical-time restart with the SAME prescribed stream

The original RLF yields the actual maps X(t0+s,Y(t0,a)) and
X(t0,Y(t0+s,x)), with no velocity factor. Initial transport is first
rewritten through ONLY the AE identity of the original tag at t0 with
its available-kappa profile. Restricted translation times identity
pulls back joint AE data and the active field agreement.

The SAME Pe is translated literally by t0. Its actual spatial slices,
gradient/Hessian continuity, common compact carrier and local curl and
bounds transfer before the nonzero-profile constructor is called ONCE.
No new Pe, phase, candidate, current norm, moment, contour or ODE is an
input. The returned slope, full moving sum/min cap and coefficient ODE
are unchanged, and identification/moment hold at EVERY original closed
physical time in [t0,t0+eta^2*T]. No uniform lifespan, analytic-radius
lifting, global continuation or main theorem is asserted.
-/

noncomputable section
namespace EulerLean.Patch.PrescribedExteriorC0ProfileRestart
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerSlowPhysicalEvolution
open scoped Topology ENNReal
local notation "E" => Space ℤ

theorem exists_local_graph {H t₀ Ptime ε Γ ρ κ:ℝ}
    (ht₀:0≤t₀) (hPtime:0<Ptime) (hEnd:t₀+Ptime≤H) (hε:ε^2=1) (hΓ:0<Γ)
    (hρ:0<ρ) (hrk:ρ<κ) (hκq:κ≤1/4) (g₀:E)
    (hReal:WienerReality.reality g₀=g₀) (hHigh:low g₀=0)
    {η:ℝ} (hη:0<η) {b:Plane} {u X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y) {μ:ℝ→Plane→ℝ}
    {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
    (hInitialAE:μ t₀=ᵐ[volume]initialDensity (hρ.trans hrk).le η b g₀)
    (hμ:AEMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    {Pe:ℝ×Plane→ℝ} {K:Set Plane} (hK:IsCompact K)
    (hs:∀τ∈Icc t₀ (t₀+Ptime),∀x∉K,Pe (τ,x)=0)
    (hPe:∀τ∈Icc t₀ (t₀+Ptime),ContDiff ℝ (⊤:ℕ∞) (fun x=>Pe (τ,x)))
    (hG:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Pe (p.1,x)) p.2)
      (Icc t₀ (t₀+Ptime) ×ˢ univ))
    (hH:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Pe (p.1,x))) p.2)
      (Icc t₀ (t₀+Ptime) ×ˢ univ))
    (hfield:∀ᵐp∂(((volume:Measure ℝ).restrict (Icc t₀ (t₀+Ptime))).prod (volume:Measure Plane)),
      μ p.1 p.2≠0 → u p.1 p.2=
        canonicalVelocity (PrescribedExteriorTagTransport.density (ε*Γ) μ p.1) p.2+
          StreamTestDerivatives.streamTest Pe p)
    {S:Set Plane} (hS:IsOpen S) (hconv:Convex ℝ S)
    (hCurl:∀t∈Icc t₀ (t₀+Ptime),∀x∈S,
      PlanarConvection.curlMap (fderiv ℝ (fun y=>StreamTestDerivatives.streamTest Pe (t,y)) x)=0)
    {r R A eStop:ℝ} (hr:0<r) (hR:0<R) (hA0:0≤A)
    (hBalls:∀c∈Metric.closedBall b r,Metric.closedBall c R⊆S)
    (hA:∀t∈Icc t₀ (t₀+Ptime),∀x∈S,
      ‖fderiv ℝ (fun y=>StreamTestDerivatives.streamTest Pe (t,y)) x‖≤A)
    (hηR:η≤R/4) (hStop0:0<eStop) (hStopCap:eStop≤min (r/8) (1/1024:ℝ))
    (hInitial:‖g₀‖≤eStop/8) :
    ∃T>0,η^2*T≤Ptime ∧ ∃v>0,
      v=(3/2:ℝ)*(32768*|ε*Γ| *eStop+2000*A*η^2)+eStop ∧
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
      (∀t∈Ioo (0:ℝ) T,HasDerivAt c (η • WienerCoreIntervalField.mean hρ.le η (fun p:ℝ×Plane=>Pe (t₀+p.1,p.2)) g c t) t) ∧
      (∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (CircularMultiplier.weight ρ 1) (g s) m)
        (if 2≤|(m:ℝ)| then CircularMultiplier.diagonal (ε*Γ) (coefficients (CircularMultiplier.weight ρ 1) (g t)) m+
          ChartAreaNormalRemainder.reducedCoefficients hρ.le (ε*Γ) (g t) m+
          WienerSourceNormalRate.forcing hρ.le η (fun x=>StreamTestDerivatives.streamTest Pe (t₀+η^2*t,x))
            (c t) (g t) m else 0) t) ∧
      (∀s∈Ioo (0:ℝ) T,HasDerivAt (fun t=>TransportMoment.centroid μ (t₀+η^2*t))
        (η • WienerCoreIntervalField.mean hρ.le η (fun p:ℝ×Plane=>Pe (t₀+p.1,p.2)) g c s) s) ∧
      let μA:=WienerPhysicalDensityFlow.density hρ.le 1 η g c
      let ωA:=WienerPhysicalDensityFlow.density hρ.le (ε*Γ) η g c
      let uA:=PrescribedPatchWeakTransport.drift ωA (StreamTestDerivatives.streamTest (fun p:ℝ×Plane=>Pe (t₀+p.1,p.2)))
      let XA:=IntervalContinuousFlow.forward (η^2*T) uA
      let YA:=IntervalContinuousFlow.inverse (η^2*T) uA
      Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) uA XA YA ∧
        Flow.ExactTransportOn (η^2*T) μA (initialDensity (hρ.trans hrk).le η b g₀) XA ∧
        Flow.ExactTransportOn (η^2*T) ωA (fun x=>ε*Γ*initialDensity (hρ.trans hrk).le η b g₀ x) XA ∧
        AEStronglyMeasurable (Function.uncurry μA)
          (((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)) ∧
        AEStronglyMeasurable (Function.uncurry ωA)
          (((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)) ∧
        ∀τ∈Icc t₀ (t₀+η^2*T),μ τ=ᵐ[volume]μA (τ-t₀) ∧
          canonicalVelocity (μ τ)=canonicalVelocity (μA (τ-t₀)) ∧
          Integrable (fun x:Plane=>μ τ x • x) volume ∧ (∫x:Plane,μ τ x • x)=c ((τ-t₀)/η^2) := by
  let ν:=Flow.RestartedIntervalFlow.density t₀ μ
  let u₀:=Flow.RestartedIntervalFlow.velocity t₀ u
  let X₀:=Flow.RestartedIntervalFlow.forward t₀ X Y
  let Y₀:=Flow.RestartedIntervalFlow.inverse t₀ X Y
  let Pe₀:ℝ×Plane→ℝ:=fun p=>Pe (t₀+p.1,p.2)
  have hflow₀:=Flow.RestartedIntervalFlow.regularFlow hflow ht₀ hPtime.le hEnd
  have hTr:=Flow.RestartedIntervalFlow.exactTransport hflow ht₀ hPtime.le hEnd htransport
  have hTr₀:Flow.ExactTransportOn Ptime ν
      (initialDensity (hρ.trans hrk).le η b g₀) X₀:=
    (SourceInitialRearrangement.exactTransportOn_congr_initial hInitialAE).mp hTr
  have hq:=MeasureTheory.QuasiMeasurePreserving.prodMap
    (Euler.RestartedCanonicalScaling.quasiMeasurePreserving_shift ht₀ hEnd)
    (Measure.QuasiMeasurePreserving.id (volume:Measure Plane))
  have hν:AEMeasurable (Function.uncurry ν)
      (((volume:Measure ℝ).restrict (Icc 0 Ptime)).prod (volume:Measure Plane)):=
    hμ.comp_quasiMeasurePreserving hq
  have ht (s:ℝ) (hs:s∈Icc (0:ℝ) Ptime):t₀+s∈Icc t₀ (t₀+Ptime):=
    ⟨le_add_of_nonneg_right hs.1,by linarith only [hs.2]⟩
  have hMap:Continuous (fun p:ℝ×Plane=>(t₀+p.1,p.2)):=by fun_prop
  have hG₀:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Pe₀ (p.1,x)) p.2)
      (Icc (0:ℝ) Ptime ×ˢ univ):=
    hG.comp hMap.continuousOn (fun p hp=>⟨ht p.1 hp.1,hp.2⟩)
  have hH₀:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Pe₀ (p.1,x))) p.2)
      (Icc (0:ℝ) Ptime ×ˢ univ):=
    hH.comp hMap.continuousOn (fun p hp=>⟨ht p.1 hp.1,hp.2⟩)
  have hqLocal:=MeasureTheory.QuasiMeasurePreserving.prodMap
    ((measurePreserving_add_left (volume:Measure ℝ) t₀).quasiMeasurePreserving.restrict ht)
    (Measure.QuasiMeasurePreserving.id (volume:Measure Plane))
  have hField:∀ᵐp∂(((volume:Measure ℝ).restrict (Icc 0 Ptime)).prod (volume:Measure Plane)),
      ν p.1 p.2≠0 → u₀ p.1 p.2=
        canonicalVelocity (PrescribedExteriorTagTransport.density (ε*Γ) ν p.1) p.2+
          StreamTestDerivatives.streamTest Pe₀ p:=
    hqLocal.ae hfield
  obtain ⟨T,hT,hTP,v,hv,hSpeed,hStrip,g,c,hgC1,hg,hc,hg0,hc0,hGood,hMoving,hCD,hCoef,
      hJet,hFlowA,hTrA,hTrSigned,hμA,hωA,hIdent⟩:=
    PrescribedExteriorC0LocalProfileGraph.exists_local_graph (Pe:=Pe₀) hPtime hε hΓ hρ hrk hκq g₀ hReal hHigh
      hη hflow₀ hTr₀ hν hK (fun s hst x hx=>hs _ (ht s hst) x hx)
      (fun s hs=>hPe _ (ht s hs)) hG₀ hH₀ hField hS hconv
      (fun s hs x hx=>hCurl _ (ht s hs) x hx) hr hR hA0 hBalls
      (fun s hs x hx=>hA _ (ht s hs) x hx) hηR hStop0 hStopCap hInitial
  refine ⟨T,hT,hTP,v,hv,hSpeed,hStrip,g,c,hgC1,hg,hc,hg0,hc0,hGood,hMoving,hCD,hCoef,
    hJet,hFlowA,hTrA,hTrSigned,hμA,hωA,?_⟩
  intro τ hτ
  have hτ₀:τ-t₀∈Icc (0:ℝ) (η^2*T):=⟨by linarith only [hτ.1],by linarith only [hτ.2]⟩
  have hDensity:ν (τ-t₀)=μ τ:=by
    funext x
    simp only [ν,Flow.RestartedIntervalFlow.density,add_sub_cancel]
  simpa only [hDensity] using hIdent (τ-t₀) hτ₀

end EulerLean.Patch.PrescribedExteriorC0ProfileRestart

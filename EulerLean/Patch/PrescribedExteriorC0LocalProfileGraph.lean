import EulerLean.Patch.WienerSlowPhysicalEvolutionC0
import EulerLean.Patch.PrescribedExteriorC0TagIdentification
import EulerLean.Euler.IntervalFlowRestriction

/-!
# The ORIGINAL nonzero-chart tag has an actually constructed local C0 graph

The available-kappa initial density and ONE prescribed exterior are fixed
before the slow constructor selects the candidate. Genuine initial chart
memberships, compact support and nonnegativity are derived from its
actual small norm. The SAME slope, full moving weighted sum, min cap,
initial restriction and actual coefficient equation are retained.

Original RLF/transport/AE data restrict on the unchanged physical clock.
The actual candidate transport is constructed, then genuine prescribed
C0 uniqueness identifies the ORIGINAL unsigned tag at EVERY closed time.
Weighted integrability precedes its first-moment identity; that identity
then transfers the actual selected center jet to the ORIGINAL core-clock
centroid. Neither a candidate nor a current norm, moment, derivative,
normal equation or desired transport certificate is an input.

This is a local nonzero-profile identification/restart component, source
PDF pp.82--87. No Pe rechoice, phase change, uniform lifespan, continuation,
common stopped-regime producer or main-theorem completion is claimed.
-/

noncomputable section
namespace EulerLean.Patch.PrescribedExteriorC0LocalProfileGraph
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerSlowPhysicalEvolution
open scoped Topology ENNReal
local notation "E" => Space ℤ

theorem exists_local_graph {T₀ ε Γ ρ κ:ℝ} (hT₀:0<T₀) (hε:ε^2=1) (hΓ:0<Γ)
    (hρ:0<ρ) (hrk:ρ<κ) (hκq:κ≤1/4) (g₀:E)
    (hReal:WienerReality.reality g₀=g₀) (hHigh:low g₀=0)
    {η:ℝ} (hη:0<η) {b:Plane} {u X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T₀ u X Y) {μ:ℝ→Plane→ℝ}
    (htransport:Flow.ExactTransportOn T₀ μ (initialDensity (hρ.trans hrk).le η b g₀) X)
    (hμ:AEMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 T₀)).prod (volume:Measure Plane)))
    {Pe:ℝ×Plane→ℝ} {K:Set Plane} (hK:IsCompact K)
    (hs:∀τ∈Icc (0:ℝ) T₀,∀x∉K,Pe (τ,x)=0)
    (hPe:∀τ∈Icc (0:ℝ) T₀,ContDiff ℝ (⊤:ℕ∞) (fun x=>Pe (τ,x)))
    (hG:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Pe (p.1,x)) p.2)
      (Icc (0:ℝ) T₀ ×ˢ univ))
    (hH:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Pe (p.1,x))) p.2)
      (Icc (0:ℝ) T₀ ×ˢ univ))
    (hfield:∀ᵐp∂(((volume:Measure ℝ).restrict (Icc 0 T₀)).prod (volume:Measure Plane)),
      μ p.1 p.2≠0 → u p.1 p.2=
        canonicalVelocity (PrescribedExteriorTagTransport.density (ε*Γ) μ p.1) p.2+
          StreamTestDerivatives.streamTest Pe p)
    {S:Set Plane} (hS:IsOpen S) (hconv:Convex ℝ S)
    (hCurl:∀t∈Icc (0:ℝ) T₀,∀x∈S,
      PlanarConvection.curlMap (fderiv ℝ (fun y=>StreamTestDerivatives.streamTest Pe (t,y)) x)=0)
    {r R A eStop:ℝ} (hr:0<r) (hR:0<R) (hA0:0≤A)
    (hBalls:∀c∈Metric.closedBall b r,Metric.closedBall c R⊆S)
    (hA:∀t∈Icc (0:ℝ) T₀,∀x∈S,
      ‖fderiv ℝ (fun y=>StreamTestDerivatives.streamTest Pe (t,y)) x‖≤A)
    (hηR:η≤R/4) (hStop0:0<eStop) (hStopCap:eStop≤min (r/8) (1/1024:ℝ))
    (hInitial:‖g₀‖≤eStop/8) :
    ∃T>0,η^2*T≤T₀ ∧ ∃v>0,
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
      (∀t∈Ioo (0:ℝ) T,HasDerivAt c (η • WienerCoreIntervalField.mean hρ.le η Pe g c t) t) ∧
      (∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (CircularMultiplier.weight ρ 1) (g s) m)
        (if 2≤|(m:ℝ)| then CircularMultiplier.diagonal (ε*Γ) (coefficients (CircularMultiplier.weight ρ 1) (g t)) m+
          ChartAreaNormalRemainder.reducedCoefficients hρ.le (ε*Γ) (g t) m+
          WienerSourceNormalRate.forcing hρ.le η (fun x=>StreamTestDerivatives.streamTest Pe (η^2*t,x))
            (c t) (g t) m else 0) t) ∧
      (∀s∈Ioo (0:ℝ) T,HasDerivAt (fun t=>TransportMoment.centroid μ (η^2*t))
        (η • WienerCoreIntervalField.mean hρ.le η Pe g c s) s) ∧
      let μA:=WienerPhysicalDensityFlow.density hρ.le 1 η g c
      let ωA:=WienerPhysicalDensityFlow.density hρ.le (ε*Γ) η g c
      let uA:=PrescribedPatchWeakTransport.drift ωA (StreamTestDerivatives.streamTest Pe)
      let XA:=IntervalContinuousFlow.forward (η^2*T) uA
      let YA:=IntervalContinuousFlow.inverse (η^2*T) uA
      Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) uA XA YA ∧
        Flow.ExactTransportOn (η^2*T) μA (initialDensity (hρ.trans hrk).le η b g₀) XA ∧
        Flow.ExactTransportOn (η^2*T) ωA (fun x=>ε*Γ*initialDensity (hρ.trans hrk).le η b g₀ x) XA ∧
        AEStronglyMeasurable (Function.uncurry μA)
          (((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)) ∧
        AEStronglyMeasurable (Function.uncurry ωA)
          (((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)) ∧
        ∀τ∈Icc (0:ℝ) (η^2*T),μ τ=ᵐ[volume]μA τ ∧
          canonicalVelocity (μ τ)=canonicalVelocity (μA τ) ∧
          Integrable (fun x:Plane=>μ τ x • x) volume ∧ (∫x:Plane,μ τ x • x)=c (τ/η^2) := by
  obtain ⟨T,hT,hTP,v,hv,hSpeed,hStrip,g,c,hgC1,hg,hc,hg0,hc0,hGood,hMoving,hCD,hCoef,
      hFlowA,hTrA,hTrSigned,hμA,hωA,hMoment⟩:=
    WienerSlowPhysicalEvolutionC0.exists_local_evolution (ε*Γ) hρ hrk hκq g₀ hReal hHigh
      hT₀ hK hs hPe hG hH hS hconv hCurl hr hR hA0 hBalls hA hη hηR hStop0 hStopCap hInitial
  let μA:=WienerPhysicalDensityFlow.density hρ.le 1 η g c
  let ωA:=WienerPhysicalDensityFlow.density hρ.le (ε*Γ) η g c
  let uA:=PrescribedPatchWeakTransport.drift ωA (StreamTestDerivatives.streamTest Pe)
  let XA:=IntervalContinuousFlow.forward (η^2*T) uA
  let YA:=IntervalContinuousFlow.inverse (η^2*T) uA
  have hSigned:PrescribedExteriorTagTransport.density (ε*Γ) μA=ωA:=by
    funext τ x
    simp only [PrescribedExteriorTagTransport.density,μA,ωA,WienerPhysicalDensityFlow.density,one_mul]
  have hFlowSigned:Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T)
      (PrescribedPatchWeakTransport.drift (PrescribedExteriorTagTransport.density (ε*Γ) μA)
        (StreamTestDerivatives.streamTest Pe)) XA YA:=by
    rw [hSigned]
    exact hFlowA
  have hPhysical:0<η^2*T:=mul_pos (sq_pos_of_pos hη) hT
  have hSub:Icc (0:ℝ) (η^2*T)⊆Icc (0:ℝ) T₀:=Icc_subset_Icc le_rfl hTP
  have hMeasure:(((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane))≤
      (((volume:Measure ℝ).restrict (Icc 0 T₀)).prod (volume:Measure Plane)):=
    Measure.prod_mono (Measure.restrict_mono hSub le_rfl) le_rfl
  have hField:∀ᵐp∂(((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)),
      0<μ p.1 p.2 → u p.1 p.2=
        canonicalVelocity (PrescribedExteriorTagTransport.density (ε*Γ) μ p.1) p.2+
          StreamTestDerivatives.streamTest Pe p:=by
    filter_upwards [hfield.filter_mono (ae_mono hMeasure)] with p hp
    exact fun ha=>hp (ne_of_gt ha)
  have h64:‖g₀‖≤1/64:=hInitial.trans (by
    have hh:=hStopCap.trans (min_le_right (r/8) (1/1024:ℝ));linarith)
  have hInit:=initialDensity_properties (hρ.trans hrk).le hη b g₀ h64
  have hEq:=PrescribedExteriorC0TagIdentification.eq_of_signed_candidate hPhysical
    (hflow.restrict hPhysical.le hTP) (htransport.restrict hTP) (hInit.1 1) (hInit.1 ⊤)
    hInit.2.1 (Eventually.of_forall hInit.2.2.1) (hμ.mono_measure hMeasure)
    hK (fun t ht=>hs t (hSub ht)) (fun t ht=>hPe t (hSub ht))
    (hG.mono (fun p hp=>⟨hSub hp.1,hp.2⟩)) (hH.mono (fun p hp=>⟨hSub hp.1,hp.2⟩))
    hField hFlowSigned hTrA hμA.aemeasurable hε hΓ
  have hIdent:∀τ∈Icc (0:ℝ) (η^2*T),μ τ=ᵐ[volume]μA τ ∧
      canonicalVelocity (μ τ)=canonicalVelocity (μA τ) ∧
      Integrable (fun x:Plane=>μ τ x • x) volume ∧ (∫x:Plane,μ τ x • x)=c (τ/η^2):=by
    intro τ hτ
    have he:=hEq τ hτ
    have hm:=hMoment τ hτ
    have hRows:(fun x:Plane=>μ τ x • x)=ᵐ[volume]fun x=>μA τ x • x:=
      he.1.mono (fun x hx=>congrArg (fun z:ℝ=>z • x) hx)
    exact ⟨he.1,he.2,hm.1.congr hRows.symm,(integral_congr_ae hRows).trans hm.2⟩
  have hCoreMoment (s:ℝ) (ht:s∈Icc (0:ℝ) T):TransportMoment.centroid μ (η^2*s)=c s:=by
    have hTime:η^2*s∈Icc (0:ℝ) (η^2*T):=
      ⟨mul_nonneg (sq_nonneg η) ht.1,mul_le_mul_of_nonneg_left ht.2 (sq_nonneg η)⟩
    simpa only [TransportMoment.centroid,mul_div_cancel_left₀ s (pow_ne_zero 2 hη.ne')] using
      (hIdent (η^2*s) hTime).2.2.2
  have hJet:∀s∈Ioo (0:ℝ) T,HasDerivAt (fun t=>TransportMoment.centroid μ (η^2*t))
      (η • WienerCoreIntervalField.mean hρ.le η Pe g c s) s:=by
    intro s ht
    apply (hCD s ht).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with t ht
    exact hCoreMoment t (Ioo_subset_Icc_self ht)
  exact ⟨T,hT,hTP,v,hv,hSpeed,hStrip,g,c,hgC1,hg,hc,hg0,hc0,hGood,hMoving,hCD,hCoef,hJet,
    hFlowA,hTrA,hTrSigned,hμA,hωA,hIdent⟩

end EulerLean.Patch.PrescribedExteriorC0LocalProfileGraph

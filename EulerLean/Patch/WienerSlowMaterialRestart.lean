/-
Actual restart of the ORIGINAL material tag at a physical time t0.
The genuine restarted maps and exact transport come from the original
RLF, and initial AE equality is transferred before the slow material
factory is called ONCE. Physical V and its open smooth domain are shifted
by t0, with no velocity factor and no moving-frame smoothness inference.
The SAME resulting g/c, slow v, moving norm, coefficient jets, physical
stream and transports are retained, and original-tag identification is
at the literal time t0+tau throughout the constructed interval.
The companion overlap leaf identifies centers FIRST by genuine moments,
then physical high coefficients from the SAME original density. It never
selects an independent candidate. Local lifetime only, source PDF86--87.
-/
import EulerLean.Patch.SlowMaterialPatchRepresentation
import EulerLean.Euler.RestartedCanonicalScaling
import EulerLean.Patch.SourceInitialRearrangement
import EulerLean.Patch.WienerPhysicalProfileIdentification
import EulerLean.Patch.EntireExteriorTagIdentification
import EulerLean.Patch.OriginalWienerTagIdentification
import EulerLean.Patch.InitialClusterEnergy

noncomputable section
namespace EulerLean.Patch.WienerSlowMaterialRestart
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerAreaChart
open WienerAreaChartGeometry
open scoped Topology
local notation "E" => Space ℤ


theorem exists_representation {ρ κ:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hκq:κ≤1/4)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) (hHigh:low g₀=0)
    {H t₀ Ptime R A η ε eStop : ℝ} (ht₀:0≤t₀) (hPtime : 0 < Ptime) (hEnd:t₀+Ptime≤H)
    (hR : 0 < R) (hA : 0 ≤ A) (hη : 0 < η) (hηR : η ≤ R/16) (hε : ε ≠ 0)
    (hStop0:0<eStop) (hStopCap:eStop≤min (R/32) (1/1024:ℝ)) (hInitial:‖g₀‖≤eStop/8)
    {b : Plane} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ : ℝ → Plane → ℝ}
    {μ₀:Plane→ℝ} (htransport : Flow.ExactTransportOn H μ μ₀ X)
    (hInitialAE:μ t₀=ᵐ[volume] WienerSlowPhysicalEvolution.initialDensity (hρ.trans hrk).le η b g₀)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 H)).prod (volume : Measure Plane)))
    {V : ℝ → Plane → Plane} {U : Set (ℝ × Plane)} (hU : IsOpen U)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) U)
    (hDiv : ∀ p ∈ U,
      LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (hCurl : ∀ p ∈ U, PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2) = 0)
    (hTube : ∀ t ∈ Icc t₀ (t₀+Ptime), ∀ x ∈ Metric.closedBall b (8*R), (t,x) ∈ U)
    (hBound : ∀ t ∈ Icc t₀ (t₀+Ptime), ∀ x ∈ Metric.closedBall b (8*R),
      ‖fderiv ℝ (V t) x‖ ≤ A)
    (hfield : ∀ t ∈ Icc t₀ (t₀+Ptime), ∀ x ∈ Metric.closedBall b R,
      u t x = canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+V t x) :
    ∃ T > 0, η^2*T ≤ Ptime ∧ ∃v>0,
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
        (η • RadialExteriorOperator.mean η (V (t₀+η^2*t)) (c t)
          (radialCoefficients hρ.le (g t))) t) ∧
      (∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (CircularMultiplier.weight ρ 1) (g s) m)
        (if 2≤|(m:ℝ)| then CircularMultiplier.diagonal ε (coefficients (CircularMultiplier.weight ρ 1) (g t)) m+
          ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g t) m+
          WienerSourceNormalRate.forcing hρ.le η (V (t₀+η^2*t)) (c t) (g t) m else 0) t) ∧
      ∃ (PeA : ℝ × Plane → ℝ) (N : Set (ℝ × Plane)),
        ContDiff ℝ (⊤ : ℕ∞) PeA ∧ HasCompactSupport PeA ∧ IsOpen N ∧ N ⊆ (fun p:ℝ×Plane=>(t₀+p.1,p.2)) ⁻¹' U ∧
        (∀ s ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall (c s) (2*η), (η^2*s,x) ∈ N) ∧
        EqOn (StreamTestDerivatives.streamTest PeA) (fun p:ℝ×Plane=>V (t₀+p.1) p.2) N ∧
        let μA := WienerPhysicalDensityFlow.density hρ.le 1 η g c
        let ωA := WienerPhysicalDensityFlow.density hρ.le ε η g c
        let uA := PrescribedPatchWeakTransport.drift ωA (StreamTestDerivatives.streamTest PeA)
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
  let ν:=Flow.RestartedIntervalFlow.density t₀ μ
  let v₀:=Flow.RestartedIntervalFlow.velocity t₀ u
  let X₀:=Flow.RestartedIntervalFlow.forward t₀ X Y
  let Y₀:=Flow.RestartedIntervalFlow.inverse t₀ X Y
  let V₀:=Flow.RestartedIntervalFlow.velocity t₀ V
  let U₀: Set (ℝ×Plane):=(fun p:ℝ×Plane=>(t₀+p.1,p.2)) ⁻¹' U
  have hflow₀:=Flow.RestartedIntervalFlow.regularFlow hflow ht₀ hPtime.le hEnd
  have hTr:=Flow.RestartedIntervalFlow.exactTransport hflow ht₀ hPtime.le hEnd htransport
  have hTr₀:Flow.ExactTransportOn Ptime ν
      (WienerSlowPhysicalEvolution.initialDensity (hρ.trans hrk).le η b g₀) X₀:=
    (SourceInitialRearrangement.exactTransportOn_congr_initial hInitialAE).mp hTr
  have hq:=MeasureTheory.QuasiMeasurePreserving.prodMap
    (Euler.RestartedCanonicalScaling.quasiMeasurePreserving_shift ht₀ hEnd)
    (Measure.QuasiMeasurePreserving.id (volume:Measure Plane))
  have hν:AEMeasurable (Function.uncurry ν)
      (((volume:Measure ℝ).restrict (Icc 0 Ptime)).prod (volume:Measure Plane)):=
    hμ.comp_quasiMeasurePreserving hq
  have hMapC:ContDiff ℝ (⊤:ℕ∞) (fun p:ℝ×Plane=>(t₀+p.1,p.2)):=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hU₀:IsOpen U₀:=hU.preimage hMapC.continuous
  have hV₀:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V₀) U₀:=
    hV.comp hMapC.contDiffOn (fun p hp=>hp)
  have ht (s:ℝ) (hs:s∈Icc (0:ℝ) Ptime):t₀+s∈Icc t₀ (t₀+Ptime):=
    ⟨le_add_of_nonneg_right hs.1,by linarith only [hs.2]⟩
  have hDiv₀:∀p∈U₀,LinearMap.trace ℝ Plane (fderiv ℝ (V₀ p.1) p.2).toLinearMap=0:=
    fun p hp=>hDiv (t₀+p.1,p.2) hp
  have hCurl₀:∀p∈U₀,PlanarConvection.curlMap (fderiv ℝ (V₀ p.1) p.2)=0:=
    fun p hp=>hCurl (t₀+p.1,p.2) hp
  have hTube₀:∀s∈Icc (0:ℝ) Ptime,∀x∈Metric.closedBall b (8*R),(s,x)∈U₀:=
    fun s hs x hx=>hTube _ (ht s hs) x hx
  have hBound₀:∀s∈Icc (0:ℝ) Ptime,∀x∈Metric.closedBall b (8*R),‖fderiv ℝ (V₀ s) x‖≤A:=
    fun s hs x hx=>hBound _ (ht s hs) x hx
  have hField₀:∀s∈Icc (0:ℝ) Ptime,∀x∈Metric.closedBall b R,
      v₀ s x=canonicalVelocity (PrescribedExteriorTagTransport.density ε ν s) x+V₀ s x:=
    fun s hs x hx=>hfield _ (ht s hs) x hx
  have hResult:=SlowMaterialPatchRepresentation.exists_representation hρ hrk hκq g₀ hReal hHigh hPtime
    hR hA hη hηR hε hStop0 hStopCap hInitial hflow₀ hTr₀ hν hU₀ hV₀ hDiv₀ hCurl₀
    hTube₀ hBound₀ hField₀
  exact hResult

/-- Actual common-density overlap; no equality of centers or profiles is
assumed. Both representations refer to the SAME original tag. -/
theorem overlap_at {ρ σ η t₀ τ:ℝ} (hρ:0≤ρ) (hσ:0≤σ) (hη:0<η)
    {μ:ℝ→Plane→ℝ} {g h:ℝ→E} {c d:ℝ→Plane}
    (hg:‖g ((τ-t₀)/η^2)‖≤1/64) (hh:‖h (τ/η^2)‖≤1/64)
    (hgl:low (g ((τ-t₀)/η^2))=0) (hhl:low (h (τ/η^2))=0)
    (hgr:WienerReality.reality (g ((τ-t₀)/η^2))=g ((τ-t₀)/η^2))
    (hhr:WienerReality.reality (h (τ/η^2))=h (τ/η^2))
    (hNew:μ τ=ᵐ[volume] WienerPhysicalDensityFlow.density hρ 1 η g c (τ-t₀))
    (hOld:μ τ=ᵐ[volume] WienerPhysicalDensityFlow.density hσ 1 η h d τ):
    c ((τ-t₀)/η^2)=d (τ/η^2) ∧
      coefficients (CircularMultiplier.weight ρ 1) (g ((τ-t₀)/η^2))=
        coefficients (CircularMultiplier.weight σ 1) (h (τ/η^2)):=by
  apply WienerPhysicalProfileIdentification.center_and_coefficients_eq hρ hσ hη
    _ _ _ _ hg hh hgl hhl hgr hhr
  filter_upwards [hNew.symm.trans hOld] with x hx
  simpa only [WienerPhysicalDensityFlow.density,one_mul] using hx

end EulerLean.Patch.WienerSlowMaterialRestart

/-
SAME-witness slow analytic representation of an ORIGINAL nonzero-profile
tag, source PDF86--87. The source-only slow physical producer is called
ONCE, retaining exact v, actual moving norm, original coefficient jets,
compact physical exterior and BOTH unsigned/signed transports.
The initial tag is the literal physical radial density at the AVAILABLE
initial strip kappa. Its all-Lp membership, genuine compact support,
nonnegativity and pointwise carrier are derived before entire-interval
nonlinear identification with the given transported tag. Actual weighted
first moments then identify the ORIGINAL centroid with SAME c.
No candidate/rate/transport-for-candidate/current norm/support oracle is
input. The actual local physical exterior is smooth on a fixed tube;
no moving-frame smoothness is inferred. Qualitative local lifetime only:
source-uniform continuation and proportional estimates remain separate.
-/
import EulerLean.Patch.WienerSlowPhysicalEvolution
import EulerLean.Patch.EntireExteriorTagIdentification
import EulerLean.Patch.OriginalWienerTagIdentification
import EulerLean.Patch.InitialClusterEnergy

noncomputable section
namespace EulerLean.Patch.SlowMaterialPatchRepresentation
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerAreaChart
open WienerAreaChartGeometry
open scoped Topology
local notation "E" => Space ℤ


theorem exists_representation {ρ κ:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hκq:κ≤1/4)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) (hHigh:low g₀=0)
    {Ptime R A η ε eStop : ℝ} (hPtime : 0 < Ptime)
    (hR : 0 < R) (hA : 0 ≤ A) (hη : 0 < η) (hηR : η ≤ R/16) (hε : ε ≠ 0)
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
        (η • RadialExteriorOperator.mean η (V (η^2*t)) (c t)
          (radialCoefficients hρ.le (g t))) t) ∧
      (∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (CircularMultiplier.weight ρ 1) (g s) m)
        (if 2≤|(m:ℝ)| then CircularMultiplier.diagonal ε (coefficients (CircularMultiplier.weight ρ 1) (g t)) m+
          ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g t) m+
          WienerSourceNormalRate.forcing hρ.le η (V (η^2*t)) (c t) (g t) m else 0) t) ∧
      ∃ (PeA : ℝ × Plane → ℝ) (N : Set (ℝ × Plane)),
        ContDiff ℝ (⊤ : ℕ∞) PeA ∧ HasCompactSupport PeA ∧ IsOpen N ∧ N ⊆ U ∧
        (∀ s ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall (c s) (2*η), (η^2*s,x) ∈ N) ∧
        EqOn (StreamTestDerivatives.streamTest PeA) (Function.uncurry V) N ∧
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
        ∀ t ∈ Icc (0 : ℝ) (η^2*T), μ t =ᵐ[volume] μA t ∧
          canonicalVelocity (μ t) = canonicalVelocity (μA t) ∧
          Integrable (fun x : Plane => μ t x • x) volume ∧ (∫ x : Plane, μ t x • x)=c (t/η^2) := by
  let S := Metric.ball b (4*R)
  have hCover : Icc (0 : ℝ) Ptime ×ˢ S ⊆ U := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    exact hTube t ht x (Metric.closedBall_subset_closedBall (by linarith : 4*R ≤ 8*R)
      (Metric.ball_subset_closedBall hx))
  have hBalls : ∀ c' ∈ Metric.closedBall b (R/4), Metric.closedBall c' R ⊆ S := by
    intro c' hc' x hx
    have hh := dist_triangle x c' b
    have hcB : dist c' b ≤ R/4 := hc'
    have hxB : dist x c' ≤ R := hx
    change dist x b < 4*R
    linarith
  obtain ⟨T,hT,hTP,v,hv,hSpeed,hStrip,g,c,hgC1,hg,hcPath,hg0,hc0,hGood,hMoving,hCD,hCoef,PeA,N,hPeA,hcPeA,hN,hNU,
      hTN,heA,hFlow,hTr,hTrSigned,hμA,hωA,hFirstA⟩ :=
    WienerSlowPhysicalEvolution.exists_local_evolution ε hρ hrk hκq g₀ hReal hHigh hPtime hU hV hDiv
      Metric.isOpen_ball (convex_ball b (4*R)) hCover
      (fun t ht x hx => hCurl (t,x) (hCover ⟨ht,hx⟩))
      (by positivity : 0 < R/4) hR hA hBalls
      (fun t ht x hx => hBound t ht x (Metric.closedBall_subset_closedBall
        (by linarith : 4*R ≤ 8*R) (Metric.ball_subset_closedBall hx)))
      hη (by linarith : η ≤ R/4) hStop0
      (by simpa only [div_div,show (4:ℝ)*8=32 from by norm_num] using hStopCap) hInitial
  have hInitial64:‖g₀‖≤1/64:=hInitial.trans (by
    have hh:=hStopCap.trans (min_le_right (R/32) (1/1024:ℝ));linarith)
  have hInit:=WienerSlowPhysicalEvolution.initialDensity_properties
    (hρ.trans hrk).le hη b g₀ hInitial64
  have hpos:∀ᵐx∂(volume:Measure Plane),0 ≤ WienerSlowPhysicalEvolution.initialDensity
      (hρ.trans hrk).le η b g₀ x:=Eventually.of_forall hInit.2.2.1
  have hsInit:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall b (2*η)→
      WienerSlowPhysicalEvolution.initialDensity (hρ.trans hrk).le η b g₀ x=0:=
    Eventually.of_forall hInit.2.2.2
  have hphysical : 0 ≤ η^2*T := (mul_pos (sq_pos_of_pos hη) hT).le
  have hμshort := hμ.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc le_rfl hTP) le_rfl) le_rfl)
  have hID := EntireExteriorTagIdentification.wiener_eq_entire hρ hη hT hε
    ⟨(by positivity : 0≤2*η),(by linarith : 2*η<R)⟩ ⟨(by positivity : 0≤R/2),(by linarith : R/2<R)⟩
    (hflow.restrict hphysical hTP) (htransport.restrict hTP)
    (hInit.1 1) (hInit.1 ⊤) hInit.2.1 hpos hsInit hμshort hU hV hDiv
    (fun t ht x hx => hTube t ⟨ht.1,ht.2.trans hTP⟩ x
      (Metric.closedBall_subset_closedBall (by linarith : 2*R ≤ 8*R) hx))
    (fun t ht => hfield t ⟨ht.1,ht.2.trans hTP⟩)
    hg.continuousOn hcPath.continuousOn
    (fun s hs => (hGood s hs).2.2.1.trans_lt (by norm_num))
    (fun s hs => by have hh := (hGood s hs).2.2.2.2; linarith)
    hFlow hTr hTN heA
  refine ⟨T,hT,hTP,v,hv,hSpeed,hStrip,g,c,hgC1,hg,hcPath,hg0,hc0,hGood,hMoving,hCD,hCoef,PeA,N,hPeA,hcPeA,hN,hNU,
    hTN,heA,hFlow,hTr,hTrSigned,hμA,hωA,?_⟩
  intro t ht
  have hs := WienerPhysicalDensityFlow.clock_mem hη ht
  have hfirst := OriginalWienerTagIdentification.first_moment_of_identification hρ.le
    hη g c ((hGood _ hs).2.2.1.trans (by norm_num)) (hGood _ hs).2.1 (hGood _ hs).1 (hID t ht).1
  exact ⟨(hID t ht).1,(hID t ht).2,hfirst.1,hfirst.2⟩

end EulerLean.Patch.SlowMaterialPatchRepresentation

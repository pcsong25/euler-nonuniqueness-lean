import EulerLean.Patch.MaterialReceiverSignedProjection
import EulerLean.Patch.OriginalReceiverStoppedCharts
import EulerLean.Patch.WeightedUpperGradientSmall

/-! Signed rigid-frame contribution on the two actual finite Euler
histories and the source's common stopped receiver interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalReceiverSignedPrefix
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField SourceSaddleRateDifference
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchySourceCurrentWeightedDefectC1
open ReceiverShootingPhaseInterval ReceiverCoefficient SignedCoefficient CurrentWeightedDifferenceIntegral
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- The effective rate of the actual triggered and quiet four-disk shapes. -/
def rate (q L te : ℝ) (k : ℕ) (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (s : ℝ) : ℝ :=
  let t := time te (tau q L k) s
  effectiveRate (ActualReceiverShapeBounds.state q L k μ t) (ActualReceiverShapeBounds.state q L k μQ t)

/-- The ordinary stopped inputs and the strictly signed rigid-frame
primitive at each covered prefix past the source entrance. -/
def Interval (q L δ rn ap CQ Csched sEnt M c Uboot : ℝ) (N k : ℕ) (Ω : ℝ → Plane → ℝ)
    (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ) (φQ : ℝ → ℝ)
    (θ te Umax : ℝ) : Prop :=
  let τ := tau q L k
  let ε := epsilon q L k
  let a := rate q L te k μ μQ
  let ψ := MaterialReceiverSectionPhase.relative μ k te θ φQ
  let g := MaterialReceiverSignedProjection.signal q L te N k μ μQ φQ
  let F := IntervalContinuousFlow.forward 1 (fun t => canonicalVelocity (Ω t))
  0 ≤ te → te ≤ Csched*(∑ j ∈ Finset.Icc (k+1) N, tau q L j*(1+ell q L j)) →
  (∃ v ∈ Icc psiMinus psiPlus, ∃ m : ℤ, ψ=v+(m:ℝ)*Real.pi) →
  ∀ T S : ℝ, 0 < T → T ≤ 1 → sEnt ≤ S → S ≤ Umax → te+τ*S ≤ T →
  (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
    x ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μ j i t x=0) →
  (∀ t ∈ Icc (0:ℝ) T, axes q L k μ t ∈ SourceQuietChartClosure.sourceBox) →
  (∀ t ∈ Icc (0:ℝ) T, SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (centers (μ k)) t ≤ d q L k*(rn/2)) →
  (∀ t ∈ Icc (0:ℝ) T, (∑ i : Fin 4, variance (μ k i t)) ≤ 8*CQ*(Scales.a q L k)^2) →
  ∀ radius : ℕ → ℝ, (∀ j ∈ Icc k (k+1), ap ≤ radius j ∧ radius j ≤ 1) →
  (∀ t ∈ Icc (0:ℝ) T, ∀ j ∈ Icc k (k+1), ∀ i l : Fin 4, i ≠ l →
    radius j*d q L j ≤ ‖center (μ j i t)-center (μ j l t)‖) →
  (∀ t ∈ Icc (0:ℝ) T, ∀ j ∈ Icc k (k+1), ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
    x ∉ Metric.closedBall (center (μ j i t)) (radius j*d q L j/32) → μ j i t x=0) →
  (∀ s ∈ Icc (0:ℝ) (min (c*Real.log (D q L k)) S), let t := time te τ s
    weight a s*|unstable q L k μ t-unstable q L k μQ t| ≤ Uboot*ε) →
  let value := ∫ s in 0..S, weight a s*g s
  ContinuousOn a (Icc (0:ℝ) S) ∧ IntegrableOn a (Icc 0 S) ∧
  (∀ s ∈ Icc (0:ℝ) S, lambda/2 ≤ a s ∧ a s ≤ M) ∧
  ContinuousOn g (Icc (0:ℝ) S) ∧ IntervalIntegrable (fun s => weight a s*g s) volume 0 S ∧
  |value-H ψ| ≤ mStar/4 ∧ 3*mStar/4 ≤ value ∧ value ≤ 1+mStar/4

/-- Both actual upper gradients are continuous on the receiver prefix
from the original transported probabilities and their macro carriers. -/
private theorem derivatives {q L B δ rn CQ te S T : ℝ} {N k : ℕ} {hq₀ : 1 < q}
    {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p : Parameters q L B N} {v : VortexState}
    {e : ∀ z : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v z)}
    (hQ : QuietData q L B δ rn CQ N eQ p) (he : TriggeredHierarchyEulerParameterFamily.TagData p v e) (z : ℝ)
    (hk : k ≤ N) (hL : Real.log 8 ≤ L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64)
    (hT : 0 < T) (hT1 : T ≤ 1) (hte : 0 ≤ te) (hEnd : te+tau q L k*S ≤ T) :
    let Ω := (e z).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e z
    let μQ := QuietHierarchyInitialCarrier.tag eQ p
    let D := fun (ν : ℕ → Fin 4 → ℝ → Plane → ℝ) s =>
      MaterialUpperGradientIntegral.derivative q L N k ν (time te (tau q L k) s)
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μ j i t x=0) →
    ContinuousOn (D μ) (Icc (0:ℝ) S) ∧ ContinuousOn (D μQ) (Icc (0:ℝ) S) := by
  dsimp only
  intro hMacro
  let μQ := QuietHierarchyInitialCarrier.tag eQ p
  let μ₀Q := QuietHierarchyInitialCarrier.initialTag q L B p
  let ZQ := TransportedCanonicalReference.reference 1 (eQ p).vorticity
  let f := fun s => time te (tau q L k) s
  have ht {s : ℝ} (hs : s ∈ Icc (0:ℝ) S) : f s ∈ Icc (0:ℝ) T :=
    ⟨add_nonneg hte (mul_nonneg (tau_pos q L k).le hs.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 (tau_pos q L k).le)).trans hEnd⟩
  have ht1 {s : ℝ} (hs : s ∈ Icc (0:ℝ) S) : f s ∈ Icc (0:ℝ) 1 := ⟨(ht hs).1,(ht hs).2.trans hT1⟩
  obtain ⟨hFT,hΩT,hTOne,hTTop,_,hTrT,hPropsT,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v he z
  have hRef := TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT hT1 hFT hΩT hTOne hTTop
  constructor
  · exact MaterialUpperGradientIntegral.derivative_continuous hk hL hδ hδmax hte (hEnd.trans hT1) hFT hΩT
      hTOne hTTop _ _ hTrT hPropsT (fun s hs j hj i => by rw [←hRef (f s) (ht hs)]; exact hMacro _ (ht hs) j hj i)
  · obtain ⟨hFQ,hΩQ,hQOne,hQTop,_,hTrQ,hPropsQ,_⟩ := QuietHierarchyFiniteTagDataC1.properties
      hQ.2.1 hQ.2.2.2.2.2.2.2.2.1 p
    apply MaterialUpperGradientIntegral.derivative_continuous hk hL hδ hδmax hte (hEnd.trans hT1) hFQ hΩQ
      hQOne hQTop μQ μ₀Q hTrQ hPropsQ
    intro s hs j hj i
    have hReg := CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L j) hFQ hΩQ hQOne hQTop
      (μQ j) (μ₀Q j) (hTrQ j) (fun i => (hPropsQ j hj i).1) (fun i => (hPropsQ j hj i).2.1)
      (fun i => (hPropsQ j hj i).2.2.1) (fun i => (hPropsQ j hj i).2.2.2.1)
      (fun i => (hPropsQ j hj i).2.2.2.2.1) (fun i => (hPropsQ j hj i).2.2.2.2.2) (R L j:Plane)
    exact (hReg.2.2.2.2.2.1 (f s) (ht1 hs) _ (mul_nonneg hδ (R_pos L j).le)).mp
      (hQ.2.2.2.2.2.2.2.2.2.2 _ (ht1 hs) ⟨j,Nat.lt_succ_of_le hj⟩).2.2.1.le i

/-- A single material operator tolerance works for every finite family.
The quiet lifts are fixed before the triggered angle, entry time and
stopped prefix. All shape, line and projection hypotheses are obtained
from the original histories and their listed geometric guards. -/
theorem on_original_histories :
    ∃ sEnt > 0, ∃ M > 0, ∃ c > 0, M*c < 1/4 ∧ c < 4/M ∧ ∃ budget > 0,
    ∀ {q K a₀ C₀ : ℝ} (u : ℝ → VortexState), 3 ≤ q → a₀ < 0 → 16 ≤ K → 0 < C₀ →
    TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u →
    ∀ B CQ δ rn ap Uboot Csched : ℝ, 1 ≤ CQ → 0 < δ → δ ≤ 1/64 → 0 < rn → rn ≤ 1/16 →
    0 < ap → 0 ≤ Uboot → 0 ≤ Csched →
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hq₀ : 1 < q}
      {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
      {p : Parameters q L B N}, QuietData q L B δ rn CQ N eQ p →
      let μQ := QuietHierarchyInitialCarrier.tag eQ p
      ∃ Φ : Fin (N+1) → ℝ → ℝ, (∀ k : Fin (N+1), OriginalReceiverStoppedCharts.QuietLift q L k μQ (Φ k)) ∧
      ∀ (e : ∀ z : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) z)),
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e → LowerMatchingData q L B N p u eQ e →
      ∀ z : ℝ, ∀ k : Fin (N+1), (k:ℕ)<N → ∀ te Umax θ : ℝ,
        let Ω := (e z).vorticity
        let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e z
        let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) z
        WeightedUpperGradientSmall.Prefixes q L te Umax lambda budget N k μ μQ u θ →
        Interval q L δ rn ap CQ Csched sEnt M c Uboot N k Ω μ μQ μ₀ (Φ k) θ te Umax := by
  obtain ⟨sEnt,hEnt,M,hM,c,hc,hMc,hc4,hSigned⟩ := MaterialReceiverSignedProjection.on_stopped_paths
  obtain ⟨P,hP,hProj⟩ := ReferenceChartUpperGradientProjection.exists_bound
  let budget := mStar/(16*P)
  have hm := ReceiverShootingPhaseInterval.properties.1
  have hBudget : 0 < budget := by dsimp only [budget]; positivity
  have hPaid : P*budget ≤ mStar/16 := by dsimp only [budget]; apply le_of_eq; field_simp
  refine ⟨sEnt,hEnt,M,hM,c,hc,hMc,hc4,budget,hBudget,?_⟩
  intro q K a₀ C₀ u hq ha hK hC₀ hSource B CQ δ rn ap Uboot Csched hCQ hδ hδmax hrn hrn1 hap hBoot hCs
  let A := OriginalReceiverStoppedCharts.shapeCost CQ
  have hA : 0 ≤ A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  filter_upwards [hSigned u hq ha hK hC₀ hSource ap A |B| Uboot Csched hap hA (abs_nonneg B) hBoot hCs,
    OriginalReceiverStoppedCharts.eventually_numerical (B:=B) (C:=2*CQ) hq (by linarith only [hCQ]) hδ hrn
      (hrn1.trans (by norm_num)) zero_lt_one zero_lt_one ∅,
    ConcentricMarginParameters.eventually_margin hδ (1/2)] with L hPaths hNumeric hMargin
  intro N hq₀ eQ p hQ
  dsimp only
  let μQ := QuietHierarchyInitialCarrier.tag eQ p
  have hWidth := hNumeric.2.2.2.2.2.2.2.2.2.1
  choose Φ hΦ using OriginalReceiverStoppedCharts.quiet_lift hQ hWidth
  refine ⟨Φ,hΦ,?_⟩
  intro e he hLower z k hk te Umax θ hPrefixes
  dsimp only [Interval]
  intro hte hSchedule hPhase T S hT hT1 hS hSmax hEnd hMacro hBox hCore hVar radius hRadius hSep hCar hUpper
  let τ := tau q L k
  let Ω := (e z).vorticity
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e z
  let pt := fun s => ActualReceiverShapeBounds.state q L k μ (time te τ s)
  let pq := fun s => ActualReceiverShapeBounds.state q L k μQ (time te τ s)
  let a := rate q L te k μ μQ
  have hS0 := hEnt.le.trans hS
  have hMacroRaw := (OriginalReceiverStoppedCharts.macro_on_prefix hδ.le hT hT1 hT le_rfl p (u 0) he z hMacro).1
  have ⟨hCharts,hAbs⟩ := OriginalReceiverStoppedCharts.on_event hq hδ hδmax hrn hrn1 hCQ hT hT1
    ∅ hNumeric hQ he hLower z k hk hte hS0 hEnd hMacroRaw hBox hCore hVar
  have hMar : h L/4 ≤ δ := by linarith only [hMargin]
  have hLine := MaterialAdjacentLineFromTags.on_history (k:=k) hk hT hT1 hq hNumeric.1 hNumeric.2.1
    hδ hδmax hap hMar hte hS0 hEnd p (u 0) he z hMacro radius hRadius hSep hCar
  have ⟨hCont,hInt,hRates,hSignal⟩ := hPaths k N te S T δ hte hS hδmax hSchedule Ω μ μQ θ (Φ k) hLine hPhase
    pt pq (hCharts 1).1 (hCharts 0).1 (hCharts 1).2 (hCharts 0).2 (fun s hs => (hAbs s hs).1)
    (fun s hs => (hAbs s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩).2) hUpper
  have hRate := (ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioo (a:=(0:ℝ)) (b:=S))).mono
    (fun s hs => (hRates s (Ioo_subset_Icc_self hs)).1)
  have hW := hPrefixes S ⟨hS0,hSmax⟩ a hInt hRate
  obtain ⟨hDT,hDQ⟩ := derivatives hQ he z hk.le hNumeric.1 hδ.le hδmax hT hT1 hte hEnd hMacro
  have ⟨hCT,hCQ',_,_,hProjection⟩ := ReferenceChartUpperGradientProjection.weighted_transfer lambda_pos
    (L_pos_of_log_eight_le hNumeric.1) hS0 hP.le hProj μ μQ u θ (Φ k te) hDT hDQ
    (MaterialLineQuadrupole.moment_continuous ha (timeRatio_pos q L k) hSource θ) a hInt hRate hW
  exact ⟨hCont,hInt,hRates,hSignal hCT hCQ' _ hProjection hPaid⟩

end EulerLean.Patch.OriginalReceiverSignedPrefix

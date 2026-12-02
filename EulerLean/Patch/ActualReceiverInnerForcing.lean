import EulerLean.Patch.MovingReceiverProjection
import EulerLean.Patch.ActualReceiverCenteredPaths
import EulerLean.Patch.QuietReceiverRigidChart
import EulerLean.Patch.OriginalReceiverSignedPrefix

/-! The signed inner remainder of (5.20)–(5.22) for the original
receiver configurations, printed pp. 54–58. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualReceiverInnerForcing
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField SourceNormalizationJetsC1
open ActualReceiverCenteredPaths HierarchyQuietSelectedLowerCoordinateC1
open MaterialReceiverSectionPhase ReceiverCoefficient SignedMoment CurrentWeightedDifferenceIntegral WeightedPhysicalGradientTails
open scoped ENNReal Topology

/-- The actual triggered-minus-quiet expanding projection, before any
subtraction of the donor model or division by the receiver scale. -/
def upperDifference (q L te : ℝ) (N k : ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin 2 → ℝ → ℝ) (s : ℝ) : ℝ :=
  let t := time te (tau q L k) s
  (sampledUpper q L t N k (μ 1) (Φ 1)).2.1-(sampledUpper q L t N k (μ 0) (Φ 0)).2.1

/-- The unnormalized signed inner remainder from printed p. 54. -/
def inner (q L te : ℝ) (N k : ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin 2 → ℝ → ℝ) (u : ℝ → VortexState) (θ : ℝ) (φQ : ℝ → ℝ) (s : ℝ) : ℝ :=
  upperDifference q L te N k μ Φ s-epsilon q L k*actualForcing u (timeRatio q L k) (relative (μ 1) k te θ φQ) s

/-- The sampled-field error and the measured, moving tensor account for
the entire signed inner remainder on every closed receiver prefix. -/
theorem integrated {Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te θ S U a₀ tol : ℝ}
    {N k : ℕ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ} {Φ : Fin 2 → ℝ → ℝ}
    {u : ℝ → VortexState} (hL : 0 < L) (hU : 0 ≤ U) (hUS : U ≤ timeRatio q L k*S)
    (ha₀ : a₀ < 0) (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    (hPaths : IntegratedData Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te θ S N k μ Φ u)
    (φQ a : ℝ → ℝ) (ha : IntegrableOn a (Icc 0 U)) :
    let p := fun s => actualParameters q L (μ 1) k (Φ 1) (time te (tau q L k) s)
    let sig := MovingReceiverProjection.signal q L te k (μ 1) u θ p
    let f := actualForcing u (timeRatio q L k) (relative (μ 1) k te θ φQ)
    let R := inner q L te N k μ Φ u θ φQ
    let cost := pathCost q L E K Cp Cg Cgeometry CI CB C₀ te N k μ Φ
    ContinuousOn sig (Icc (0:ℝ) U) → Weighted a (fun s => |sig s-f s|) U tol →
    ContinuousOn (upperDifference q L te N k μ Φ) (Icc (0:ℝ) U) ∧ ContinuousOn R (Icc (0:ℝ) U) ∧
      IntegrableOn R (Icc 0 U) ∧ Weighted a (fun s => |R s|/epsilon q L k) U (C*(∫ s in 0..U, weight a s*cost s)+tol) := by
  dsimp only
  let ε := epsilon q L k
  let p := fun s => actualParameters q L (μ 1) k (Φ 1) (time te (tau q L k) s)
  let sig := MovingReceiverProjection.signal q L te k (μ 1) u θ p
  let f := actualForcing u (timeRatio q L k) (relative (μ 1) k te θ φQ)
  let Nl := nonlinearRemainder q L te N k μ Φ u θ
  let R := inner q L te N k μ Φ u θ φQ
  let cost := pathCost q L E K Cp Cg Cgeometry CI CB C₀ te N k μ Φ
  intro hSig hW
  have hε : 0 < ε := epsilon_pos hL q k
  have hId (s : ℝ) : upperDifference q L te N k μ Φ s=Nl s+ε*sig s := by
    dsimp only [Nl,sig,p,ε,upperDifference,nonlinearRemainder,MovingReceiverProjection.signal,PhysicalUpperExpandingProjectionC1.affineU]
    rw [mul_div_cancel₀ _ hε.ne']; ring
  obtain ⟨hNC,_,hNz⟩ := hPaths.2 U hU hUS
  have hF : ContinuousOn f (Icc (0:ℝ) U) := (continuousOn_actualForcing ha₀ (timeRatio_pos q L k)
    (fun t hw => (hSource.1 t hw).2) _).mono (fun _ hs => hs.1)
  have hUC : ContinuousOn (upperDifference q L te N k μ Φ) (Icc (0:ℝ) U) :=
    (hNC.add (hSig.const_mul ε)).congr (fun s _ => hId s)
  have hRC : ContinuousOn R (Icc (0:ℝ) U) := hUC.sub (hF.const_mul ε)
  have hw : ContinuousOn (weight a) (Icc (0:ℝ) U) := (((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr ha).absolutelyContinuousOnInterval_intervalIntegral
    (by simp)).continuousOn.mono Icc_subset_uIcc |>.neg.rexp
  obtain ⟨_,hNI,hNb⟩ := hNz (weight a) (hw.integrableOn_compact isCompact_Icc)
  have hpos (s : ℝ) : 0 ≤ weight a s := (Real.exp_pos _).le
  simp only [abs_of_nonneg (hpos _)] at hNI hNb
  have hEC : ContinuousOn (fun s => |R s|/ε) (Icc (0:ℝ) U) := hRC.abs.div_const ε
  have hWI : IntegrableOn (fun s => weight a s*(|R s|/ε)) (Icc 0 U) := (hw.mul hEC).integrableOn_compact isCompact_Icc
  have hNII := (intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hNI
  have hFII := (intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hW.2.2.1
  have hPt (s : ℝ) : |R s|/ε ≤ |Nl s|/ε+|sig s-f s| := by
    have he : R s=Nl s+ε*(sig s-f s) := by change upperDifference q L te N k μ Φ s-ε*f s=_; rw [hId]; ring
    rw [he]
    have h := div_le_div_of_nonneg_right (abs_add_le (Nl s) (ε*(sig s-f s))) hε.le
    rwa [add_div,abs_mul,abs_of_pos hε,mul_div_cancel_left₀ _ hε.ne'] at h
  have hI := intervalIntegral.integral_mono_on hU ((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hWI)
    (hNII.add hFII) (fun s _ => (mul_le_mul_of_nonneg_left (hPt s) (hpos s)).trans_eq (mul_add _ _ _))
  rw [intervalIntegral.integral_add hNII hFII] at hI
  exact ⟨hUC,hRC,hRC.integrableOn_compact isCompact_Icc,hEC,hEC.integrableOn_compact isCompact_Icc,hWI,
    hI.trans (add_le_add hNb hW.2.2.2)⟩

open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedStableRateC1 HierarchyQuietSelectedAngularPatchC1
open HierarchyQuietSelectedCommonProjectionsC1
open HierarchySourceCurrentWeightedDefectC1 (axes)
open OriginalReceiverStoppedCharts CorrectedEnergyStatic SourceSaddleRateDifference
open MatchedOutgoingPhysicalGradient ActivatedDeepGradientTails MatchedOutgoingNeutralEnvelopes
open PhysicalNeutralGradientTails HierarchyQuietSelectedNeutralUpperC1
open QuietHierarchyEulerParameterFamily (Parameters)

private theorem rate_bounds {S w B Cbnd M : ℝ} {p q : ℝ → Shape} (hC : 0 ≤ Cbnd)
    (hRate : ∀ p ∈ smallSaddleBox, ∀ q ∈ smallSaddleBox,
      effectiveRate p q ≤ M ∧ (Cbnd*|q.2.1| ≤ 1/16 → lambda/2 ≤ effectiveRate p q))
    (hp : ContinuousOn p (Icc (0:ℝ) S) ∧ MapsTo p (Icc (0:ℝ) S) smallSaddleBox)
    (hq : ContinuousOn q (Icc (0:ℝ) S) ∧ MapsTo q (Icc (0:ℝ) S) smallSaddleBox)
    (hQ : ∀ s ∈ Icc (0:ℝ) S, |(q s).2.1| ≤ |B| *w) (hW : (Cbnd*|B|)*w ≤ 1/16) :
    let a := fun s => effectiveRate (p s) (q s)
    ContinuousOn a (Icc (0:ℝ) S) ∧ IntegrableOn a (Icc 0 S) ∧
      ∀ s ∈ Icc (0:ℝ) S, lambda/2 ≤ a s ∧ a s ≤ M := by
  have hPair : ContinuousOn (fun s => (p s,q s)) (Icc (0:ℝ) S) := hp.1.prodMk hq.1
  have hMap : MapsTo (fun s => (p s,q s)) (Icc (0:ℝ) S) (smallSaddleBox ×ˢ smallSaddleBox) :=
    fun _ hs => ⟨hp.2 hs,hq.2 hs⟩
  have hc' : ContinuousOn ((Function.uncurry effectiveRate) ∘ (fun s => (p s,q s))) (Icc (0:ℝ) S) :=
    continuousOn_effectiveRate.comp hPair hMap
  have hCont : ContinuousOn (fun s => effectiveRate (p s) (q s)) (Icc (0:ℝ) S) := hc'
  refine ⟨hCont,hCont.integrableOn_compact isCompact_Icc,?_⟩
  intro s hs
  obtain ⟨hU,hL⟩ := hRate (p s) (hp.2 hs) (q s) (hq.2 hs)
  exact ⟨hL ((mul_le_mul_of_nonneg_left (hQ s hs) hC).trans (by simpa only [mul_assoc] using hW)),hU⟩

/-- The actual Euler fields supply the normalized inner forcing, both
singular-integral means, the line motion and the quiet chart drift on
one scale. The weighted parameter difference is the input from (5.24). -/
theorem on_original_stage_half_gap : ∃ C > 0, ∃ M > 0, ∃ c > 0, M*c ≤ 1/4 ∧
    ∀ {q K a₀ C₀ ap δ rn B CQ Cphase Cres Cevt Cb Csched Ccmp tol : ℝ}, 3 ≤ q → 16 ≤ K → a₀ < 0 →
    0 ≤ C₀ → 0 < ap → 0 < δ → δ ≤ 1/64 → 0 < rn → rn ≤ 1/16 → 1 ≤ CQ → 0 ≤ Cphase →
    0 ≤ Csched → 0 ≤ Ccmp → 0 < tol → ∀ u : ℝ → VortexState,
    TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u →
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hq₀ : 1 < q} (k : Fin (N+1)), (k:ℕ) < N →
      ∀ {T ta sout S Tplus Cgeometry Ctail Rp Cp Cg E CU CP : ℝ}, 0 < T → T ≤ 1 →
      136*h L^beta q < δ → 0 ≤ ta → 0 ≤ sout → 0 < S → 0 ≤ Cp → 0 ≤ Cg →
      (eta q L (k+1:ℕ))^2 ≤ E → E ≤ 1 → 2*d q L k ≤ δ*R L k →
      ∀ (p : Parameters q L B N) {eQ : ∀ p : Parameters q L B N,
        LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
        {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e →
      LowerMatchingData q L B N p u eQ e → ∀ ψ θ : ℝ,
      let μQ := QuietHierarchyInitialCarrier.tag eQ p
      let μT := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let μ := fun h : Fin 2 => if h=0 then μQ else μT
      let Ω := (e ψ).vorticity
      let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      let F := IntervalContinuousFlow.forward 1 (fun t => canonicalVelocity (Ω t))
      let τ := tau q L k
      let τD := tau q L ((k:ℕ)+1)
      let te := time ta τD sout
      let rate := OriginalReceiverSignedPrefix.rate q L te k μT μQ
      te+τD*S ≤ T → te ≤ Csched*(∑ j ∈ Finset.Icc ((k:ℕ)+1) N, tau q L j*(1+ell q L j)) →
      PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rp Cp Cg K N k Ω μT u ta sout S E (Circle.exp θ) →
      ActivatedCoverage q L δ Ctail K te (te+τD*S) N k Ω μT →
      NeutralData q L N μQ → UpperData q L δ CU CP N μQ →
      QuietPatchBudgetData q L δ rn (2*CQ) N (eQ p).vorticity μQ → QuietStableData q L (2*CQ) Cb N μQ →
      QuietOffsetGrowthData q L Cevt N μQ →
      (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
        y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μT j i t y=0) →
      (∀ t ∈ Icc (0:ℝ) T, axes q L k μT t ∈ SourceQuietChartClosure.sourceBox) →
      (∀ t ∈ Icc (0:ℝ) T, SourceSupportRadiusContinuity.rawRadius (μ₀ k) F
        (ClusterCorrectedTransport.centers (μT k)) t ≤ d q L k*(rn/2)) →
      (∀ t ∈ Icc (0:ℝ) T, (∑ i : Fin 4, variance (μT k i t)) ≤ 8*CQ*(Scales.a q L k)^2) →
      ∀ radius : ℕ → ℝ, (∀ j ∈ Icc (k:ℕ) ((k:ℕ)+1), ap/2 ≤ radius j ∧ radius j ≤ 1) →
      (∀ t ∈ Icc (0:ℝ) T, ∀ j ∈ Icc (k:ℕ) ((k:ℕ)+1), ∀ i l : Fin 4, i ≠ l →
        radius j*d q L j ≤ ‖center (μT j i t)-center (μT j l t)‖) →
      (∀ t ∈ Icc (0:ℝ) T, ∀ j ∈ Icc (k:ℕ) ((k:ℕ)+1), ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
        y ∉ Metric.closedBall (center (μT j i t)) (radius j*d q L j/32) → μT j i t y=0) →
      ∀ φQ : ℝ → ℝ, QuietLift q L k μQ φQ → ∀ Φ : Fin ((k:ℕ)+1) → Fin 2 → ℝ → ℝ,
      let φ := Φ (Fin.last (k:ℕ))
      let P := fun h s => actualParameters q L (μ h) k (φ h) (time te τ s)
      let D := pathCost q L E K Cp Cg Cgeometry (impulseCoefficient Ctail K) (costCoefficient Ctail K) C₀ te N k μ φ
      ChartRows q L T k μ φ → ClosedParameterData q L T k μ Φ →
      PhaseWitnessData q L δ 0 (T/τ) Cphase Cres k N (eQ p).vorticity μQ (φ 0) →
      ∀ U ≥ 0, U ≤ timeRatio q L k*S →
      (∀ s ∈ Icc (0:ℝ) (min (c*Real.log (Scales.D q L k)) U), weight rate s*‖P 1 s-P 0 s‖ ≤ Ccmp*(epsilon q L k+(eta q L k)^2)) →
      ContinuousOn rate (Icc (0:ℝ) U) ∧ IntegrableOn rate (Icc 0 U) ∧
      (∀ s ∈ Icc (0:ℝ) U, lambda/2 ≤ rate s ∧ rate s ≤ M) ∧
      ContinuousOn (upperDifference q L te N k μ φ) (Icc (0:ℝ) U) ∧
      ContinuousOn (inner q L te N k μ φ u θ φQ) (Icc (0:ℝ) U) ∧ IntegrableOn (inner q L te N k μ φ u θ φQ) (Icc 0 U) ∧
      Weighted rate (fun s => |inner q L te N k μ φ u θ φQ s|/epsilon q L k) U (C*(∫ s in 0..U, weight rate s*D s)+tol) := by
  obtain ⟨Cproj,C,hCproj,hC,hPaths⟩ := ActualReceiverCenteredPaths.exists_constants
  obtain ⟨Cbnd,hCbnd,M,hM,hRates⟩ := StoppedReceiverEffectiveRate.on_box
  let c := (8*M)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  have hMc : M*c ≤ 1/4 := by dsimp only [c]; rw [mul_inv_rev,←mul_assoc,mul_inv_cancel₀ hM.ne',one_mul]; norm_num
  refine ⟨C,hC,M,hM,c,hc,hMc,?_⟩
  intro q K a₀ C₀ ap δ rn B CQ Cphase Cres Cevt Cb Csched Ccmp tol hq hK ha₀ hC₀ hap hδ hδmax hrn hrn1 hCQ hCP hCs hCmp htol u hSource
  let Rq := 2*shapeCost CQ+|B|+2*SelectedQuietPhaseDriftHelper.driftConstant B (2*CQ) Cphase Cevt+|Cevt|
  have hRq : 0 ≤ Rq := by dsimp only [Rq,shapeCost,SelectedQuietPhaseDriftHelper.driftConstant]; positivity
  filter_upwards [MovingReceiverProjection.on_schedule lambda_pos hq (half_pos hap) hC₀ hCs htol hM.le hc hMc hCmp hRq u ha₀ hSource,
    eventually_numerical (B:=B) (C:=2*CQ) (ε:=1) (η₀:=1) hq (by linarith only [hCQ]) hδ hrn (hrn1.trans (by norm_num)) zero_lt_one zero_lt_one ∅,
    ReferenceBox.eventually_all_small hq (mul_nonneg (zero_le_one.trans hCbnd) (abs_nonneg B)) (by norm_num : (0:ℝ) < 1/16),
    ConcentricMarginParameters.eventually_margin hδ (1/2)] with L hProj hNum hWidth hMargin
  intro N hq₀ k hk T ta sout S Tplus Cgeometry Ctail Rp Cp Cg E CU CP hT hT1 hSmall hta hsout hS hCp hCg hE hE1 hArea p eQ e hQ he hLower ψ θ
  dsimp only
  intro hEnd hSchedule hStage hCover hNeutral hUpper hBud hStable hGrowth hMacro hBox hCore hVar radius hRadius hSep hCar φQ hφQ Φ
    hRows hClosed hWitness U hU hUS hComparison
  let τ := tau q L k
  let τD := tau q L ((k:ℕ)+1)
  let te := time ta τD sout
  let μQ := QuietHierarchyInitialCarrier.tag eQ p
  let μT := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ := fun h : Fin 2 => if h=0 then μQ else μT
  let φ := Φ (Fin.last (k:ℕ))
  let Ω := (e ψ).vorticity
  let P := fun h s => actualParameters q L (μ h) k (φ h) (time te τ s)
  let shp := fun h s => ActualReceiverShapeBounds.state q L k (μ h) (time te τ s)
  let rate := OriginalReceiverSignedPrefix.rate q L te k μT μQ
  have hτ : 0 < τ := tau_pos q L k
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg (tau_pos q L _).le hsout)
  have hEndU : te+τ*U ≤ T := by
    calc
      _ ≤ te+τ*(timeRatio q L k*S) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hUS hτ.le)
      _ = te+τD*S := by change te+τ*((τD/τ)*S)=_; rw [←mul_assoc,mul_div_cancel₀ _ hτ.ne']
      _ ≤ T := hEnd
  have ht {s : ℝ} (hs : s ∈ Icc (0:ℝ) U) : time te τ s ∈ Icc (0:ℝ) T :=
    ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEndU⟩
  have hRaw := (macro_on_prefix hδ.le hT hT1 hT le_rfl p (u 0) he ψ hMacro).1
  have hAll := hPaths (k:=(k:ℕ)) hk hT hT1 hq hNum.1 hNum.2.1 hδ hδmax hSmall hta hsout hS hEnd hK hCp hCg hE hE1 hArea
    p u ha₀ hSource hQ.2.1 hQ.2.2.2.2.2.2.2.2.1 he ψ θ hStage hMacro hCover hNeutral hUpper Φ hRows hClosed
  have hMar : h L/4 ≤ δ := by linarith only [hMargin]
  have hLine := MaterialAdjacentLineFromTags.on_history (k:=(k:ℕ)) hk hT hT1 hq hNum.1 hNum.2.1 hδ hδmax (half_pos hap) hMar
    hte hU hEndU p (u 0) he ψ hMacro radius hRadius hSep hCar
  have hDist := QuietReceiverRigidChart.distance_on_histories hq hδ hδmax hrn hrn1 hCQ hCP hT hT1 ∅ hNum
    hQ he hLower ψ hBud hStable hGrowth k hk φQ φ hφQ hWitness hte hU hEndU hRaw hBox hCore hVar
  have ⟨hSh,hAbs⟩ := on_event hq hδ hδmax hrn hrn1 hCQ hT hT1 ∅ hNum hQ he hLower ψ k hk hte hU hEndU hRaw hBox hCore hVar
  have hR : ContinuousOn rate (Icc (0:ℝ) U) ∧ IntegrableOn rate (Icc 0 U) ∧
      ∀ s ∈ Icc (0:ℝ) U, lambda/2 ≤ rate s ∧ rate s ≤ M :=
    rate_bounds (p:=shp 1) (q:=shp 0) (B:=B) (zero_le_one.trans hCbnd)
      (fun x hx y hy => ⟨(hRates x hx y hy).1,(hRates x hx y hy).2.1⟩)
      (hSh 1) (hSh 0) (fun s hs => (hAbs s hs).1) (hWidth.2 k).le
  obtain ⟨hRateC,hRateI,hRate⟩ := hR
  have hLow := (ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioo (a:=(0:ℝ)) (b:=U))).mono
    (fun s hs => (hRate s (Ioo_subset_Icc_self hs)).1)
  have hPc : ContinuousOn (P 1) (Icc (0:ℝ) U) := ((hClosed (Fin.last (k:ℕ))).1 1).2.comp
    (show ContinuousOn (time te τ) (Icc (0:ℝ) U) by unfold time; fun_prop) (fun _ hs => ht hs)
  have hPB (s : ℝ) (hs : s ∈ Icc (0:ℝ) U) := And.intro (hRows _ (ht hs) 1).2.1 (hRows _ (ht hs) 1).2.2.1
  obtain ⟨hSig,hSplit⟩ := hProj hte hU hδmax hSchedule hLine θ φQ (P 1) (P 0) hPc hPB hDist
    rate hRateI (fun s hs => (hRate s hs).2) hLow hComparison
  exact ⟨hRateC,hRateI,hRate,integrated hWidth.1 hU hUS ha₀ hSource hAll φQ rate hRateI hSig hSplit⟩

/-- Compatibility with the original stronger adjacent-radius API. -/
theorem on_original_stage : ∃ C > 0, ∃ M > 0, ∃ c > 0, M*c ≤ 1/4 ∧
    ∀ {q K a₀ C₀ ap δ rn B CQ Cphase Cres Cevt Cb Csched Ccmp tol : ℝ}, 3 ≤ q → 16 ≤ K → a₀ < 0 →
    0 ≤ C₀ → 0 < ap → 0 < δ → δ ≤ 1/64 → 0 < rn → rn ≤ 1/16 → 1 ≤ CQ → 0 ≤ Cphase →
    0 ≤ Csched → 0 ≤ Ccmp → 0 < tol → ∀ u : ℝ → VortexState,
    TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u →
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hq₀ : 1 < q} (k : Fin (N+1)), (k:ℕ) < N →
      ∀ {T ta sout S Tplus Cgeometry Ctail Rp Cp Cg E CU CP : ℝ}, 0 < T → T ≤ 1 →
      136*h L^beta q < δ → 0 ≤ ta → 0 ≤ sout → 0 < S → 0 ≤ Cp → 0 ≤ Cg →
      (eta q L (k+1:ℕ))^2 ≤ E → E ≤ 1 → 2*d q L k ≤ δ*R L k →
      ∀ (p : Parameters q L B N) {eQ : ∀ p : Parameters q L B N,
        LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
        {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e →
      LowerMatchingData q L B N p u eQ e → ∀ ψ θ : ℝ,
      let μQ := QuietHierarchyInitialCarrier.tag eQ p
      let μT := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let μ := fun h : Fin 2 => if h=0 then μQ else μT
      let Ω := (e ψ).vorticity
      let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      let F := IntervalContinuousFlow.forward 1 (fun t => canonicalVelocity (Ω t))
      let τ := tau q L k
      let τD := tau q L ((k:ℕ)+1)
      let te := time ta τD sout
      let rate := OriginalReceiverSignedPrefix.rate q L te k μT μQ
      te+τD*S ≤ T → te ≤ Csched*(∑ j ∈ Finset.Icc ((k:ℕ)+1) N, tau q L j*(1+ell q L j)) →
      PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rp Cp Cg K N k Ω μT u ta sout S E (Circle.exp θ) →
      ActivatedCoverage q L δ Ctail K te (te+τD*S) N k Ω μT →
      NeutralData q L N μQ → UpperData q L δ CU CP N μQ →
      QuietPatchBudgetData q L δ rn (2*CQ) N (eQ p).vorticity μQ → QuietStableData q L (2*CQ) Cb N μQ →
      QuietOffsetGrowthData q L Cevt N μQ →
      (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
        y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μT j i t y=0) →
      (∀ t ∈ Icc (0:ℝ) T, axes q L k μT t ∈ SourceQuietChartClosure.sourceBox) →
      (∀ t ∈ Icc (0:ℝ) T, SourceSupportRadiusContinuity.rawRadius (μ₀ k) F
        (ClusterCorrectedTransport.centers (μT k)) t ≤ d q L k*(rn/2)) →
      (∀ t ∈ Icc (0:ℝ) T, (∑ i : Fin 4, variance (μT k i t)) ≤ 8*CQ*(Scales.a q L k)^2) →
      ∀ radius : ℕ → ℝ, (∀ j ∈ Icc (k:ℕ) ((k:ℕ)+1), ap ≤ radius j ∧ radius j ≤ 1) →
      (∀ t ∈ Icc (0:ℝ) T, ∀ j ∈ Icc (k:ℕ) ((k:ℕ)+1), ∀ i l : Fin 4, i ≠ l →
        radius j*d q L j ≤ ‖center (μT j i t)-center (μT j l t)‖) →
      (∀ t ∈ Icc (0:ℝ) T, ∀ j ∈ Icc (k:ℕ) ((k:ℕ)+1), ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
        y ∉ Metric.closedBall (center (μT j i t)) (radius j*d q L j/32) → μT j i t y=0) →
      ∀ φQ : ℝ → ℝ, QuietLift q L k μQ φQ → ∀ Φ : Fin ((k:ℕ)+1) → Fin 2 → ℝ → ℝ,
      let φ := Φ (Fin.last (k:ℕ))
      let P := fun h s => actualParameters q L (μ h) k (φ h) (time te τ s)
      let D := pathCost q L E K Cp Cg Cgeometry (impulseCoefficient Ctail K) (costCoefficient Ctail K) C₀ te N k μ φ
      ChartRows q L T k μ φ → ClosedParameterData q L T k μ Φ →
      PhaseWitnessData q L δ 0 (T/τ) Cphase Cres k N (eQ p).vorticity μQ (φ 0) →
      ∀ U ≥ 0, U ≤ timeRatio q L k*S →
      (∀ s ∈ Icc (0:ℝ) (min (c*Real.log (Scales.D q L k)) U), weight rate s*‖P 1 s-P 0 s‖ ≤ Ccmp*(epsilon q L k+(eta q L k)^2)) →
      ContinuousOn rate (Icc (0:ℝ) U) ∧ IntegrableOn rate (Icc 0 U) ∧
      (∀ s ∈ Icc (0:ℝ) U, lambda/2 ≤ rate s ∧ rate s ≤ M) ∧
      ContinuousOn (upperDifference q L te N k μ φ) (Icc (0:ℝ) U) ∧
      ContinuousOn (inner q L te N k μ φ u θ φQ) (Icc (0:ℝ) U) ∧ IntegrableOn (inner q L te N k μ φ u θ φQ) (Icc 0 U) ∧
      Weighted rate (fun s => |inner q L te N k μ φ u θ φQ s|/epsilon q L k) U (C*(∫ s in 0..U, weight rate s*D s)+tol) := by
  obtain ⟨C,hC,M,hM,c,hc,hMc,h⟩ := on_original_stage_half_gap
  refine ⟨C,hC,M,hM,c,hc,hMc,?_⟩
  intro q K a₀ C₀ ap δ rn B CQ Cphase Cres Cevt Cb Csched Ccmp tol hq hK ha₀ hC₀ hap hδ hδmax hrn hrn1 hCQ hCP hCs hCmp htol u hSource
  filter_upwards [h (B:=B) (Cres:=Cres) (Cevt:=Cevt) (Cb:=Cb) hq hK ha₀ hC₀ hap hδ hδmax hrn hrn1 hCQ hCP hCs hCmp htol u hSource] with L hh
  intro N hq₀ k hk T ta sout S Tplus Cgeometry Ctail Rp Cp Cg E CU CP hT hT1 hSmall hta hsout hS hCp hCg hE hE1 hArea p eQ e hQ he hLower ψ θ
  dsimp only
  intro hEnd hSchedule hStage hCover hNeutral hUpper hBud hStable hGrowth hMacro hBox hCore hVar radius hRadius hSep hCar φQ hφQ Φ hRows hClosed hWitness U hU hUS hComparison
  exact hh k hk hT hT1 hSmall hta hsout hS hCp hCg hE hE1 hArea p hQ he hLower ψ θ hEnd hSchedule hStage hCover hNeutral hUpper hBud hStable hGrowth hMacro hBox hCore hVar radius
    (fun j hj => ⟨(half_le_self hap.le).trans (hRadius j hj).1,(hRadius j hj).2⟩) hSep hCar φQ hφQ Φ hRows hClosed hWitness U hU hUS hComparison

end EulerLean.Patch.ActualReceiverInnerForcing

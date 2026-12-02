import EulerLean.Patch.MaterialReceiverComparisonBound
import EulerLean.Patch.ActualReceiverPathCostWeighted
import EulerLean.Patch.MaterialReceiverGrowth

/-! The scalar equation and full absolute remainder (5.22) on the
two original material histories, printed pp. 53–58. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalMaterialReceiverRemainder
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField SourceNormalizationJetsC1
open ActualReceiverCenteredPaths HierarchyQuietSelectedLowerCoordinateC1
open MaterialReceiverSectionPhase ReceiverCoefficient SignedMoment CurrentWeightedDifferenceIntegral WeightedPhysicalGradientTails
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedStableRateC1 HierarchyQuietSelectedAngularPatchC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchySourceCurrentWeightedDefectC1 (axes)
open OriginalReceiverStoppedCharts CorrectedEnergyStatic SourceSaddleRateDifference
open MatchedOutgoingPhysicalGradient ActivatedDeepGradientTails MatchedOutgoingNeutralEnvelopes
open PhysicalNeutralGradientTails HierarchyQuietSelectedNeutralUpperC1
open QuietHierarchyEulerParameterFamily (Parameters)
open SelectedFineTriangularWeightedRemainderHelper WeightedWienerSpace ReceiverShootingPhaseInterval
open scoped ENNReal Topology

/-- Every preceding original configuration stays in its short graph
clock over the scheduled receiver interval. -/
theorem coarse_clocks {q Cs τStar : ℝ} (hq : 3 ≤ q) (hCs : 0 ≤ Cs) (hStar : 0 < τStar) :
    ∀ᶠ L : ℝ in atTop, ∀ (k : ℕ) (te s : ℝ), 0 ≤ te → te/tau q L k ≤ 1 →
      0 ≤ s → s ≤ Cs*(1+ell q L k) → ∀ j < k, time te (tau q L k) s/tau q L j ≤ τStar := by
  have hC : 0 < 1+Cs := by positivity
  filter_upwards [eventually_ge_atTop (Real.log 8),ReceiverComparisonMargins.adjacent hq (div_pos hStar hC) 1] with L hL hRatio
  intro k te s hte hEntry hs hSched j hj
  cases k with
  | zero => omega
  | succ m =>
    let τ := tau q L (m+1)
    have hτ : 0 < τ := tau_pos q L _
    have hLo := HierarchyNeutralTailClock.tau_le hq (L_pos_of_log_eight_le hL).le (Nat.le_of_lt_succ hj)
    have hT : te/τ+s ≤ (1+Cs)*(1+ell q L (m+1)) := by nlinarith only [hEntry,hSched,ell_nonneg hq hL (m+1)]
    have hD : τ/tau q L j ≤ timeRatio q L m := div_le_div_of_nonneg_left hτ.le (tau_pos q L m) hLo
    have hBound := (le_div_iff₀ hC).mp (hRatio m (m+1) le_rfl)
    rw [pow_one] at hBound
    calc
      _ = (te/τ+s)*(τ/tau q L j) := by dsimp only [time]; field_simp [hτ.ne',(tau_pos q L j).ne']; dsimp only [τ]; ring
      _ ≤ ((1+Cs)*(1+ell q L (m+1)))*timeRatio q L m := mul_le_mul hT hD
        (div_nonneg hτ.le (tau_pos q L j).le) ((add_nonneg (div_nonneg hte hτ.le) hs).trans hT)
      _ ≤ _ := by linarith only [hBound]

/-- Identical physical initial tags at the receiver give a zero expanding
difference, independently of the chart representations of the two phases. -/
theorem physical_zero {q L T : ℝ} {k : ℕ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {φ : Fin 2 → ℝ → ℝ} (hT : 0 ≤ T) (hRows : ChartRows q L T k μ φ)
    (hm : ∀ i, μ 1 k i 0=μ 0 k i 0) : MaterialReceiverExpandingEquation.difference q L 0 k μ φ 0=0 := by
  have hs (h : Fin 2) := QuietReceiverRigidChart.parameters_shape (φ h)
    (show axes q L k (μ h) 0 ∈ SourceQuietChartClosure.sourceBox from
      ⟨actualParameters q L (μ h) k (φ h) 0,(hRows 0 ⟨le_rfl,hT⟩ h).2⟩)
  have hx : axes q L k (μ 1) 0=axes q L k (μ 0) 0 := by unfold axes; simp only [hm]
  simp only [MaterialReceiverExpandingEquation.difference,time,mul_zero,add_zero,hs,ActualReceiverShapeBounds.state,
    HierarchySourceCurrentWeightedDefectC1.unstable,hx,sub_self]

private theorem absolute_sum {a X Y : ℝ → ℝ} {U ε Jx Jy : ℝ} (hU : 0 ≤ U) (hε : 0 < ε)
    (ha : ContinuousOn (weight a) (Icc (0:ℝ) U)) (hX : IntegrableOn X (Icc 0 U)) (hY : IntegrableOn Y (Icc 0 U))
    (hXB : (∫ s in 0..U, weight a s*|X s|)/ε ≤ Jx)
    (hYB : (∫ s in 0..U, weight a s*(|Y s|/ε)) ≤ Jy) :
    IntegrableOn (fun s => weight a s*|X s+Y s|) (Icc 0 U) ∧
    ∀ v ∈ Icc (0:ℝ) U, (∫ s in 0..v, weight a s*|X s+Y s|)/ε ≤ Jx+Jy := by
  have hAx : IntegrableOn (fun s => |X s|) (Icc 0 U) := hX.abs
  have hAy : IntegrableOn (fun s => |Y s|) (Icc 0 U) := hY.abs
  have hAxy : IntegrableOn (fun s => |X s+Y s|) (Icc 0 U) := (hX.add hY).abs
  have hWI := hAxy.continuousOn_mul ha isCompact_Icc
  have hIxy := (intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hWI
  have hIx := (intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr (hAx.continuousOn_mul ha isCompact_Icc)
  have hIy := (intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr (hAy.continuousOn_mul ha isCompact_Icc)
  have hMajor := intervalIntegral.integral_mono_on hU hIxy (hIx.add hIy)
    (fun s _ => (mul_le_mul_of_nonneg_left (abs_add_le (X s) (Y s)) (Real.exp_pos _).le).trans_eq (mul_add _ _ _))
  rw [intervalIntegral.integral_add hIx hIy] at hMajor
  have hY' : (∫ s in 0..U, weight a s*|Y s|)/ε ≤ Jy := by
    rw [←intervalIntegral.integral_div]
    simpa only [mul_div_assoc] using hYB
  refine ⟨hWI,?_⟩
  intro v hv
  have hPrefix := intervalIntegral.integral_mono_interval (a:=(0:ℝ)) (c:=0) le_rfl hv.1 hv.2
    (Filter.Eventually.of_forall (fun s => mul_nonneg (Real.exp_pos _).le (abs_nonneg (X s+Y s)))) hIxy
  exact ((div_le_div_of_nonneg_right (hPrefix.trans hMajor) hε.le).trans_eq (add_div _ _ _)).trans (add_le_add hXB hY')


/-- The expanding material difference and its full weighted error, with
the same original quiet/triggered tags, measured section angle, choice
of scale and stopped clock. The comparison estimate (5.24) and the
provisional impulse and expanding faces remain the inputs of the
coupled argument. At a matched physical-zero entry, or after paying the
inherited entry term, this also gives the strict early and signed faces
with the true forcing and a fixed entrance and discrepancy threshold. -/
theorem on_stage_half_gap {q K a₀ C₀ ap δ rn B CQ Cphase Cres Cevt Cb
    Cf Ccentral Cq CqPhase Cshape Cy τStar Cp Cg Cgeometry Ctail : ℝ}
    (hq : 3 ≤ q) (hK : 16 ≤ K) (ha₀ : a₀ < 0) (hC₀ : 0 < C₀)
    (hap : 0 < ap) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrn1 : rn ≤ 1/16)
    (hCQ : 1 ≤ CQ) (hCP : 0 ≤ Cphase) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf)
    (hCq : 0 ≤ Cq) (hShape : 0 ≤ Cshape) (hEvt : 0 ≤ Cevt) (hY : 0 ≤ Cy) (hτStar : 0 < τStar)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cq CqPhase) (hCp : 0 ≤ Cp) (hCg : 0 ≤ Cg)
    (u : ℝ → VortexState) (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u) :
    ∃ Cz ≥ (1:ℝ), ∃ M > 0, ∃ ent > 0, ∃ A ≥ (1:ℝ), ∀ Cstar ≥ 2*A, ∀ hExit > 0,
    ∀ Ccmp ≥ 0, ∀ Cs ≥ 0, ∀ Csched ≥ 0, ∀ tol > 0, ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hq₀ : 1 < q} (k : Fin (N+1)), (k:ℕ) < N →
      ∀ {T ta sout S Tplus Rp ζ CU CP κ Λ Cscaled : ℝ}, 0 < T → T ≤ 1 →
      136*h L^beta q < δ → 0 ≤ ta → 0 ≤ sout → 0 < S → 0 ≤ ζ →
      ζ+(eta q L ((k:ℕ)+1))^2 ≤ 1 → 2*d q L k ≤ δ*R L k →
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
      PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rp Cp Cg K N k Ω μT u ta sout S (ζ+(eta q L ((k:ℕ)+1))^2) (Circle.exp θ) →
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
      let Ω₂ := fun h : Fin 2 => if h=0 then (eQ p).vorticity else Ω
      let D := MaterialReceiverExpandingEquation.difference q L te k μ φ
      let f := actualForcing u (timeRatio q L k) (relative μT k te θ φQ)
      let Rcmp := MaterialReceiverExpandingEquation.comparison q L te k Ω₂ μ φ
      let Rin := ActualReceiverInnerForcing.inner q L te N k μ φ u θ φQ
      let Rfull := fun s => Rcmp s+Rin s
      ChartRows q L T k μ φ → ClosedParameterData q L T k μ Φ → ActualParameterJetsData q L T k N Ω₂ μ Φ →
      PhaseWitnessData q L δ 0 (T/τ) Cphase Cres k N (eQ p).vorticity μQ (φ 0) →
      ScaledQueryData q L 0 (T/τ) Cscaled Cevt k μ φ →
      ∀ G : Fin (k:ℕ) → Fin 4 → Fin 2 → ℝ → Space ℤ, ActualLowerShapeData q L T κ Λ τStar Cy Cshape μ k Φ G →
      ∀ U ≥ 0, U ≤ timeRatio q L k*S → U ≤ Cs*(1+ell q L k) → ∀ EU ≥ 0, EU ≤ Cstar →
      (∀ s ∈ Ioo (0:ℝ) U, ActualFinePatchSizeData q L (2*rn) (time te τ s) k Ω₂ μ) →
      (∀ s ∈ Icc (0:ℝ) U,
        let x := ‖(positionRatio q L k)⁻¹ • ((P 1 s).2.2-(P 0 s).2.2)‖
        let E := ‖P 1 s-P 0 s‖+coordinateMaximum q L κ Λ μ k Φ G (time te τ s)
        let H := Ccmp*(epsilon q L k+(eta q L k)^2)*(1+EU)
        x ≤ 1 ∧ weight rate s*E ≤ H ∧ weight rate s*x ≤ H) →
      AbsolutelyContinuousOnInterval D 0 U ∧ ContinuousOn rate (Icc (0:ℝ) U) ∧ IntegrableOn rate (Icc 0 U) ∧
      (∀ s ∈ Icc (0:ℝ) U, lambda/2 ≤ rate s ∧ rate s ≤ M) ∧ IntegrableOn f (Icc 0 U) ∧
      IntegrableOn Rfull (Icc 0 U) ∧
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 U)), HasDerivAt D (rate s*D s+epsilon q L k*f s+Rfull s) s) ∧
      IntegrableOn (fun s => weight rate s*|Rfull s|) (Icc 0 U) ∧
      (∀ v ∈ Icc (0:ℝ) U, (∫ s in 0..v, weight rate s*|Rfull s|)/epsilon q L k ≤ Cz*ζ+tol*(1+EU)) ∧
      (te=0 → D 0=0) ∧
      ((te=0 ∨ |D 0| ≤ (mStar/16)*epsilon q L k) → ζ ≤ mStar/(32*Cz) → tol ≤ mStar/(32*(1+Cstar)) →
        (∀ s ∈ Icc (0:ℝ) U, weight rate s*|D s| ≤ A*epsilon q L k) ∧
        (∀ s ∈ Icc (0:ℝ) (min ent U), |D s| < hExit) ∧
        ((∃ v ∈ Icc psiMinus psiPlus, ∃ m : ℤ, relative μT k te θ φQ=v+(m:ℝ)*Real.pi) →
          ∀ v ∈ Icc ent U, cw*epsilon q L k < weight rate v*D v ∧ weight rate v*D v < CW*epsilon q L k)) := by
  obtain ⟨C,hC,M,hM,c,hc,hMc,hInner⟩ := ActualReceiverInnerForcing.on_original_stage_half_gap
  obtain ⟨Wg,hWg,hCost⟩ := ActualReceiverPathCostWeighted.uniform_payment lambda_pos
  obtain ⟨Cp₀,Cn,hCp₀,hCn,hPaths⟩ := ActualReceiverCenteredPaths.exists_constants
  obtain ⟨Bf,hBf,hForcing⟩ := MaterialReceiverGrowth.absolute_forcing u ha₀ hC₀.le hSource
  obtain ⟨ent,hEnt,Ms,hMs,cs,hcs,hMcs,hc4,hSigned⟩ := StoppedReceiverEffectiveRate.signed_on_hierarchy
  let A := 1+Bf
  have hA : 1 ≤ A := le_add_of_nonneg_right hBf
  have hA₀ := zero_le_one.trans hA
  have hm := ReceiverShootingPhaseInterval.properties.1
  have hm₁ := ReceiverShootingPhaseInterval.properties.2.1
  let CI := impulseCoefficient Ctail K
  let CB := costCoefficient Ctail K
  let g := |UpperGradientMaterialMeans.gradientCoefficient K Cp Cg Cgeometry CI CB C₀|
  let Cz := 1+C*(64*(Wg*g))
  have hg : 0 ≤ g := abs_nonneg _
  have hCz : 1 ≤ Cz := le_add_of_nonneg_right (by positivity)
  refine ⟨Cz,hCz,M,hM,ent,hEnt,A,hA,?_⟩
  intro Cstar hStarBig hExit hExit₀ Ccmp hCmp Cs hCs Csched hSched tol htol
  have hStar : 0 ≤ Cstar := (mul_nonneg (by norm_num) hA₀).trans hStarBig
  let Cm := Ccmp*(1+Cstar)
  have hCm : 0 ≤ Cm := by dsimp only [Cm]; positivity
  let e := tol/(4*(C+1))
  have he : 0 < e := div_pos htol (by positivity)
  filter_upwards [hInner (B:=B) (Cres:=Cres) (Cevt:=Cevt) (Cb:=Cb) hq hK ha₀ hC₀.le hap hδ hδmax hrn hrn1 hCQ hCP hSched hCm he u hSource,
    hCost (K:=K) (Cp:=Cp) (Cg:=Cg) (Cgeometry:=Cgeometry) (CI:=CI) (CB:=CB) hq hC₀.le hCm hCs hSched he,
    MaterialReceiverComparisonBound.on_schedule (B:=B) hq hf.le hCq hShape hEvt hY (zero_le_one.trans hCQ) hCmp hCs (half_pos htol),
    SourceComparisonShortClock.eventually_finite_schedule hq hSched zero_lt_one,coarse_clocks hq hCs hτStar,
    hSigned u hq ha₀ hK hC₀ hSource (shapeCost CQ) |B| A Csched (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _) hA₀ hSched,
    MaterialReceiverGrowth.early_face (ent:=ent) hq hA₀ hM.le hExit₀,
    eventually_numerical (B:=B) (C:=2*CQ) (ε:=1) (η₀:=1) hq (by linarith only [hCQ]) hδ hrn (hrn1.trans (by norm_num)) zero_lt_one zero_lt_one ∅]
    with L hInner hCost hCmpPaid hTimes hShort hSign hEarly hNum
  intro N hq₀ k hk T ta sout S Tplus Rp ζ CU CP κ Λ Cscaled hT hT1 hSmall hta hsout hS hζ hZ1 hArea p eQ eT hQ hTag hLower ψ θ
  dsimp only
  intro hEnd hSchedule hStage hCover hNeutral hUpper hBud hStable hGrowth hMacro hBox hCore hVar radius hRadius hSep hCar φQ hφQ Φ
    hRows hClosed hJets hWitness hScaled G hLShape U hU hUS hHorizon EU hEU hEUstar hPatch h524
  let τ := tau q L k
  let τD := tau q L ((k:ℕ)+1)
  let te := time ta τD sout
  let μQ := QuietHierarchyInitialCarrier.tag eQ p
  let μT := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ := fun h : Fin 2 => if h=0 then μQ else μT
  let Ω := (eT ψ).vorticity
  let Ω₂ := fun h : Fin 2 => if h=0 then (eQ p).vorticity else Ω
  let φ := Φ (Fin.last (k:ℕ))
  let P := fun h s => actualParameters q L (μ h) k (φ h) (time te τ s)
  let rate := OriginalReceiverSignedPrefix.rate q L te k μT μQ
  let Rcmp := MaterialReceiverExpandingEquation.comparison q L te k Ω₂ μ φ
  let Rin := ActualReceiverInnerForcing.inner q L te N k μ φ u θ φQ
  let ε := epsilon q L k
  let η := eta q L k
  have hτ : 0 < τ := tau_pos q L k
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg (tau_pos q L _).le hsout)
  have hEntry := (hTimes.2.2 k ((k:ℕ)+1) N (Nat.lt_succ_self _) te hte hSchedule).le
  have hε : 0 < ε := epsilon_pos (L_pos_of_log_eight_le hTimes.1) q k
  have hE : (eta q L ((k:ℕ)+1))^2 ≤ ζ+(eta q L ((k:ℕ)+1))^2 := le_add_of_nonneg_left hζ
  have hEndU : te+τ*U ≤ T := by
    calc
      _ ≤ te+τ*(timeRatio q L k*S) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hUS hτ.le)
      _ = te+τD*S := by change te+τ*((τD/τ)*S)=_; rw [←mul_assoc,mul_div_cancel₀ _ hτ.ne']
      _ ≤ T := hEnd
  have ht {s : ℝ} (hs : s ∈ Icc (0:ℝ) U) : time te τ s ∈ Icc (0:ℝ) T :=
    ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEndU⟩
  have hChartCost (s : ℝ) (hs : s ∈ Icc (0:ℝ) U) : weight rate s*‖P 1 s-P 0 s‖ ≤ Cm*(ε+η^2) := by
    have hEl : 0 ≤ coordinateMaximum q L κ Λ μ k Φ G (time te τ s) := by unfold coordinateMaximum; positivity
    have h := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hEl) (Real.exp_pos _).le).trans (h524 s hs).2.1
    apply h.trans
    dsimp only [Cm]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add_left hEUstar 1) (by positivity : 0 ≤ Ccmp*(ε+η^2))]
  obtain ⟨hrC,hrI,hrBounds,hUC,hiC,hiI,hiPay⟩ := hInner k hk hT hT1 hSmall hta hsout hS hCp hCg hE hZ1 hArea
    p hQ hTag hLower ψ θ hEnd hSchedule hStage hCover hNeutral hUpper hBud hStable hGrowth hMacro hBox hCore hVar radius
    hRadius hSep hCar φQ hφQ Φ hRows hClosed hWitness U hU hUS
    (fun s hs => hChartCost s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩)
  have hAll := hPaths (k:=(k:ℕ)) hk hT hT1 hq hTimes.1 hTimes.2.1 hδ hδmax hSmall hta hsout hS hEnd hK hCp hCg hE hZ1 hArea
    p u ha₀ hSource hQ.2.1 hQ.2.2.2.2.2.2.2.2.1 hTag ψ θ hStage hMacro hCover hNeutral hUpper Φ hRows hClosed
  have hLow := (ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioo (a:=(0:ℝ)) (b:=U))).mono
    (fun s hs => (hrBounds s (Ioo_subset_Icc_self hs)).1)
  have hB := ((hCost k N te hte hSchedule ζ hζ Cp₀ Cn θ S T hCn.le hEnd μ Φ u hClosed hAll).2
    U hU hUS hHorizon rate hrI hLow hChartCost).1.2.2.2
  have hInnerPaid : (∫ s in 0..U, weight rate s*(|Rin s|/ε)) ≤ C*(64*(Wg*g)*ζ+e)+e :=
    hiPay.2.2.2.trans (add_le_add (mul_le_mul_of_nonneg_left hB hC.le) le_rfl)
  have hRaw := (macro_on_prefix hδ.le hT hT1 hT le_rfl p (u 0) hTag ψ hMacro).1
  obtain ⟨hShapes,hAbs⟩ := OriginalReceiverStoppedCharts.on_event hq hδ hδmax hrn hrn1 hCQ hT hT1 ∅ hNum
    hQ hTag hLower ψ k hk hte hU hEndU hRaw hBox hCore hVar
  have hFull := MaterialReceiverExpandingEquation.full_remainder (θ:=θ) (Φ:=Φ) (Ω:=Ω₂) hk.le hT.le hte hU hEndU hRows hClosed hJets u ha₀ hSource φQ
  have hCI := MaterialReceiverComparisonBound.comparison_integrable hk.le hT.le hte hU hEndU hRows hClosed hJets u ha₀ hSource φQ hiI
  have hComp := hCmpPaid k N κ Λ te U EU Ω₂ μ Φ G hte hEntry hU hHorizon hEU hrI
    (fun s hs => (half_pos lambda_pos).le.trans (hrBounds s hs).1) hCI (by
      intro s hs
      have htc := ht (Ioo_subset_Icc_self hs)
      have hto : time te τ s ∈ Ioo (0:ℝ) T := ⟨add_pos_of_nonneg_of_pos hte (mul_pos hτ hs.1),
        (add_lt_add_of_le_of_lt (le_refl te) (mul_lt_mul_of_pos_left hs.2 hτ)).trans_le hEndU⟩
      have hFine := weighted_remainder_at hf hJac hCq (L_pos_of_log_eight_le hTimes.1).le hStatic hk.le Ω₂ μ Φ G hJets hScaled hLShape
        (hPatch s hs) hto (show time te τ s=time te τ s from rfl)
        (fun j => hShort k te s hte hEntry hs.1.le (hs.2.le.trans hHorizon) j j.isLt) (fun h => (hRows _ htc h).2)
      have hshape := QuietReceiverRigidChart.parameters_shape (φ 0) (show axes q L k (μ 0) (time te τ s) ∈ SourceQuietChartClosure.sourceBox
        from ⟨P 0 s,(hRows _ htc 0).2⟩)
      refine ⟨fun h => (hRows _ htc h).2.1,?_,?_,hFine.2.2.2.2.2.2,h524 s (Ioo_subset_Icc_self hs)⟩
      · change |(P 0 s).1.2.1| ≤ _
        change (P 0 s).1=_ at hshape
        rw [hshape]; exact (hAbs s (Ioo_subset_Icc_self hs)).1
      · intro h
        fin_cases h
        · exact (hQ.2.2.2.2.2.2.2.2.2.2 _ ⟨htc.1,htc.2.trans hT1⟩ k).2.2.2.le
        · exact hVar _ htc)
  have hwC : ContinuousOn (weight rate) (Icc (0:ℝ) U) := (((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hrI).absolutelyContinuousOnInterval_intervalIntegral
    (by simp)).continuousOn.mono Icc_subset_uIcc |>.neg.rexp
  obtain ⟨hSumI,hSum⟩ := absolute_sum hU hε hwC hCI hiI (hComp.2 U ⟨hU,le_rfl⟩) hInnerPaid
  let D := MaterialReceiverExpandingEquation.difference q L te k μ φ
  let Rfull := fun s => Rcmp s+Rin s
  let f := actualForcing u (timeRatio q L k) (relative μT k te θ φQ)
  let J := Cz*ζ+tol*(1+EU)
  have hPrice (v : ℝ) (hv : v ∈ Icc (0:ℝ) U) : (∫ s in 0..v, weight rate s*|Rfull s|)/ε ≤ J := by
    apply (hSum v hv).trans
    have heq : (C+1)*e=tol/4 := by dsimp only [e]; field_simp [show C+1 ≠ 0 by positivity]
    dsimp only [J,Cz]
    nlinarith only [heq,hζ,mul_nonneg htol.le hEU,htol.le]
  have hZero (hz : te=0) : D 0=0 := by
    dsimp only [D]; rw [hz]
    exact physical_zero hT.le hRows (fun i => (hLower ψ k hk i).2.2.1)
  refine ⟨hFull.1,hrC,hrI,hrBounds,hFull.2.2.2.1,hFull.2.2.2.2.1,hFull.2.2.2.2.2,hSumI,hPrice,hZero,?_⟩
  intro hIn hζsmall htolSmall
  have hInitial : |D 0| ≤ (mStar/16)*ε := hIn.elim (fun hz => by rw [hZero hz,abs_zero]; positivity) id
  have hCz₀ : 0 < Cz := zero_lt_one.trans_le hCz
  have hz' := (le_div_iff₀ (by positivity : 0 < 32*Cz)).mp hζsmall
  have ht' := (le_div_iff₀ (by positivity : 0 < 32*(1+Cstar))).mp htolSmall
  have hBudget : mStar/16+J ≤ mStar/4 := by
    dsimp only [J]
    nlinarith only [hz',ht',hm.le,mul_le_mul_of_nonneg_left hEUstar htol.le]
  have hr₁ : timeRatio q L k ≤ 1 := (div_le_one hτ).mpr
    (HierarchyNeutralTailClock.tau_le hq (L_pos_of_log_eight_le hTimes.1).le (Nat.le_succ _))
  have hF := hForcing (timeRatio_pos q L k) hr₁ hU (relative μT k te θ φQ) rate hrI (fun s hs => (hrBounds s hs).1)
  have hAmp0 := MaterialReceiverGrowth.amplitude hU hε hFull.1 hrI hFull.2.2.2.1 hFull.2.2.2.2.1 hFull.2.2.2.2.2 hInitial hF hPrice
  have hAmp (v : ℝ) (hv : v ∈ Icc (0:ℝ) U) : weight rate v*|D v| ≤ A*ε :=
    (hAmp0 v hv).trans (mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith only [hBudget,hm₁]) hε.le)
  refine ⟨hAmp,hEarly k U hU rate D hrI (fun s hs => (hrBounds s hs).2) hAmp,?_⟩
  rintro ⟨v,hv,m,hψ⟩
  let shp := fun h s => ActualReceiverShapeBounds.state q L k (μ h) (time te τ s)
  have hDelta (s : ℝ) (hs : s ∈ Icc (0:ℝ) U) : D s=(shp 1 s).2.1-(shp 0 s).2.1 := by
    have hSh (h : Fin 2) : (P h s).1=shp h s := QuietReceiverRigidChart.parameters_shape (φ h)
      ⟨P h s,(hRows _ (ht hs) h).2⟩
    change (P 1 s).1.2.1-(P 0 s).1.2.1=_
    rw [hSh,hSh]
  have hSignal (v' : ℝ) (ht' : v' ∈ Icc ent U) :
      3*mStar/4 ≤ ∫ s in 0..v', weight rate s*f s ∧ (∫ s in 0..v', weight rate s*f s) ≤ 1+mStar/4 := by
    have hSub : Icc (0:ℝ) v' ⊆ Icc 0 U := Icc_subset_Icc le_rfl ht'.2
    have hMod := (MaterialReceiverSectionPhase.at_mod_pi u (timeRatio q L k) _ v m hψ).1
    have hval := hSign k N te v' v hte ht'.1 hv hSchedule (shp 1) (shp 0)
      ((hShapes 1).1.mono hSub) ((hShapes 0).1.mono hSub)
      (fun s hs => (hShapes 1).2 (hSub hs)) (fun s hs => (hShapes 0).2 (hSub hs))
      (fun s hs => (hAbs s (hSub hs)).1)
      (fun s hs => (hAbs s ⟨hs.1,hs.2.trans ((min_le_right _ _).trans ht'.2)⟩).2)
      (fun s hs => by
        have hsu : s ∈ Icc (0:ℝ) U := ⟨hs.1,hs.2.trans ((min_le_right _ _).trans ht'.2)⟩
        rw [←hDelta s hsu]; exact hAmp s hsu)
    dsimp only [f]; rw [hMod]
    have hvLo := hval.2.2.2.2.2.2.1
    have hvHi := hval.2.2.2.2.2.2.2
    change 7*mStar/8 ≤ ∫ s in 0..v', weight rate s*actualForcing u (timeRatio q L k) v s at hvLo
    change (∫ s in 0..v', weight rate s*actualForcing u (timeRatio q L k) v s) ≤ 1+mStar/8 at hvHi
    exact ⟨(by linarith only [hm.le] : 3*mStar/4 ≤ 7*mStar/8).trans hvLo,hvHi.trans (by linarith only [hm.le])⟩
  obtain ⟨hLo,hHi⟩ := StoppedWeightedReceiverCrossing.source_margins hBudget
  exact (StoppedWeightedReceiverCrossing.strict_faces hU hε hFull.1 hrI hFull.2.2.2.1 hFull.2.2.2.2.1 hFull.2.2.2.2.2
    hInitial hSignal (fun s hs => (div_le_iff₀ hε).mp (hPrice s ⟨hEnt.le.trans hs.1,hs.2⟩)) hEnt.le hLo hHi).2

/-- Compatibility with the original stronger adjacent-radius API. -/
theorem on_stage {q K a₀ C₀ ap δ rn B CQ Cphase Cres Cevt Cb
    Cf Ccentral Cq CqPhase Cshape Cy τStar Cp Cg Cgeometry Ctail : ℝ}
    (hq : 3 ≤ q) (hK : 16 ≤ K) (ha₀ : a₀ < 0) (hC₀ : 0 < C₀)
    (hap : 0 < ap) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrn1 : rn ≤ 1/16)
    (hCQ : 1 ≤ CQ) (hCP : 0 ≤ Cphase) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf)
    (hCq : 0 ≤ Cq) (hShape : 0 ≤ Cshape) (hEvt : 0 ≤ Cevt) (hY : 0 ≤ Cy) (hτStar : 0 < τStar)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cq CqPhase) (hCp : 0 ≤ Cp) (hCg : 0 ≤ Cg)
    (u : ℝ → VortexState) (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u) :
    ∃ Cz ≥ (1:ℝ), ∃ M > 0, ∃ ent > 0, ∃ A ≥ (1:ℝ), ∀ Cstar ≥ 2*A, ∀ hExit > 0,
    ∀ Ccmp ≥ 0, ∀ Cs ≥ 0, ∀ Csched ≥ 0, ∀ tol > 0, ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hq₀ : 1 < q} (k : Fin (N+1)), (k:ℕ) < N →
      ∀ {T ta sout S Tplus Rp ζ CU CP κ Λ Cscaled : ℝ}, 0 < T → T ≤ 1 →
      136*h L^beta q < δ → 0 ≤ ta → 0 ≤ sout → 0 < S → 0 ≤ ζ →
      ζ+(eta q L ((k:ℕ)+1))^2 ≤ 1 → 2*d q L k ≤ δ*R L k →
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
      PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rp Cp Cg K N k Ω μT u ta sout S (ζ+(eta q L ((k:ℕ)+1))^2) (Circle.exp θ) →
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
      let Ω₂ := fun h : Fin 2 => if h=0 then (eQ p).vorticity else Ω
      let D := MaterialReceiverExpandingEquation.difference q L te k μ φ
      let f := actualForcing u (timeRatio q L k) (relative μT k te θ φQ)
      let Rcmp := MaterialReceiverExpandingEquation.comparison q L te k Ω₂ μ φ
      let Rin := ActualReceiverInnerForcing.inner q L te N k μ φ u θ φQ
      let Rfull := fun s => Rcmp s+Rin s
      ChartRows q L T k μ φ → ClosedParameterData q L T k μ Φ → ActualParameterJetsData q L T k N Ω₂ μ Φ →
      PhaseWitnessData q L δ 0 (T/τ) Cphase Cres k N (eQ p).vorticity μQ (φ 0) →
      ScaledQueryData q L 0 (T/τ) Cscaled Cevt k μ φ →
      ∀ G : Fin (k:ℕ) → Fin 4 → Fin 2 → ℝ → Space ℤ, ActualLowerShapeData q L T κ Λ τStar Cy Cshape μ k Φ G →
      ∀ U ≥ 0, U ≤ timeRatio q L k*S → U ≤ Cs*(1+ell q L k) → ∀ EU ≥ 0, EU ≤ Cstar →
      (∀ s ∈ Ioo (0:ℝ) U, ActualFinePatchSizeData q L (2*rn) (time te τ s) k Ω₂ μ) →
      (∀ s ∈ Icc (0:ℝ) U,
        let x := ‖(positionRatio q L k)⁻¹ • ((P 1 s).2.2-(P 0 s).2.2)‖
        let E := ‖P 1 s-P 0 s‖+coordinateMaximum q L κ Λ μ k Φ G (time te τ s)
        let H := Ccmp*(epsilon q L k+(eta q L k)^2)*(1+EU)
        x ≤ 1 ∧ weight rate s*E ≤ H ∧ weight rate s*x ≤ H) →
      AbsolutelyContinuousOnInterval D 0 U ∧ ContinuousOn rate (Icc (0:ℝ) U) ∧ IntegrableOn rate (Icc 0 U) ∧
      (∀ s ∈ Icc (0:ℝ) U, lambda/2 ≤ rate s ∧ rate s ≤ M) ∧ IntegrableOn f (Icc 0 U) ∧
      IntegrableOn Rfull (Icc 0 U) ∧
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 U)), HasDerivAt D (rate s*D s+epsilon q L k*f s+Rfull s) s) ∧
      IntegrableOn (fun s => weight rate s*|Rfull s|) (Icc 0 U) ∧
      (∀ v ∈ Icc (0:ℝ) U, (∫ s in 0..v, weight rate s*|Rfull s|)/epsilon q L k ≤ Cz*ζ+tol*(1+EU)) ∧
      (te=0 → D 0=0) ∧
      ((te=0 ∨ |D 0| ≤ (mStar/16)*epsilon q L k) → ζ ≤ mStar/(32*Cz) → tol ≤ mStar/(32*(1+Cstar)) →
        (∀ s ∈ Icc (0:ℝ) U, weight rate s*|D s| ≤ A*epsilon q L k) ∧
        (∀ s ∈ Icc (0:ℝ) (min ent U), |D s| < hExit) ∧
        ((∃ v ∈ Icc psiMinus psiPlus, ∃ m : ℤ, relative μT k te θ φQ=v+(m:ℝ)*Real.pi) →
          ∀ v ∈ Icc ent U, cw*epsilon q L k < weight rate v*D v ∧ weight rate v*D v < CW*epsilon q L k)) := by
  obtain ⟨Cz,hCz,M,hM,ent,hEnt,A,hA,h⟩ := on_stage_half_gap (B:=B) (Cres:=Cres) (Cb:=Cb) (Cgeometry:=Cgeometry) (Ctail:=Ctail)
    hq hK ha₀ hC₀ hap hδ hδmax hrn hrn1 hCQ hCP hf hJac hCq hShape hEvt hY hτStar hStatic hCp hCg u hSource
  refine ⟨Cz,hCz,M,hM,ent,hEnt,A,hA,?_⟩
  intro Cstar hStar hExit hExit₀ Ccmp hCmp Cs hCs Csched hSched tol htol
  filter_upwards [h Cstar hStar hExit hExit₀ Ccmp hCmp Cs hCs Csched hSched tol htol] with L hh
  intro N hq₀ k hk T ta sout S Tplus Rp ζ CU CP κ Λ Cscaled hT hT1 hSmall hta hsout hS hζ hZ1 hArea p eQ eT hQ hTag hLower ψ θ
  dsimp only
  intro hEnd hSchedule hStage hCover hNeutral hUpper hBud hStable hGrowth hMacro hBox hCore hVar radius hRadius hSep hCar φQ hφQ Φ hRows hClosed hJets hWitness hScaled G hLShape U hU hUS hHorizon EU hEU hEUstar hPatch h524
  exact hh k hk hT hT1 hSmall hta hsout hS hζ hZ1 hArea p hQ hTag hLower ψ θ hEnd hSchedule hStage hCover hNeutral hUpper hBud hStable hGrowth hMacro hBox hCore hVar radius
    (fun j hj => ⟨(half_le_self hap.le).trans (hRadius j hj).1,(hRadius j hj).2⟩) hSep hCar φQ hφQ Φ hRows hClosed hJets hWitness hScaled G hLShape U hU hUS hHorizon EU hEU hEUstar hPatch h524

end EulerLean.Patch.OriginalMaterialReceiverRemainder

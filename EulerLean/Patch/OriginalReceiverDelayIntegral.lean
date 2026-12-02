import EulerLean.Vortex.SourceSectionDelayPrimitive
import EulerLean.Foundation.LocalACScalarComposition
import EulerLean.Patch.ActualReceiverShapeBounds
import EulerLean.Patch.SelectedFinePhaseSameCapC1
import EulerLean.Patch.SelectedQuietPhaseDriftC1
import EulerLean.Patch.HierarchySourceStableBoundC1
import EulerLean.Vortex.SourceEntryMatching
import EulerLean.Patch.OriginalAbsoluteReceiverShape
import EulerLean.Patch.OriginalReceiverStoppedCharts


/-! True AC/FTC integration of the literal section-delay correction.
The residual below is the ACTUAL derivative difference, not a supplied
error certificate. Physical suppliers and uniform payment are separate. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceSectionDelayPath
open Set Filter MeasureTheory SourceSectionDelayPrimitive
open scoped Topology Interval

private theorem exists_bound : ∃ C:ℝ,1≤C ∧
    ∀ {S:ℝ},0≤S→∀p q:ℝ→SourceSaddleRateDifference.Shape,
    ContinuousOn p (Icc (0:ℝ) S)→ContinuousOn q (Icc (0:ℝ) S)→
    (∀s∈Icc (0:ℝ) S,p s∈smallSaddleBox ∧ q s∈smallSaddleBox)→
    (∀s∈Icc (0:ℝ) S,|(p s).2.1| <1/16)→
    AbsolutelyContinuousOnInterval (fun s=>(p s).2.1) 0 S→
    let U:=fun s=>(p s).2.1
    let rate:=fun s=>SourceSaddleRateDifference.effectiveRate (p s) (q s)
    let residual:=fun s=>deriv U s-coordinateRate (p s)*U s
    let cost:=fun s=>|(p s).1-1| +|(p s).2.2| +|residual s| +|(q s).2.1|
    IntervalIntegrable residual volume 0 S ∧ IntervalIntegrable cost volume 0 S ∧
    AbsolutelyContinuousOnInterval (fun s=>Q (U s)) 0 S ∧
    ∀a∈Icc (0:ℝ) S,∀b∈Icc a S,
      |(∫v in a..b,rate v-lambda)-(Q (U b)-Q (U a))| ≤C*(∫v in a..b,cost v) := by
  obtain ⟨Ci,hCi,hInternal⟩:=SourceSectionDelayPrimitive.exists_internal_bound
  obtain ⟨Ca,hCa,hColumns⟩:=SourceSaddleRateDifference.exists_bound
  refine ⟨Ci+Ca,by linarith,?_⟩
  intro S hS p q hp hq hBox hOpen hUAC
  dsimp only
  let U:=fun s=>(p s).2.1
  let rate:=fun s=>SourceSaddleRateDifference.effectiveRate (p s) (q s)
  let residual:=fun s=>deriv U s-coordinateRate (p s)*U s
  let cost:=fun s=>|(p s).1-1| +|(p s).2.2| +|residual s| +|(q s).2.1|
  have haC:ContinuousOn (fun s=>coordinateRate (p s)) (Icc (0:ℝ) S) := by
    intro s hs
    have hb:=(hBox s hs).1
    have hC:ContinuousAt coordinateRate (p s) :=
      (coordinateRate_smallChart_smooth_pos (p s).1 (p s).2.1 (p s).2.2
        (abs_le.mpr ⟨by linarith [hb.1.1],by linarith [hb.1.2]⟩)
        (abs_le.mpr ⟨by linarith [hb.2.1.1],hb.2.1.2⟩)
        (abs_le.mpr ⟨by linarith [hb.2.2.1],hb.2.2.2⟩)).1.continuousAt
    exact hC.comp_continuousWithinAt (hp s hs)
  have hRateC:ContinuousOn rate (Icc (0:ℝ) S) := by
    have hh:=SourceSaddleRateDifference.continuousOn_effectiveRate.comp (hp.prodMk hq) hBox
    simpa only [rate,Function.uncurry] using! hh
  have hUC:ContinuousOn U (Icc (0:ℝ) S) := hp.snd.fst
  have hResidualI:IntervalIntegrable residual volume 0 S :=
    hUAC.intervalIntegrable_deriv.sub ((haC.mul hUC).intervalIntegrable_of_Icc hS)
  have hCostI:IntervalIntegrable cost volume 0 S :=
    (((((hp.fst.sub continuousOn_const).abs).add hp.snd.snd.abs).intervalIntegrable_of_Icc hS).add
      hResidualI.norm).add (hq.snd.fst.abs.intervalIntegrable_of_Icc hS)
  have hRange:MapsTo U (uIcc (0:ℝ) S) (Ioo (-(1:ℝ)/16) (1/16)) := by
    intro s hs
    have hh:=abs_lt.mp (hOpen s (by simpa only [uIcc_of_le hS] using hs))
    exact ⟨by linarith only [hh.1],hh.2⟩
  have hQAC:AbsolutelyContinuousOnInterval (fun s=>Q (U s)) 0 S :=
    LocalACScalarComposition.comp_contDiffOn (γ:=U) (φ:=Q) (U:=Ioo (-(1:ℝ)/16) (1/16))
      hUAC isOpen_Ioo contDiffOn_Q hRange
  have hErrorI:IntervalIntegrable (fun s=>(rate s-lambda)-deriv (fun v=>Q (U v)) s) volume 0 S :=
    ((hRateC.sub continuousOn_const).intervalIntegrable_of_Icc hS).sub hQAC.intervalIntegrable_deriv
  have hAE:∀ᵐs∂(volume:Measure ℝ).restrict (Icc 0 S),
      |(rate s-lambda)-deriv (fun v=>Q (U v)) s| ≤(Ci+Ca)*cost s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      hUAC.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self)] with s hs hd
    have hsU:s∈uIcc (0:ℝ) S := by simpa only [uIcc_of_le hS] using hs
    have hQJ:HasDerivAt (fun v=>Q (U v)) (D (U s)*deriv U s) s :=
      (hasDerivAt_Q (hRange hsU)).comp s (hd hsU).hasDerivAt
    rw [hQJ.deriv]
    have hi:=hInternal (p s) (hBox s hs).1 (residual s)
    have he:coordinateRate (p s)*U s+residual s=deriv U s := by dsimp only [residual];ring
    change |coordinateRate (p s)-lambda-D (U s)*(coordinateRate (p s)*U s+residual s)| ≤_ at hi
    rw [he] at hi
    have hqB:=((hColumns (p s) (hBox s hs).1 (q s) (hBox s hs).2).2.2).1
    have hId:rate s-lambda-D (U s)*deriv U s=
        (coordinateRate (p s)-lambda-D (U s)*deriv U s)+(rate s-coordinateRate (p s)) := by ring
    rw [hId]
    apply ((abs_add_le _ _).trans (add_le_add hi hqB)).trans
    dsimp only [cost]
    nlinarith only [hCi,hCa,abs_nonneg ((p s).1-1),abs_nonneg (p s).2.2,
      abs_nonneg (residual s),abs_nonneg (q s).2.1]
  refine ⟨hResidualI,hCostI,hQAC,?_⟩
  intro a ha b hb
  have hsub:uIcc a b⊆uIcc (0:ℝ) S := by
    simpa only [uIcc_of_le hb.1,uIcc_of_le hS] using Icc_subset_Icc ha.1 hb.2
  have hInt:=intervalIntegral.integral_mono_ae_restrict hb.1
    ((hErrorI.mono_set hsub).norm) ((hCostI.mono_set hsub).const_mul (Ci+Ca))
    (hAE.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc ha.1 hb.2) le_rfl)))
  rw [intervalIntegral.integral_const_mul] at hInt
  have hIdentity:(∫v in a..b,(rate v-lambda)-deriv (fun v=>Q (U v)) v)=
      (∫v in a..b,rate v-lambda)-(Q (U b)-Q (U a)) := by
    rw [intervalIntegral.integral_sub (f:=fun v=>rate v-lambda) (g:=fun v=>deriv (fun w=>Q (U w)) v)
      ((hRateC.sub continuousOn_const).intervalIntegrable_of_Icc hS |>.mono_set hsub)
      (hQAC.intervalIntegrable_deriv.mono_set hsub),(hQAC.mono hsub).integral_deriv_eq_sub]
  rw [←hIdentity]
  exact (intervalIntegral.abs_integral_le_integral_abs hb.1).trans hInt

end EulerLean.Vortex.SourceSectionDelayPath

/-! NEW actual unstable residual supplier. The original264 setup is retained as a literal proof port; only the output extraction changes. No achieved crossing is required. -/

/-! Actual stopped A/U/V bounds on the original quiet and triggered
histories. No attained level, signed estimate or crossing is required. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalReceiverSaddleRows
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic TransportMoment
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open HierarchySourceCurrentWeightedDefectC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology

open ActualReceiverShapeBounds (state)

theorem on_original_history
    {q L B δ rn C ε η T : ℝ} (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hrn : 0 < rn) (hrnmax : rn ≤ 1/16) (hC : 1 ≤ C) (hT : 0 < T) (hEnd : T ≤ 1)
    (degrees : Finset ℕ) (hNumeric : QuietNumericalData q L B ε δ rn η (2*C) degrees)
    {N : ℕ} {hq0 : 1 < q}
    {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet : Parameters q L B N} {u : ℝ → VortexState}
    {eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ)}
    (hQuiet : QuietData q L B δ rn C N eQ pquiet)
    (hTagT : TriggeredHierarchyEulerParameterFamily.TagData pquiet (u 0) eT)
    (hLower : LowerMatchingData q L B N pquiet u eQ eT)
    (ψ : ℝ) (n : Fin (N+1)) (hn : (n:ℕ) < N) :
    let τ := Scales.tau q L n
    let d := Scales.d q L n
    let μ := fun (h : Fin 2) => if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
      else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
    let μ0 := TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t => canonicalVelocity ((eT ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core := SourceSupportRadiusContinuity.rawRadius (μ0 n) F (centers (μ 1 n))
    (∀ t ∈ Icc (0:ℝ) T, ∀ k ≤ N, SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t => Z t+(Scales.R L k:Plane)) t ≤ δ*Scales.R L k) →
    (∀ t ∈ Icc (0:ℝ) T, axes q L n (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) T, core t ≤ d*(rn/2)) →
    (∀ t ∈ Icc (0:ℝ) T, (∑ i : Fin 4, variance (μ 1 n i t)) ≤ 8*C*(Scales.a q L n)^2) →
    let U:=fun s=>unstable q L n (μ 1) (time 0 τ s)
    U 0=pquiet.val n ∧ AbsolutelyContinuousOnInterval U 0 (T/τ) ∧
    ∀s∈Ioo (0:ℝ) (T/τ),
      |deriv U s-coordinateRate (state q L n (μ 1) (time 0 τ s))*U s| ≤
        |HierarchySourceStableBoundC1.stableConstant (2*C)| *Scales.ReferenceBox.width q L n := by
  dsimp only
  let τ := Scales.tau q L n
  let d := Scales.d q L n
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ pquiet).vorticity else (eT ψ).vorticity
  let Ω0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyEulerParameterFamily.initial q L B pquiet
    else TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ
  let X:=fun (h:Fin 2)=>if h=0 then (eQ pquiet).flow else (eT ψ).flow
  let Y:=fun (h:Fin 2)=>if h=0 then (eQ pquiet).inverseFlow else (eT ψ).inverseFlow
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
    else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
  let μ0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L B pquiet
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) ψ
  let Z:=fun h=>TransportedCanonicalReference.reference 1 (Ω h)
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hCvar:0≤2*C:=by linarith only [hC]
  have hL:=hNumeric.1
  have hScale:=hNumeric.2.1
  have hQP:=QuietHierarchyFiniteTagDataC1.properties hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 pquiet
  have hTP:=TriggeredHierarchyFiniteTagDataC1.properties pquiet (u 0) hTagT ψ
  have hAll (h:Fin 2):
      Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h) ∧
      Flow.ExactTransportOn 1 (Ω h) (Ω0 h) (X h) ∧ MemLp (Ω0 h) 1 volume ∧ MemLp (Ω0 h) ⊤ volume ∧
      Ω0 h=HierarchyVelocitySplitting.density q L N strength (μ0 h) ∧
      (∀k:ℕ,∀i:Fin 4,Flow.ExactTransportOn 1 (μ h k i) (μ0 h k i) (X h)) ∧
      (∀k≤N,∀i:Fin 4,MemLp (μ0 h k i) 1 volume ∧ MemLp (μ0 h k i) ⊤ volume ∧
        (∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x) ∧ (∫x:Plane,μ0 h k i x)=1 ∧
        HasCompactSupport (μ0 h k i) ∧ AEStronglyMeasurable (Function.uncurry (μ h k i))
          (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane))) ∧
      ∀k:ℕ,N<k→∀i:Fin 4,μ0 h k i=0 ∧ μ h k i=0:=by
    fin_cases h
    · exact hQP
    · exact hTP
  intro hMacroStop hBoxStop hHalfCore hVariance
  have hFlow (h:Fin 2):Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h):=
    (hAll h).1.restrict hT.le hEnd
  have hTr (h:Fin 2)(k:ℕ)(i:Fin 4):Flow.ExactTransportOn T (μ h k i) (μ0 h k i) (X h):=
    ((hAll h).2.2.2.2.2.1 k i).restrict hEnd
  have hOmegaTr (h:Fin 2):Flow.ExactTransportOn T (Ω h) (Ω0 h) (X h):=(hAll h).2.1.restrict hEnd
  have hMu (h:Fin 2)(k:ℕ)(hk:k≤N)(i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ h k i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict
      ((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.2.2 hEnd
  have hTime (t:ℝ)(ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hEnd⟩
  have hReg (h:Fin 2)(k:Fin (N+1)):=CanonicalQuietStopMonitorsC1.properties zero_lt_one
    (Scales.d_pos q L k) (hAll h).1 (hAll h).2.1 (hAll h).2.2.1 (hAll h).2.2.2.1
    (μ h k) (μ0 h k) ((hAll h).2.2.2.2.2.1 k)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.2) (Scales.R L k:Plane)
  have hMacro (h:Fin 2)(t:ℝ)(ht:t∈Icc (0:ℝ) T)(k:ℕ)(hk:k≤N)(i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z h t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ h k i t x=0:=by
    let j:Fin (N+1):=⟨k,Nat.lt_succ_of_le hk⟩
    apply (((hReg h j).2.2.2.2.2.1 t (hTime t ht) _
      (mul_nonneg hδ.le (Scales.R_pos L k).le)).mp ?_) i
    fin_cases h
    · exact (hQuiet.2.2.2.2.2.2.2.2.2.2 t (hTime t ht) j).2.2.1.le
    · exact hMacroStop t ht k hk
  have hTop (h:Fin 2)(t:ℝ)(ht:t∈Icc (0:ℝ) T)(i:Fin 4):MemLp (μ h n i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hFlow h) (hTr h n i)
      ((hAll h).2.2.2.2.2.2.1 n hn.le i).2.1 t ht).1
  have hProb (t:ℝ)(ht:t∈Icc (0:ℝ) T)(i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport ((hFlow 1).inverse_at t ht)
      (hTr 1 n i t ht) (memLp_one_iff_integrable.mp ((hAll 1).2.2.2.2.2.2.1 n hn.le i).1)
      ((hAll 1).2.2.2.2.2.2.1 n hn.le i).2.2.1
  have hCenters (t:ℝ)(ht:t∈Icc (0:ℝ) T)(i:Fin 4):centers (μ 1 n) i t∈
      Metric.closedBall (Z 1 t+(Scales.R L n:Plane)) (δ*Scales.R L n):=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hFlow 1) (hTr 1 n i)
        ((hAll 1).2.2.2.2.2.2.1 n hn.le i).1 t ht).1
      (hTop 1 t ht i) (hProb t ht i).2.1
      ((hProb t ht i).2.2.trans ((hAll 1).2.2.2.2.2.2.1 n hn.le i).2.2.2.1)
      (mul_nonneg hδ.le (Scales.R_pos L n).le) (hMacro 1 t ht n hn.le i)).2.2
  have hMom (h : Fin 2) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (i : Fin 4) :=
    (hReg h n).2.2.2.2.2.2.2.2.1 t (hTime t ht) i
  obtain ⟨Φ,hΦ⟩ := SourceQuietChartPaths.exists_phase (axes q L n (μ 1)) (Icc (0:ℝ) T) hBoxStop
  let ν := SourceNormalizationExteriorC1.components 0 τ d (μ 1 n)
  let p : ℝ → FullChartSmooth.Parameters := fun s =>
    ((action q L n (μ 1) (time 0 τ s),unstable q L n (μ 1) (time 0 τ s),stable q L n (μ 1) (time 0 τ s)),
      (Φ (time 0 τ s),offset q L n (μ 1) (time 0 τ s)))
  have hNativeTime (s:ℝ)(hs:s∈Icc (0:ℝ) (T/τ)):time 0 τ s∈Icc (0:ℝ) T:=by
    constructor
    · simp only [time,zero_add];exact mul_nonneg hτ.le hs.1
    · simp only [time,zero_add];simpa only [mul_comm] using (le_div_iff₀ hτ).mp hs.2
  have hAt (t:ℝ):time 0 τ (t/τ)=t:=by simp only [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hBounds (s:ℝ)(hs:s∈Icc (0:ℝ) (T/τ)):
      |(p s).1.1-1| ≤1/16 ∧ |(p s).1.2.1| ≤1/16 ∧ |(p s).1.2.2| ≤1/16 ∧ ‖(p s).2.2‖≤1/16:=by
    have hh := hΦ _ (hNativeTime s hs)
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1⟩
  have hChart (s:ℝ)(hs:s∈Icc (0:ℝ) (T/τ)):
      CenteredChart.axesCLM (fun i=>centers ν i s)=FullChartSmooth.inverseTuple (p s) :=
    (hΦ _ (hNativeTime s hs)).2.2.2.2
  have hRadius (t:ℝ)(ht:t∈Icc (0:ℝ) T):∀i,
      ‖centers (μ 1 n) i t-Vortex.centroid (centers (μ 1 n) 0 t) (centers (μ 1 n) 1 t)
        (centers (μ 1 n) 2 t) (centers (μ 1 n) 3 t)‖≤2*d:=by
    have hb := hΦ t ht
    exact (SourceChartPhysicalRadiusC1.bound_at hd (μ 1 n · t) (hTop 1 t ht)
      (fun _=>Z 1 t+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n) (hMacro 1 t ht n hn.le)
      hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2).2
  have hVar (t:ℝ)(ht:t∈Icc (0:ℝ) T):(∑i,variance (μ 1 n i t))≤4*(2*C)*(Scales.a q L n)^2:=by
    simpa only [show 4*(2*C)=8*C by ring] using hVariance t ht
  have hSupp (s:ℝ)(hs:s∈Icc (0:ℝ) (T/τ))(i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers ν i s) rn→ν i s x=0:=by
    let t:=time 0 τ s
    have ht:=hNativeTime s hs
    have hPhysical:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μ 1 n) i t) (d*(rn/2))→μ 1 n i t x=0:=
      (((hReg 1 n).2.2.2.2.1 t (hTime t ht) _ (mul_nonneg hd.le (half_pos hrn).le)).mp (hHalfCore t ht)) i
    have hc:=(SourceCenteredCarrierScalingC1.properties hd (hTop 1 t ht i) (hMacro 1 t ht n hn.le i)).2.2.2.mp hPhysical
    filter_upwards [hc] with x hx hxOut
    exact hx (fun hin=>hxOut (Metric.closedBall_subset_ball (half_lt_self hrn) hin))
  have hDisk (i:Fin 4):μ0 1 n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      ((Scales.R L n:Plane)+d • CenteredGeometry.configuration 1 (pquiet.val n) 0 0 0 i):=by
    change TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) ψ n i=ᵐ[volume] _
    rw [(hLower ψ n hn i).2.1]
    apply Eventually.of_forall
    intro x
    simp only [QuietHierarchyInitialCarrier.initialTag,dif_pos hn.le,QuietHierarchyEulerParameterFamily.centers]
    rfl
  have hUinit:|pquiet.val n| ≤1/16:=by
    have hp:=pquiet.property n
    have hw:=hNumeric.2.2.2.2.2.2.2.2.2.1 n
    exact hp.trans hw.le
  have hRef:=TransportedCanonicalReference.bounds (q:=(3:ℝ))
    (M:=(eLpNorm (Ω0 1) 1 volume).toReal+(eLpNorm (Ω0 1) (ENNReal.ofReal 3) volume).toReal)
    zero_lt_one (by norm_num) (hAll 1).1 (hAll 1).2.1 (hAll 1).2.2.1 (hAll 1).2.2.2.1 le_rfl
  have hInit:Ω0 1=ᵐ[volume]HierarchyVelocitySplitting.density q L N strength (μ0 1):=
    Eventually.of_forall fun x=>congrFun (hAll 1).2.2.2.2.1 x
  have hStable:=HierarchySourceStableBoundC1.bound hT hEnd hq hL hScale hδ hδmax hCvar hrn hrnmax hn.le
    (hNumeric.2.2.2.2.1 n) (hFlow 1) (hOmegaTr 1) (hAll 1).2.2.1 (hAll 1).2.2.2.1
    (μ 1) (μ0 1) (fun k _ i=>hTr 1 k i) hInit
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.2.2.1) (fun k hk i=>hMu 1 k hk i)
    (Z 1) hRef.1.continuous.continuousOn (hMacro 1) hCenters hRadius hVar
    (Scales.R L n:Plane) (pquiet.val n) 0 hUinit hDisk hSupp
    (fun s=>(p s).1.1) (fun s=>(p s).1.2.1) (fun s=>(p s).1.2.2) (fun s=>(p s).2.1) (fun s=>(p s).2.2)
    (fun s hs=>(hBounds s hs).1) (fun s hs=>(hBounds s hs).2.1)
    (fun s hs=>(hBounds s hs).2.2.1) (fun s hs=>(hBounds s hs).2.2.2) hChart
  refine ⟨hStable.1,hStable.2.2.2.1,?_⟩
  intro s hs
  have hh:=hStable.2.2.2.2.2.2.1 s hs
  have hR:|deriv (fun s=>unstable q L n (μ 1) (time 0 τ s)) s-
      coordinateRate (state q L n (μ 1) (time 0 τ s))*unstable q L n (μ 1) (time 0 τ s)| ≤
      HierarchySourceStableBoundC1.stableConstant (2*C)*Scales.ReferenceBox.width q L n := by
    change _+|deriv (fun s=>(p s).1.2.1) s-coordinateRate (p s).1*(p s).1.2.1| +_≤_ at hh
    have hnonA:=abs_nonneg (deriv (fun s=>(p s).1.1) s)
    have hnonV:=abs_nonneg (deriv (fun s=>(p s).1.2.2) s+coordinateRate (p s).1*(p s).1.2.2)
    change |deriv (fun s=>(p s).1.2.1) s-coordinateRate (p s).1*(p s).1.2.1| ≤_
    dsimp only [Scales.ReferenceBox.width,τ] at hh ⊢
    linarith only [hh,hnonA,hnonV]
  exact hR.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
    (add_nonneg (mul_nonneg hτ.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) (sq_nonneg _)))

end EulerLean.Patch.OriginalReceiverSaddleRows
namespace EulerLean.Patch.OriginalReceiverDelayIntegral
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic TransportMoment
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open HierarchySourceCurrentWeightedDefectC1
open ActualReceiverShapeBounds (state)
open scoped ENNReal Topology Interval

/-- The printed delay correction on every genuine original native subinterval.
Only the actual chart, carriers, core and variance stops enter; no desired rate
or residual estimate is an input. H bounds the FULL native age T/tau. -/
theorem exists_constant :  ∃  Ct:ℝ,1 ≤ Ct  ∧ 
     ∀  {q L B δ rn C ε η T H : ℝ},
    3 ≤ q → 0 < δ → δ ≤ 1/64 → 0 < rn → rn ≤ 1/16 → 1 ≤ C → 0 < T → T ≤ 1 → 
     ∀  degrees:Finset ℕ, QuietNumericalData q L B ε δ rn η (2*C) degrees → 
     ∀  {N:ℕ} {hq0:1 < q}
    {eQ: ∀ p:Parameters q L B N,LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet:Parameters q L B N} {u:ℝ → VortexState}
    {eT: ∀ ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ)},
    QuietData q L B δ rn C N eQ pquiet → 
    TriggeredHierarchyEulerParameterFamily.TagData pquiet (u 0) eT → 
    LowerMatchingData q L B N pquiet u eQ eT → 
     ∀ ψ:ℝ, ∀ n:Fin (N+1),(n:ℕ) < N → 
    let τ := Scales.tau q L n
    let d := Scales.d q L n
    let μ := fun(h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
      else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
    let μ0 := TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core := SourceSupportRadiusContinuity.rawRadius (μ0 n) F (centers (μ 1 n))
    ( ∀ t ∈ Icc (0:ℝ) T, ∀ k ≤ N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t ≤ δ*Scales.R L k) → 
    ( ∀ t ∈ Icc (0:ℝ) T,axes q L n (μ 1) t ∈ SourceQuietChartClosure.sourceBox) → 
    ( ∀ t ∈ Icc (0:ℝ) T,core t ≤ d*(rn/2)) → 
    ( ∀ t ∈ Icc (0:ℝ) T,(∑i:Fin 4,variance (μ 1 n i t)) ≤ 8*C*(Scales.a q L n)^2) → 
    ( ∀ t ∈ Icc (0:ℝ) T,|unstable q L n (μ 1) t|  < 1/16) → T/τ ≤ H → 
    let p := fun s=>state q L n (μ 1) (time 0 τ s)
    let qQ := fun s=>state q L n (μ 0) (time 0 τ s)
    let U := fun s=>(p s).2.1
    let rate := fun s=>SourceSaddleRateDifference.effectiveRate (p s) (qQ s)
    let residual := fun s=>deriv U s-coordinateRate (p s)*U s
    let budget := (|HierarchySourceActionIntegralC1.actionConstant (2*C)| *H+
      2*|HierarchySourceStableBoundC1.stableConstant (2*C)| +|B|)*Scales.ReferenceBox.width q L n
    U 0=pquiet.val n  ∧  AbsolutelyContinuousOnInterval U 0 (T/τ)  ∧ 
    IntervalIntegrable residual volume 0 (T/τ)  ∧ 
    ContinuousOn rate (Icc (0:ℝ) (T/τ))  ∧  IntervalIntegrable rate volume 0 (T/τ)  ∧ 
    AbsolutelyContinuousOnInterval (fun s=>SourceSectionDelayPrimitive.Q (U s)) 0 (T/τ)  ∧ 
     ∀ a ∈ Icc (0:ℝ) (T/τ), ∀ b ∈ Icc a (T/τ),
      |(∫s in a..b,rate s-lambda)-
        (SourceSectionDelayPrimitive.Q (U b)-SourceSectionDelayPrimitive.Q (U a))|  ≤ Ct*budget*(b-a)  :=  by
  obtain ⟨Ct,hCt,hDelay⟩ := SourceSectionDelayPath.exists_bound
  refine ⟨Ct,hCt,?_⟩
  intro q L B δ rn C ε η T H hq hδ hδmax hrn hrnmax hC hT hEnd degrees hNumeric
    N hq0 eQ pquiet u eT hQuiet hTagT hLower ψ n hn
  dsimp only
  intro hMacro hBox hCore hVar hOpen hH
  let τ := Scales.tau q L n
  let μ := fun(h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
    else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
  let p := fun s=>state q L n (μ 1) (time 0 τ s)
  let qQ := fun s=>state q L n (μ 0) (time 0 τ s)
  let U := fun s=>(p s).2.1
  let rate := fun s=>SourceSaddleRateDifference.effectiveRate (p s) (qQ s)
  let residual := fun s=>deriv U s-coordinateRate (p s)*U s
  let cost := fun s=>|(p s).1-1| +|(p s).2.2| +|residual s| +|(qQ s).2.1|
  let budget := (|HierarchySourceActionIntegralC1.actionConstant (2*C)| *H+
    2*|HierarchySourceStableBoundC1.stableConstant (2*C)| +|B|)*Scales.ReferenceBox.width q L n
  have hτ:0 < τ := Scales.tau_pos q L n
  have hS:0 ≤ T/τ := div_nonneg hT.le hτ.le
  have hTime(s:ℝ)(hs:s ∈ Icc (0:ℝ) (T/τ)):time 0 τ s ∈ Icc (0:ℝ) T := by
    constructor
    · exact add_nonneg le_rfl (mul_nonneg hτ.le hs.1)
    · change 0+τ*s ≤ T
      simpa only [zero_add,mul_comm] using (le_div_iff₀ hτ).mp hs.2
  have hEndNative:0+τ*(T/τ) ≤ T := by rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hStates := OriginalReceiverStoppedCharts.on_event (te := 0) (S := T/τ)
    hq hδ hδmax hrn hrnmax hC hT hEnd degrees hNumeric hQuiet hTagT hLower ψ n hn
    le_rfl hS hEndNative hMacro hBox hCore hVar
  have hAbs := OriginalAbsoluteReceiverShape.on_original_history hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacro hBox hCore hVar
  obtain ⟨hU0,hUAC,hResidual⟩ := OriginalReceiverSaddleRows.on_original_history hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacro hBox hCore hVar
  have hp:ContinuousOn p (Icc (0:ℝ) (T/τ))  :=  (hStates.1 1).1
  have hqQ:ContinuousOn qQ (Icc (0:ℝ) (T/τ))  :=  (hStates.1 0).1
  have hBoxes: ∀ s ∈ Icc (0:ℝ) (T/τ),p s ∈ smallSaddleBox  ∧  qQ s ∈ smallSaddleBox  := 
    fun s hs=>⟨(hStates.1 1).2 hs,(hStates.1 0).2 hs⟩
  have hOpened: ∀ s ∈ Icc (0:ℝ) (T/τ),|(p s).2.1|  < 1/16  := fun s hs=>hOpen _ (hTime s hs)
  have hIntegrated := hDelay hS p qQ hp hqQ hBoxes hOpened hUAC
  have hRateC:ContinuousOn rate (Icc (0:ℝ) (T/τ))  :=  by
    simpa only [rate,Function.uncurry] using!
      SourceSaddleRateDifference.continuousOn_effectiveRate.comp (hp.prodMk hqQ) hBoxes
  have hw:0 ≤ Scales.ReferenceBox.width q L n := add_nonneg
    (mul_nonneg hτ.le (Real.rpow_nonneg (Scales.h_pos L).le _)) (sq_nonneg _)
  have hCostBound: ∀ᵐs∂(volume:Measure ℝ).restrict (Icc 0 (T/τ)),cost s ≤ budget  := by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsC := Ioo_subset_Icc_self hs
    have hBounds := hAbs.1.2.2 _ (hTime s hsC)
    have hAge:time 0 τ s/τ=s := by simp only [time,zero_add,mul_div_cancel_left₀ _ hτ.ne']
    rw [hAge] at hBounds
    have hA := hBounds.1.trans (mul_le_mul_of_nonneg_left (hs.2.le.trans hH)
      (mul_nonneg (abs_nonneg _) hw))
    have hR := hResidual s hs
    dsimp only [cost,budget,p,qQ,residual,U,state] at *
    linarith only [hA,hBounds.2.1,hBounds.2.2.1,hR]
  refine ⟨hU0,hUAC,hIntegrated.1,hRateC,hRateC.intervalIntegrable_of_Icc hS,hIntegrated.2.2.1,?_⟩
  intro a ha b hb
  have hsub:uIcc a b⊆uIcc (0:ℝ) (T/τ) := by
    simpa only [uIcc_of_le hb.1,uIcc_of_le hS] using Icc_subset_Icc ha.1 hb.2
  have hInt := intervalIntegral.integral_mono_ae_restrict hb.1
    (hIntegrated.2.1.mono_set hsub) (intervalIntegrable_const (c := budget))
    (hCostBound.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc ha.1 hb.2) le_rfl)))
  change |(∫s in a..b,rate s-lambda)-
    (SourceSectionDelayPrimitive.Q (U b)-SourceSectionDelayPrimitive.Q (U a))| ≤ Ct*budget*(b-a)
  calc
    _ ≤ Ct*(∫s in a..b,cost s) := hIntegrated.2.2.2 a ha b hb
    _ ≤ Ct*(∫s in a..b,budget) := mul_le_mul_of_nonneg_left hInt (zero_le_one.trans hCt)
    _ = Ct*budget*(b-a) := by rw [intervalIntegral.integral_const,smul_eq_mul];ring


private theorem width_horizon_small {q tol : ℝ} (hq : 3 ≤ q) (htol : 0 < tol)
    (CA CV Csched : ℝ) : ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ∀ tin S : ℝ,
      0 ≤ tin → 0 ≤ S → tin/Scales.tau q L n+S ≤ Csched*(1+Scales.ell q L n) →
      ∀ s ∈ Icc (0:ℝ) S,
        (|CV| +|CA| *(tin/Scales.tau q L n+S))*Scales.ReferenceBox.width q L n*s ≤ tol := by
  let C := 1+|CV| +|CA|
  let M := 1+|Csched|
  have hC : 0 < C := by dsimp only [C]; positivity
  have hM : 1 ≤ M := le_add_of_nonneg_right (abs_nonneg _)
  have hK : 0 < C*M^2 := mul_pos hC (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hM))
  filter_upwards [Scales.ReceiverComparisonMargins.comparison hq (div_pos htol hK) 2,
    eventually_ge_atTop (Real.log 8)] with L hSmall hL
  intro n tin S htin hS hClock s hs
  let E := 1+Scales.ell q L n
  let H := tin/Scales.tau q L n+S
  let w := Scales.ReferenceBox.width q L n
  have hE : 1 ≤ E := by dsimp only [E]; linarith only [Scales.ell_nonneg hq hL n]
  have hw : 0 ≤ w := add_nonneg (mul_nonneg (Scales.tau_pos q L n).le
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) (sq_nonneg _)
  have hH : 0 ≤ H := add_nonneg (div_nonneg htin (Scales.tau_pos q L n).le) hS
  have hHE : H ≤ M*E := hClock.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self Csched).trans (by dsimp only [M]; linarith only [abs_nonneg Csched])) (zero_lt_one.trans_le hE).le)
  have hsH : s ≤ H := hs.2.trans (le_add_of_nonneg_left (div_nonneg htin (Scales.tau_pos q L n).le))
  have hME : 1 ≤ M*E := one_le_mul_of_one_le_of_one_le hM hE
  have hColumn : |CV| +|CA| *H ≤ C*(M*E) := by
    have hv := mul_le_mul_of_nonneg_left hME (abs_nonneg CV)
    have ha := mul_le_mul_of_nonneg_left hHE (abs_nonneg CA)
    dsimp only [C]
    nlinarith only [hv,ha,mul_nonneg (lt_of_lt_of_le zero_lt_one hM).le (lt_of_lt_of_le zero_lt_one hE).le]
  have hBound : (|CV| +|CA| *H)*w*s ≤ C*M^2*(E^2*w) := by
    calc
      _ ≤ (C*(M*E))*w*(M*E) := mul_le_mul
        (mul_le_mul_of_nonneg_right hColumn hw) (hsH.trans hHE) hs.1
        (mul_nonneg (mul_nonneg hC.le (zero_le_one.trans hME)) hw)
      _ = _ := by ring
  have hWidth : w ≤ w+(Scales.positionRatio q L n)^2+
      (Scales.eta q L n)^2/Scales.epsilon q L n := by
    have he := Scales.epsilon_pos (Scales.L_pos_of_log_eight_le hL) q n
    linarith only [sq_nonneg (Scales.positionRatio q L n),div_nonneg (sq_nonneg (Scales.eta q L n)) he.le]
  have hPaid : E^2*w ≤ tol/(C*M^2) :=
    (mul_le_mul_of_nonneg_left hWidth (sq_nonneg E)).trans (hSmall n)
  exact hBound.trans ((mul_le_mul_of_nonneg_left hPaid hK.le).trans_eq (mul_div_cancel₀ tol hK.ne'))

private theorem budget_eventually_small {q tol Ct:ℝ} (hq:3 ≤ q) (htol:0 < tol)
    (hCt:0 < Ct) (CA CV B Csched:ℝ) :  ∀ᶠ L:ℝ in atTop, ∀ n:ℕ, ∀ H:ℝ,
    0 ≤ H → H ≤ Csched*(1+Scales.ell q L n) →  ∀ a b:ℝ,0 ≤ a → a ≤ b → b ≤ H → 
    Ct*((|CA| *H+2*|CV| +|B|)*Scales.ReferenceBox.width q L n)*(b-a) ≤ tol  :=  by
  filter_upwards [width_horizon_small hq (div_pos htol hCt) CA (2*|CV| +|B|) Csched] with L hPay
  intro n H hH hCap a b ha hab hb
  have hCap':0/Scales.tau q L n+H ≤ Csched*(1+Scales.ell q L n) := by simpa only [zero_div,zero_add] using hCap
  have h := hPay n 0 H le_rfl hH hCap' (b-a) ⟨sub_nonneg.mpr hab,(sub_le_self b ha).trans hb⟩
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*|CV| +|B|)] at h
  have hh := mul_le_mul_of_nonneg_left h hCt.le
  rw [mul_div_cancel₀ tol hCt.ne'] at hh
  calc
    _ = Ct*((2*|CV| +|B| +|CA| *(0/Scales.tau q L n+H))*Scales.ReferenceBox.width q L n*(b-a)) := by
      rw [zero_div,zero_add];ring
    _ ≤ tol := hh


/-- Uniform actual corrected-rate error with one scale preceding every
cutoff and all original stopped histories. No rate/error certificate enters. -/
theorem uniformly_small {q B δ rn C ε η Csched tol:ℝ}
    (hq:3 ≤ q) (hδ:0 < δ) (hδmax:δ ≤ 1/64) (hrn:0 < rn) (hrnmax:rn ≤ 1/16)
    (hC:1 ≤ C) (htol:0 < tol) :  ∀ᶠ L:ℝ in atTop, ∀  {T H:ℝ},0 < T → T ≤ 1 → 
    ∀  degrees:Finset ℕ, QuietNumericalData q L B ε δ rn η (2*C) degrees → 
     ∀  {N:ℕ} {hq0:1 < q}
    {eQ: ∀ p:Parameters q L B N,LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet:Parameters q L B N} {u:ℝ → VortexState}
    {eT: ∀ ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ)},
    QuietData q L B δ rn C N eQ pquiet → 
    TriggeredHierarchyEulerParameterFamily.TagData pquiet (u 0) eT → 
    LowerMatchingData q L B N pquiet u eQ eT → 
     ∀ ψ:ℝ, ∀ n:Fin (N+1),(n:ℕ) < N → 
    let τ := Scales.tau q L n
    let d := Scales.d q L n
    let μ := fun(h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
      else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
    let μ0 := TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core := SourceSupportRadiusContinuity.rawRadius (μ0 n) F (centers (μ 1 n))
    ( ∀ t ∈ Icc (0:ℝ) T, ∀ k ≤ N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t ≤ δ*Scales.R L k) → 
    ( ∀ t ∈ Icc (0:ℝ) T,axes q L n (μ 1) t ∈ SourceQuietChartClosure.sourceBox) → 
    ( ∀ t ∈ Icc (0:ℝ) T,core t ≤ d*(rn/2)) → 
    ( ∀ t ∈ Icc (0:ℝ) T,(∑i:Fin 4,variance (μ 1 n i t)) ≤ 8*C*(Scales.a q L n)^2) → 
    ( ∀ t ∈ Icc (0:ℝ) T,|unstable q L n (μ 1) t|  < 1/16) → T/τ ≤ H → H ≤ Csched*(1+Scales.ell q L n) → 
    let p := fun s=>state q L n (μ 1) (time 0 τ s)
    let qQ := fun s=>state q L n (μ 0) (time 0 τ s)
    let U := fun s=>(p s).2.1
    let rate := fun s=>SourceSaddleRateDifference.effectiveRate (p s) (qQ s)
    let residual := fun s=>deriv U s-coordinateRate (p s)*U s
    U 0=pquiet.val n  ∧  AbsolutelyContinuousOnInterval U 0 (T/τ)  ∧ 
    IntervalIntegrable residual volume 0 (T/τ)  ∧ 
    ContinuousOn rate (Icc (0:ℝ) (T/τ))  ∧  IntervalIntegrable rate volume 0 (T/τ)  ∧ 
    AbsolutelyContinuousOnInterval (fun s=>SourceSectionDelayPrimitive.Q (U s)) 0 (T/τ)  ∧ 
     ∀ a ∈ Icc (0:ℝ) (T/τ), ∀ b ∈ Icc a (T/τ),
      |(∫s in a..b,rate s-lambda)-
        (SourceSectionDelayPrimitive.Q (U b)-SourceSectionDelayPrimitive.Q (U a))|  ≤ tol := by
  obtain ⟨Ct,hCt,hActual⟩:=exists_constant
  have hCt0:0<Ct:=zero_lt_one.trans_le hCt
  filter_upwards [budget_eventually_small hq htol hCt0
    (HierarchySourceActionIntegralC1.actionConstant (2*C))
    (HierarchySourceStableBoundC1.stableConstant (2*C)) B Csched] with L hPay
  intro T H hT hEnd degrees hNumeric N hq0 eQ pquiet u eT hQuiet hTagT hLower ψ n hn
  dsimp only
  intro hMacro hBox hCore hVar hOpen hH hSchedule
  obtain ⟨h0,hAC,hRI,hRC,hRateI,hQAC,hError⟩:=hActual hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacro hBox hCore hVar hOpen hH
  refine ⟨h0,hAC,hRI,hRC,hRateI,hQAC,?_⟩
  intro a ha b hb
  have hH0:0≤H:=(div_nonneg hT.le (Scales.tau_pos q L n).le).trans hH
  exact (hError a ha b hb).trans (hPay n H hH0 hSchedule a b ha.1 hb.1 (hb.2.trans hH))

end EulerLean.Patch.OriginalReceiverDelayIntegral

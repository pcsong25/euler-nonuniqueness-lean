import EulerLean.Patch.SelectedFinePhaseSameCapC1
import EulerLean.Patch.SelectedQuietPhaseDriftC1
import EulerLean.Patch.HierarchySourceStableBoundC1
import EulerLean.Vortex.SourceEntryMatching

/-! Actual stopped A/U/V bounds on the original quiet and triggered
histories. No attained level, signed estimate or crossing is required. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualReceiverShapeBounds
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic TransportMoment
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open HierarchySourceCurrentWeightedDefectC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology

def state (q L : ℝ) (n : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (t : ℝ) : ℝ×ℝ×ℝ :=
  (action q L n μ t,unstable q L n μ t,stable q L n μ t)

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
    (∀ h : Fin 2, ContinuousOn (state q L n (μ h)) (Icc (0:ℝ) T)) ∧
    (∀ tin S : ℝ, 0 ≤ tin → 0 ≤ S → tin+τ*S ≤ T → ∀ h : Fin 2,
      ContinuousOn (fun s => state q L n (μ h) (time tin τ s)) (Icc (0:ℝ) S)) ∧
    ∀ t ∈ Icc (0:ℝ) T,
      |action q L n (μ 1) t-1| ≤ |HierarchySourceActionIntegralC1.actionConstant (2*C)| *Scales.ReferenceBox.width q L n*(t/τ) ∧
      |stable q L n (μ 1) t| ≤ |HierarchySourceStableBoundC1.stableConstant (2*C)| *Scales.ReferenceBox.width q L n ∧
      |unstable q L n (μ 0) t| ≤ |B| *Scales.ReferenceBox.width q L n := by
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
      |(p s).1.1-1|≤1/16 ∧ |(p s).1.2.1|≤1/16 ∧ |(p s).1.2.2|≤1/16 ∧ ‖(p s).2.2‖≤1/16:=by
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
  have hUinit:|pquiet.val n|≤1/16:=by
    have hp:=pquiet.property n
    have hw:=hNumeric.2.2.2.2.2.2.2.2.2.1 n
    exact hp.trans hw.le
  have hRef:=TransportedCanonicalReference.bounds (q:=(3:ℝ))
    (M:=(eLpNorm (Ω0 1) 1 volume).toReal+(eLpNorm (Ω0 1) (ENNReal.ofReal 3) volume).toReal)
    zero_lt_one (by norm_num) (hAll 1).1 (hAll 1).2.1 (hAll 1).2.2.1 (hAll 1).2.2.2.1 le_rfl
  have hInit:Ω0 1=ᵐ[volume]HierarchyVelocitySplitting.density q L N strength (μ0 1):=
    Eventually.of_forall fun x=>congrFun (hAll 1).2.2.2.2.1 x
  have hAction:=HierarchySourceActionIntegralC1.bound hT hEnd hq hL hScale hδ hδmax hCvar hrn hrnmax hn.le
    (hNumeric.2.2.2.2.1 n) (hFlow 1) (hOmegaTr 1) (hAll 1).2.2.1 (hAll 1).2.2.2.1
    (μ 1) (μ0 1) (fun k _ i=>hTr 1 k i) hInit
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.2.2.1) (fun k hk i=>hMu 1 k hk i)
    (Z 1) hRef.1.continuous.continuousOn (hMacro 1) hCenters hRadius hVar
    (Scales.R L n:Plane) (pquiet.val n) 0 0 hDisk hSupp
    (fun s hs=>⟨_,_,_,_,_,(hBounds s hs).1,(hBounds s hs).2.1,(hBounds s hs).2.2.1,(hBounds s hs).2.2.2,hChart s hs⟩)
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
  have hState (h : Fin 2) : ContinuousOn (state q L n (μ h)) (Icc (0:ℝ) T) := by
    have hy := (hReg h n).2.2.2.2.2.2.2.2.2.1
    have hAxes := (CenteredChart.axesCLM.continuous.comp_continuousOn hy).mono (Icc_subset_Icc le_rfl hEnd)
    have ha := (hAxes.fst.fst.norm.pow 2).sub (hAxes.fst.snd.norm.pow 2)
    have hu := ContinuousUnstableObservable.continuous_value.comp_continuousOn hAxes.fst
    have hv := ContinuousUnstableObservable.continuous_value.comp_continuousOn (hAxes.fst.fst.prodMk hAxes.fst.snd.neg)
    change ContinuousOn (fun t =>
      (Intrinsic.A (axes q L n (μ h) t).1.1 (axes q L n (μ h) t).1.2,
        ContinuousUnstableObservable.value (axes q L n (μ h) t).1,
        CanonicalQuietStopMonitorsC1.stableValue (axes q L n (μ h) t).1)) (Icc (0:ℝ) T)
    simp_rw [Intrinsic.A,Complex.normSq_eq_norm_sq]
    exact ha.prodMk (hu.prodMk hv)
  refine ⟨hState,?_,?_⟩
  · intro tin S htin hS hStop h
    have hc : Continuous (time tin τ) := by unfold time; fun_prop
    exact (hState h).comp hc.continuousOn (fun s hs =>
      ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hStop⟩)
  · intro t ht
    let w := Scales.ReferenceBox.width q L n
    have hw : 0 ≤ w := add_nonneg (mul_nonneg hτ.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) (sq_nonneg _)
    have hActionEq : action q L n (μ 1) t=SourceActionRotationC0.action d (μ 1 n) t := by
      have hhalf (a b:Plane):(d⁻¹ •a-d⁻¹ •b)/(2:Plane)=(2*d)⁻¹ •(a-b):=by
        simp only [Complex.real_smul,div_eq_mul_inv];push_cast;simp only [mul_inv_rev];ring
      change Intrinsic.A ((center (density d 1 (μ 1 n 0 t))-center (density d 1 (μ 1 n 1 t)))/(2:Plane))
        ((center (density d 1 (μ 1 n 2 t))-center (density d 1 (μ 1 n 3 t)))/(2:Plane))=_
      simp_rw [show ∀i,center (density d 1 (μ 1 n i t))=d⁻¹ •center (μ 1 n i t) from fun i=>(hMom 1 t ht i).2.2]
      exact congrArg₂ Intrinsic.A (hhalf _ _) (hhalf _ _)
    have hA : |action q L n (μ 1) t-1| ≤ |HierarchySourceActionIntegralC1.actionConstant (2*C)| *w*(t/τ) := by
      rw [hActionEq]
      have hh := ((hAction.2.2.2.2 t ht).2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _)
          (add_nonneg (Real.rpow_pos_of_pos (Scales.h_pos L) _).le (div_nonneg (sq_nonneg _) hτ.le))) ht.1)
      apply hh.trans_eq
      dsimp only [w,Scales.ReferenceBox.width,τ]
      field_simp [(Scales.tau_pos q L n).ne']
    have hs : t/τ ∈ Icc (0:ℝ) (T/τ) := ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
    have hV : |stable q L n (μ 1) t| ≤ |HierarchySourceStableBoundC1.stableConstant (2*C)| *w := by
      have hv := hStable.2.2.2.2.2.2.2.1 (t/τ) hs
      dsimp only [p] at hv
      rw [hAt] at hv
      exact hv.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hw)
    have hQuietU : |unstable q L n (μ 0) t| ≤ |B| *w := by
      have hm : normalizedCenters eQ pquiet t n=(fun i=>center (density d 1 (μ 0 n i t))) := by
        funext i
        change normalizedCenters eQ pquiet t n i = center (density (Scales.d q L n) 1 (μ 0 n i t))
        rw [show center (density (Scales.d q L n) 1 (μ 0 n i t))=(Scales.d q L n)⁻¹ • center (μ 0 n i t) from (hMom 0 t ht i).2.2]
        simp only [normalizedCenters,radii,CorrectedEnergyStatic.center,μ,ite_true,
          QuietHierarchyInitialCarrier.tag,dif_pos hn.le]
      have hh := hQuiet.2.2.2.2.2.2.2.2.2.1 t (hTime t ht) n
      change |ContinuousUnstableObservable.value (CenteredChart.axesCLM (normalizedCenters eQ pquiet t n)).1| ≤ _ at hh
      rw [hm] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hw)
    exact ⟨hA,hV,hQuietU⟩

end EulerLean.Patch.ActualReceiverShapeBounds

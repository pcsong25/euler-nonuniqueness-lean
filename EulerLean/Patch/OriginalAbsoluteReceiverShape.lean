import EulerLean.Patch.ActualReceiverShapeBounds
import EulerLean.Patch.SelectedFinePhaseSameCapC1
import EulerLean.Patch.SelectedQuietPhaseDriftC1
import EulerLean.Patch.HierarchySourceStableBoundC1
import EulerLean.Vortex.SourceEntryMatching
import EulerLean.Patch.SelectedTriggeredLevelErrorSmallC1
import EulerLean.Scales.ReceiverComparisonMargins

/-! Absolute shape in Lemma 5.7 on the SAME original stopped histories.
Action is measured from 1. The actual physical midpoint, closed native
integrals and one uniform scale are retained. A crossing appears only
in the endpoint corollary; no crossing or raw phase convergence is proved. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalAbsoluteReceiverShape
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic TransportMoment
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open HierarchySourceCurrentWeightedDefectC1
open ReceiverShootingPhaseInterval (cw CW)
open ActualReceiverShapeBounds (state)
open scoped ENNReal Topology

private theorem absolute_on_original_history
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
      |unstable q L n (μ 0) t| ≤ |B| *Scales.ReferenceBox.width q L n ∧
      ‖offset q L n (μ 1) t‖ ≤ |HierarchySourceMidpointScaleC1.offsetConstant (2*C)| *
        Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q) := by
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
  have hShape := ActualReceiverShapeBounds.on_original_history hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacroStop hBoxStop hHalfCore hVariance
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
  have hRadius (t:ℝ)(ht:t∈Icc (0:ℝ) T):∀i,
      ‖centers (μ 1 n) i t-Vortex.centroid (centers (μ 1 n) 0 t) (centers (μ 1 n) 1 t)
        (centers (μ 1 n) 2 t) (centers (μ 1 n) 3 t)‖≤2*d:=by
    have hb := hΦ t ht
    exact (SourceChartPhysicalRadiusC1.bound_at hd (μ 1 n · t) (hTop 1 t ht)
      (fun _=>Z 1 t+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n) (hMacro 1 t ht n hn.le)
      hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2).2
  have hVar (t:ℝ)(ht:t∈Icc (0:ℝ) T):(∑i,variance (μ 1 n i t))≤4*(2*C)*(Scales.a q L n)^2:=by
    simpa only [show 4*(2*C)=8*C by ring] using hVariance t ht
  have hDisk (i:Fin 4):μ0 1 n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      ((Scales.R L n:Plane)+d • CenteredGeometry.configuration 1 (pquiet.val n) 0 0 0 i):=by
    change TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) ψ n i=ᵐ[volume] _
    rw [(hLower ψ n hn i).2.1]
    apply Eventually.of_forall
    intro x
    simp only [QuietHierarchyInitialCarrier.initialTag,dif_pos hn.le,QuietHierarchyEulerParameterFamily.centers]
    rfl
  have hInit:Ω0 1=ᵐ[volume]HierarchyVelocitySplitting.density q L N strength (μ0 1):=
    Eventually.of_forall fun x=>congrFun (hAll 1).2.2.2.2.1 x
  have hMid:=HierarchySourceMidpointScaleC1.bound hT hEnd hq hL hScale hδ hδmax hCvar hn.le
    (hFlow 1) (hOmegaTr 1) (hAll 1).2.2.1 (hAll 1).2.2.2.1
    (μ 1) (μ0 1) (fun k _ i=>hTr 1 k i) hInit
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.2.1)
    (fun i=>((hAll 1).2.2.2.2.2.2.1 n hn.le i).2.2.2.2.1) (hMu 1 n hn.le)
    (Z 1) (hMacro 1) hCenters hRadius hVar (Scales.R L n:Plane) 1 (pquiet.val n) 0 0 hDisk
  refine ⟨hShape.1,hShape.2.1,?_⟩
  intro t ht
  refine ⟨(hShape.2.2 t ht).1,(hShape.2.2 t ht).2.1,(hShape.2.2 t ht).2.2,?_⟩
  have hXiEq:offset q L n (μ 1) t=d⁻¹ •HierarchySourceMidpointDynamicsC1.midpoint (μ 1 n) t:=by
    change midpointOffset (center (density d 1 (μ 1 n 0 t))) (center (density d 1 (μ 1 n 1 t)))
      (center (density d 1 (μ 1 n 2 t))) (center (density d 1 (μ 1 n 3 t)))=_
    simp_rw [show ∀i,center (density d 1 (μ 1 n i t))=d⁻¹ •center (μ 1 n i t) from fun i=>(hMom 1 t ht i).2.2]
    rw [HierarchySourceMidpointDynamicsC1.midpoint_eq_offset]
    simp only [midpointOffset,Complex.real_smul,ClusterCorrectedTransport.centers,
      CorrectedEnergyStatic.center]
    push_cast
    ring
  have hXi:‖offset q L n (μ 1) t‖≤|HierarchySourceMidpointScaleC1.offsetConstant (2*C)| *
      Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q):=by
    rw [hXiEq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    have hx:=(hMid t ht).2.1
    have he:d⁻¹ *‖HierarchySourceMidpointDynamicsC1.midpoint (μ 1 n) t‖=
        ‖HierarchySourceMidpointDynamicsC1.midpoint (μ 1 n) t‖/d:=by rw [div_eq_mul_inv,mul_comm]
    rw [he]
    exact hx.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
      (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le)
  exact hXi


private theorem absolute_integral
    {A V : ℝ → ℝ} {S w CA CV H : ℝ} (hS : 0 ≤ S)
    (hA : ContinuousOn A (Icc (0:ℝ) S)) (hV : ContinuousOn V (Icc (0:ℝ) S))
    (hPoint : ∀ s ∈ Icc (0:ℝ) S, |A s-1| ≤ CA*w*H ∧ |V s| ≤ CV*w) :
    IntervalIntegrable (fun s => |V s|+|A s-1|) volume 0 S ∧
    ∀ s ∈ Icc (0:ℝ) S, (∫ v in 0..s, |V v|+|A v-1|) ≤ (CV+CA*H)*w*s := by
  have hCont : ContinuousOn (fun s => |V s|+|A s-1|) (Icc (0:ℝ) S) :=
    hV.abs.add ((hA.sub continuousOn_const).abs)
  refine ⟨hCont.intervalIntegrable_of_Icc hS,?_⟩
  intro s hs
  have hi : IntervalIntegrable (fun v => |V v|+|A v-1|) volume 0 s :=
    (hCont.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
  have hm := intervalIntegral.integral_mono_on hs.1 hi (intervalIntegrable_const (c:=(CV+CA*H)*w))
    (fun v hv => by
      have hp := hPoint v ⟨hv.1,hv.2.trans hs.2⟩
      nlinarith only [hp.1,hp.2])
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using hm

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
    ((∀ h : Fin 2, ContinuousOn (state q L n (μ h)) (Icc (0:ℝ) T)) ∧
    (∀ tin S : ℝ, 0 ≤ tin → 0 ≤ S → tin+τ*S ≤ T → ∀ h : Fin 2,
      ContinuousOn (fun s => state q L n (μ h) (time tin τ s)) (Icc (0:ℝ) S)) ∧
    ∀ t ∈ Icc (0:ℝ) T,
      |action q L n (μ 1) t-1| ≤ |HierarchySourceActionIntegralC1.actionConstant (2*C)| *Scales.ReferenceBox.width q L n*(t/τ) ∧
      |stable q L n (μ 1) t| ≤ |HierarchySourceStableBoundC1.stableConstant (2*C)| *Scales.ReferenceBox.width q L n ∧
      |unstable q L n (μ 0) t| ≤ |B| *Scales.ReferenceBox.width q L n ∧
      ‖offset q L n (μ 1) t‖ ≤ |HierarchySourceMidpointScaleC1.offsetConstant (2*C)| *
        Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q)) ∧
    (∀ tin S : ℝ, 0 ≤ tin → 0 ≤ S → tin+τ*S ≤ T →
      IntervalIntegrable (fun s => |stable q L n (μ 1) (time tin τ s)|+
        |action q L n (μ 1) (time tin τ s)-1|) volume 0 S ∧
      ∀ s ∈ Icc (0:ℝ) S,
        (∫ v in 0..s, |stable q L n (μ 1) (time tin τ v)|+
          |action q L n (μ 1) (time tin τ v)-1|) ≤
          (|HierarchySourceStableBoundC1.stableConstant (2*C)|+
            |HierarchySourceActionIntegralC1.actionConstant (2*C)| *(tin/τ+S))*
              Scales.ReferenceBox.width q L n*s) ∧
    ∀ t ∈ Icc (0:ℝ) T, ∀ hStar : ℝ,
      unstable q L n (μ 1) t-unstable q L n (μ 0) t=hStar →
      max (max |action q L n (μ 1) t-1|
        (max |unstable q L n (μ 1) t-hStar| |stable q L n (μ 1) t|))
        ‖offset q L n (μ 1) t‖ ≤
          SelectedTriggeredLevelErrorSmallHelper.stateError q L B
            (HierarchySourceActionIntegralC1.actionConstant (2*C))
            (HierarchySourceStableBoundC1.stableConstant (2*C))
            (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n t := by
  dsimp only
  intro hMacro hBox hCore hVar
  have hAbs := absolute_on_original_history hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacro hBox hCore hVar
  let μ := fun (h : Fin 2) => if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
    else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
  let τ := Scales.tau q L n
  let w := Scales.ReferenceBox.width q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hw : 0 ≤ w := add_nonneg (mul_nonneg (Scales.tau_pos q L n).le
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) (sq_nonneg _)
  refine ⟨hAbs,?_,?_⟩
  · intro tin S htin hS hTS
    have hCont := hAbs.2.1 tin S htin hS hTS 1
    apply absolute_integral hS hCont.fst hCont.snd.snd
    intro s hs
    have ht : time tin τ s ∈ Icc (0:ℝ) T := by
      dsimp only [time]
      constructor
      · exact add_nonneg htin (mul_nonneg hτ.le hs.1)
      · exact (add_le_add_right (mul_le_mul_of_nonneg_left hs.2 hτ.le) tin).trans hTS
    have hp := hAbs.2.2 (time tin τ s) ht
    have hAge : time tin τ s/τ ≤ tin/τ+S := by
      dsimp only [time]
      rw [add_div,mul_div_cancel_left₀ _ hτ.ne']
      exact add_le_add_right hs.2 _
    exact ⟨hp.1.trans (mul_le_mul_of_nonneg_left hAge (mul_nonneg (abs_nonneg _) hw)),hp.2.1⟩
  · intro t ht hStar hCross
    have hp := hAbs.2.2 t ht
    have hU : |unstable q L n (μ 1) t-hStar| ≤ |B| *w := by
      have he : unstable q L n (μ 1) t-hStar=unstable q L n (μ 0) t := by linarith only [hCross]
      rw [he]
      exact hp.2.2.1
    have hA : |action q L n (μ 1) t-1| ≤
        |HierarchySourceActionIntegralC1.actionConstant (2*C)| *
          (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*t := by
      apply hp.1.trans_eq
      dsimp only [w,Scales.ReferenceBox.width,τ]
      field_simp [(Scales.tau_pos q L n).ne']
    dsimp only [SelectedTriggeredLevelErrorSmallHelper.stateError]
    exact max_le (max_le (hA.trans (le_max_left _ _))
      (max_le (hU.trans ((le_max_left _ _).trans (le_max_right _ _)))
        (hp.2.1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
      (hp.2.2.2.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))


/-- The complete original-age action/stable integral allowance is small
on every scheduled native prefix, uniformly in the index. -/
private theorem integral_eventually_small {q tol : ℝ} (hq : 3 ≤ q) (htol : 0 < tol)
    (CA CV Csched : ℝ) : ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ∀ tin S : ℝ,
      0 ≤ tin → 0 ≤ S → tin/Scales.tau q L n+S ≤ Csched*(1+Scales.ell q L n) →
      ∀ s ∈ Icc (0:ℝ) S,
        (|CV|+|CA| *(tin/Scales.tau q L n+S))*Scales.ReferenceBox.width q L n*s ≤ tol := by
  let C := 1+|CV|+|CA|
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
  have hColumn : |CV|+|CA| *H ≤ C*(M*E) := by
    have hv := mul_le_mul_of_nonneg_left hME (abs_nonneg CV)
    have ha := mul_le_mul_of_nonneg_left hHE (abs_nonneg CA)
    dsimp only [C]
    nlinarith only [hv,ha,mul_nonneg (lt_of_lt_of_le zero_lt_one hM).le (lt_of_lt_of_le zero_lt_one hE).le]
  have hBound : (|CV|+|CA| *H)*w*s ≤ C*M^2*(E^2*w) := by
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

/-- Fixed constants precede ONE all-later scale, every receiver index,
every physical time, and every scheduled stopped native prefix. -/
theorem exists_threshold {q tol : ℝ} (hq : 3 ≤ q) (htol : 0 < tol)
    (B C Cmatch Csched : ℝ) : ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      (∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1,
        SelectedTriggeredLevelErrorSmallHelper.stateError q L B
          (HierarchySourceActionIntegralC1.actionConstant (2*C))
          (HierarchySourceStableBoundC1.stableConstant (2*C))
          (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n t < tol ∧
        |Cmatch| *SelectedTriggeredLevelErrorSmallHelper.stateError q L B
          (HierarchySourceActionIntegralC1.actionConstant (2*C))
          (HierarchySourceStableBoundC1.stableConstant (2*C))
          (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n t < tol) ∧
      ∀ n : ℕ, ∀ tin S : ℝ, 0 ≤ tin → 0 ≤ S →
        tin/Scales.tau q L n+S ≤ Csched*(1+Scales.ell q L n) →
        ∀ s ∈ Icc (0:ℝ) S,
          (|HierarchySourceStableBoundC1.stableConstant (2*C)|+
            |HierarchySourceActionIntegralC1.actionConstant (2*C)| *(tin/Scales.tau q L n+S))*
              Scales.ReferenceBox.width q L n*s ≤ tol := by
  obtain ⟨La,hLa,hA⟩ := SelectedTriggeredLevelErrorSmallHelper.exists_threshold hq B
    (HierarchySourceActionIntegralC1.actionConstant (2*C))
    (HierarchySourceStableBoundC1.stableConstant (2*C))
    (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) Cmatch htol
  obtain ⟨Li,hI⟩ := eventually_atTop.mp (integral_eventually_small hq htol
    (HierarchySourceActionIntegralC1.actionConstant (2*C))
    (HierarchySourceStableBoundC1.stableConstant (2*C)) Csched)
  refine ⟨max La Li,hLa.trans (le_max_left _ _),?_⟩
  intro L hL
  refine ⟨?_,hI L ((le_max_right _ _).trans hL)⟩
  intro n t ht
  exact (hA L ((le_max_left _ _).trans hL) n t ht).2

theorem exists_matching_constant :
    ∃ Cmatch : ℝ, 0 < Cmatch ∧ ∀
    {q L B δ rn C ε η T : ℝ} (_hq : 3 ≤ q) (_hδ : 0 < δ) (_hδmax : δ ≤ 1/64)
    (_hrn : 0 < rn) (_hrnmax : rn ≤ 1/16) (_hC : 1 ≤ C) (_hT : 0 < T) (_hEnd : T ≤ 1)
    (degrees : Finset ℕ) (_hNumeric : QuietNumericalData q L B ε δ rn η (2*C) degrees)
    {N : ℕ} {hq0 : 1 < q}
    {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet : Parameters q L B N} {u : ℝ → VortexState}
    {eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ)}
    (_hQuiet : QuietData q L B δ rn C N eQ pquiet)
    (_hTagT : TriggeredHierarchyEulerParameterFamily.TagData pquiet (u 0) eT)
    (_hLower : LowerMatchingData q L B N pquiet u eQ eT)
    (ψ : ℝ) (n : Fin (N+1)) (_hn : (n:ℕ) < N),
    let _τ := Scales.tau q L n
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
    ∃ Φ : ℝ → ℝ,
      (∀ t ∈ Icc (0:ℝ) T, axes q L n (μ 1) t=FullChartSmooth.inverseTuple
        ((action q L n (μ 1) t,unstable q L n (μ 1) t,stable q L n (μ 1) t),
          (Φ t,offset q L n (μ 1) t))) ∧
      ∀ t ∈ Icc (0:ℝ) T, ∀ hStar : ℝ, |hStar| ≤ 1/16 →
        unstable q L n (μ 1) t-unstable q L n (μ 0) t=hStar →
        ‖(fun i : Fin 4 => center (density d 1 (μ 1 n i t))-
          Vortex.centroid (center (density d 1 (μ 1 n 0 t))) (center (density d 1 (μ 1 n 1 t)))
            (center (density d 1 (μ 1 n 2 t))) (center (density d 1 (μ 1 n 3 t))))-
          CenteredGeometry.configuration 1 hStar 0 (Φ t) 0‖ ≤
            Cmatch*SelectedTriggeredLevelErrorSmallHelper.stateError q L B
              (HierarchySourceActionIntegralC1.actionConstant (2*C))
              (HierarchySourceStableBoundC1.stableConstant (2*C))
              (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n t := by
  obtain ⟨Cmatch,hCmatch,hMatch⟩ := SourceEntryMatching.exists_distance_bound
  refine ⟨Cmatch,hCmatch,?_⟩
  intro q L B δ rn C ε η T hq hδ hδmax hrn hrnmax hC hT hEnd degrees hNumeric
    N hq0 eQ pquiet u eT hQuiet hTagT hLower ψ n hn
  dsimp only
  intro hMacro hBox hCore hVar
  let μ := fun (h : Fin 2) => if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
    else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
  let d := Scales.d q L n
  have hRows := on_original_history hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacro hBox hCore hVar
  obtain ⟨Φ,hΦ⟩ := SourceQuietChartPaths.exists_phase (axes q L n (μ 1)) (Icc (0:ℝ) T) hBox
  refine ⟨Φ,fun t ht => (hΦ t ht).2.2.2.2,?_⟩
  intro t ht hStar hStarBound hCross
  let pt : FullChartSmooth.Parameters :=
    ((action q L n (μ 1) t,unstable q L n (μ 1) t,stable q L n (μ 1) t),
      (Φ t,offset q L n (μ 1) t))
  have hSmall : pt.1 ∈ smallSaddleBox := by
    have hb := hΦ t ht
    have ha : |pt.1.1-1| ≤ 1/16 := hb.1
    have hu : |pt.1.2.1| ≤ 1/16 := hb.2.1
    have hv : |pt.1.2.2| ≤ 1/16 := hb.2.2.1
    refine ⟨?_,?_,?_⟩
    · constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2]
    · simpa only [Set.mem_Icc,neg_div] using abs_le.mp hu
    · simpa only [Set.mem_Icc,neg_div] using abs_le.mp hv
  have hReconstruct := OffsetErrors.configuration_reconstruction (fun i => center (density d 1 (μ 1 n i t)))
  have he : (fun i => center (density d 1 (μ 1 n i t))-
      Vortex.centroid (center (density d 1 (μ 1 n 0 t))) (center (density d 1 (μ 1 n 1 t)))
        (center (density d 1 (μ 1 n 2 t))) (center (density d 1 (μ 1 n 3 t))))=
      CenteredGeometry.configuration pt.1.1 pt.1.2.1 pt.1.2.2 (Φ t) pt.2.2 := by
    funext i
    have hi := congrFun hReconstruct i
    change _+CenteredGeometry.points (axes q L n (μ 1) t).2
      (axes q L n (μ 1) t).1.1 (axes q L n (μ 1) t).1.2 i=_ at hi
    rw [(hΦ t ht).2.2.2.2] at hi
    change _+CenteredGeometry.configuration pt.1.1 pt.1.2.1 pt.1.2.2 (Φ t) pt.2.2 i=_ at hi
    exact sub_eq_iff_eq_add.mpr (hi.symm.trans (add_comm _ _))
  rw [he]
  exact (hMatch _ _ _ _ _ _ hSmall hStarBound (hΦ t ht).2.2.2.1).trans
    (mul_le_mul_of_nonneg_left (hRows.2.2 t ht hStar hCross) hCmatch.le)

end EulerLean.Patch.OriginalAbsoluteReceiverShape

import EulerLean.Patch.ActualReceiverShapeBounds
import EulerLean.Patch.SelectedFinePhaseSameCapC1
import EulerLean.Patch.SelectedQuietPhaseDriftC1
import EulerLean.Patch.HierarchySourceStableBoundC1
import EulerLean.Vortex.SourceEntryMatching

import EulerLean.Patch.OriginalReceiverDelayIntegral
import EulerLean.Patch.OriginalReceiverPhaseCorrection
import EulerLean.Patch.OriginalAbsoluteReceiverShape
import EulerLean.Scales.ReceiverComparisonMargins

/-! Actual canonical corrected angular integral on the same original
quiet/triggered histories. The real phase anchor and physical-zero clock
are retained. This does not construct a crossing or select a new phase. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalReceiverAngularIntegral
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic TransportMoment
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open HierarchySourceCurrentWeightedDefectC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology

open ActualReceiverShapeBounds (state)

theorem exists_bound : ∃ Cphase:ℝ,0<Cphase ∧
    ∀ {q L B δ rn C ε η T : ℝ} (_hq : 3 ≤ q) (_hδ : 0 < δ) (_hδmax : δ ≤ 1/64)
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
    let S:=T/τ
    let γ:=fun s=>axes q L n (μ 1) (time 0 τ s)
    let A:=fun s=>Intrinsic.A (γ s).1.1 (γ s).1.2
    let U:=fun s=>ActualSaddle.U (γ s).1.1 (γ s).1.2
    let V:=fun s=>ActualSaddle.V (γ s).1.1 (γ s).1.2
    let ξ:=fun s=>(γ s).2
    let price := (|HierarchySourceStableBoundC1.stableConstant (2*C)|+
        |HierarchySourceActionIntegralC1.actionConstant (2*C)| *S)*Scales.ReferenceBox.width q L n+
      (|HierarchySourceMidpointScaleC1.offsetConstant (2*C)| *Scales.h L^(3*Scales.beta q)*
        Scales.R L n^(9*Scales.alpha q)+Scales.h L^Scales.beta q)*τ+
      (4*(2*C)*(8192+256))*(Scales.eta q L n)^2
    ∃ θ:ℝ→ℝ, AbsolutelyContinuousOnInterval θ 0 S ∧ ContinuousOn θ (Icc (0:ℝ) S) ∧
      θ 0=0 ∧
      (∀s∈Icc (0:ℝ) S,γ s=FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s))) ∧
      let R:=fun s=>θ s+s-PhasePrimitive.P (U s)
      AbsolutelyContinuousOnInterval U 0 S ∧ AbsolutelyContinuousOnInterval R 0 S ∧
      IntervalIntegrable (fun s=>|deriv R s|) volume 0 S ∧
      ∀s∈Icc (0:ℝ) S,
        (∫v in 0..s,|deriv R v|)≤Cphase*price*s ∧ |R s-R 0|≤Cphase*price*s := by
  obtain ⟨Cphase,hCphase,hCanonical⟩:=OriginalReceiverPhaseCorrection.exists_canonical_history
  refine ⟨Cphase,hCphase,?_⟩
  intro q L B δ rn C ε η T hq hδ hδmax hrn hrnmax hC hT hEnd degrees hNumeric
    N hq0 eQ pquiet u eT hQuiet hTagT hLower ψ n hn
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
  have hMid:=HierarchySourceMidpointScaleC1.bound hT hEnd hq hL hScale hδ hδmax hCvar hn.le
    (hFlow 1) (hOmegaTr 1) (hAll 1).2.2.1 (hAll 1).2.2.2.1
    (μ 1) (μ0 1) (fun k _ i=>hTr 1 k i) hInit
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.2.1)
    (fun i=>((hAll 1).2.2.2.2.2.2.1 n hn.le i).2.2.2.2.1) (hMu 1 n hn.le)
    (Z 1) (hMacro 1) hCenters hRadius hVar (Scales.R L n:Plane) 1 (pquiet.val n) 0 0 hDisk
  have hXiEq (t:ℝ)(ht:t∈Icc (0:ℝ) T):offset q L n (μ 1) t=d⁻¹ •HierarchySourceMidpointDynamicsC1.midpoint (μ 1 n) t:=by
    change midpointOffset (center (density d 1 (μ 1 n 0 t))) (center (density d 1 (μ 1 n 1 t)))
      (center (density d 1 (μ 1 n 2 t))) (center (density d 1 (μ 1 n 3 t)))=_
    simp_rw [show ∀i,center (density d 1 (μ 1 n i t))=d⁻¹ •center (μ 1 n i t) from fun i=>(hMom 1 t ht i).2.2]
    rw [HierarchySourceMidpointDynamicsC1.midpoint_eq_offset]
    simp only [midpointOffset,Complex.real_smul,ClusterCorrectedTransport.centers,
      CorrectedEnergyStatic.center]
    push_cast
    ring
  have hInitial:=HierarchySourceInitialMidpoint.source_zero hT.le q L n (hFlow 1)
    (hTr 1 n) (Scales.R L n:Plane) 1 (pquiet.val n) 0 0 hDisk
  have hCent0 (i:Fin 4):center (density d 1 (μ 1 n i 0))=
      d⁻¹ • (Scales.R L n:Plane)+CenteredGeometry.configuration 1 (pquiet.val n) 0 0 0 i:=by
    have he:center (density d 1 (μ 1 n i 0))=d⁻¹ •centers (μ 1 n) i 0:=
      (hMom 1 0 ⟨le_rfl,hT.le⟩ i).2.2
    rw [he,(hInitial.1 i).2.2.2,smul_add,smul_smul,
      inv_mul_cancel₀ hd.ne',one_smul]
  have hAxes0:(axes q L n (μ 1) 0).1=Reconstruction.fromSaddle 1 (pquiet.val n) 0 0:=by
    apply Prod.ext
    · change (center (density d 1 (μ 1 n 0 0))-center (density d 1 (μ 1 n 1 0)))/2=_
      rw [hCent0 0,hCent0 1,add_sub_add_left_eq_sub]
      exact CenteredGeometry.points_positive_half_separation _ _ _
    · change (center (density d 1 (μ 1 n 2 0))-center (density d 1 (μ 1 n 3 0)))/2=_
      rw [hCent0 2,hCent0 3,add_sub_add_left_eq_sub]
      exact CenteredGeometry.points_negative_half_separation _ _ _
  have hAnchor:Complex.arg (axes q L n (μ 1) 0).1.1-
      SourceCommonPhasePaths.relativePhase (axes q L n (μ 1) 0).1/2=0:=by
    rw [hAxes0]
    exact SourceCommonPhaseReconstruction.quiet_anchor (by norm_num) hUinit (by norm_num)
  have hPhase:=hCanonical hT hEnd hq hL hScale hδ hδmax hCvar hrn hrnmax hn.le
    (hNumeric.2.2.2.2.1 n) (hFlow 1) (hOmegaTr 1) (hAll 1).2.2.1 (hAll 1).2.2.2.1
    (μ 1) (μ0 1) (fun k _ i=>hTr 1 k i) hInit
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.2.1)
    (fun k hk i=>((hAll 1).2.2.2.2.2.2.1 k hk i).2.2.2.2.1) (fun k hk i=>hMu 1 k hk i)
    (Z 1) hRef.1.continuous.continuousOn (hMacro 1) hCenters hVar hSupp
    (fun s hs=>hBoxStop _ (hNativeTime s hs))
  obtain ⟨θ,hθAC,hθC,hθ0,hChartθ,hUAC,hRAC,hRI,hCostI,hPoint,hInt⟩:=hPhase
  have hθZero:θ 0=0:=hθ0.trans (by
    change Complex.arg (axes q L n (μ 1) (time 0 τ 0)).1.1-
      SourceCommonPhasePaths.relativePhase (axes q L n (μ 1) (time 0 τ 0)).1/2=0
    simpa only [time,mul_zero,zero_add] using hAnchor)
  refine ⟨θ,hθAC,hθC,hθZero,hChartθ,hUAC,hRAC,hRI,?_⟩
  let S:=T/τ
  let γ:=fun s=>axes q L n (μ 1) (time 0 τ s)
  let cost:=fun s=>|Intrinsic.A (γ s).1.1 (γ s).1.2-1|+
    |ActualSaddle.V (γ s).1.1 (γ s).1.2|+‖(γ s).2‖^2+τ*Scales.h L^Scales.beta q+
      (4*(2*C)*(8192+256))*(Scales.eta q L n)^2
  let price := (|HierarchySourceStableBoundC1.stableConstant (2*C)|+
        |HierarchySourceActionIntegralC1.actionConstant (2*C)| *S)*Scales.ReferenceBox.width q L n+
      (|HierarchySourceMidpointScaleC1.offsetConstant (2*C)| *Scales.h L^(3*Scales.beta q)*
        Scales.R L n^(9*Scales.alpha q)+Scales.h L^Scales.beta q)*τ+
      (4*(2*C)*(8192+256))*(Scales.eta q L n)^2
  have hAbs:=OriginalAbsoluteReceiverShape.on_original_history hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacroStop hBoxStop hHalfCore hVariance
  have hw:0≤Scales.ReferenceBox.width q L n:=add_nonneg
    (mul_nonneg hτ.le (Real.rpow_nonneg (Scales.h_pos L).le _)) (sq_nonneg _)
  have hCostBound (s:ℝ)(hs:s∈Icc (0:ℝ) S):cost s≤price:=by
    let t:=time 0 τ s
    have ht:=hNativeTime s hs
    have hp:=hAbs.1.2.2 t ht
    have hAge:t/τ=s:=by simp only [t,time,zero_add,mul_div_cancel_left₀ _ hτ.ne']
    rw [hAge] at hp
    have hA:=hp.1.trans (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg (abs_nonneg _) hw))
    have hV:=hp.2.1
    have hVEq:stable q L n (μ 1) t=ActualSaddle.V (γ s).1.1 (γ s).1.2:=
      (SourceQuietChartPaths.coordinates (hBoxStop t ht)).2.1
    rw [hVEq] at hV
    have hξ:(‖offset q L n (μ 1) t‖)^2≤
        |HierarchySourceMidpointScaleC1.offsetConstant (2*C)| *Scales.h L^(3*Scales.beta q)*
          Scales.R L n^(9*Scales.alpha q)*τ:=by
      rw [hXiEq t ht,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
      have hh:=(hMid t ht).2.2
      have he:d⁻¹*‖HierarchySourceMidpointDynamicsC1.midpoint (μ 1 n) t‖=
          ‖HierarchySourceMidpointDynamicsC1.midpoint (μ 1 n) t‖/d:=by rw [div_eq_mul_inv,mul_comm]
      rw [he]
      apply ((div_le_iff₀ hτ).mp hh).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg (Scales.h_pos L).le _))
          (Real.rpow_nonneg (Scales.R_pos L n).le _)) hτ.le
    change |action q L n (μ 1) t-1|+|ActualSaddle.V (γ s).1.1 (γ s).1.2|+
      ‖offset q L n (μ 1) t‖^2+τ*Scales.h L^Scales.beta q+_≤_
    dsimp only [price,S]
    linarith only [hA,hV,hξ]
  intro s hs
  have hi:IntervalIntegrable cost volume 0 s:=hCostI.mono_set (by
    rw [uIcc_of_le hs.1,uIcc_of_le (div_nonneg hT.le (Scales.tau_pos q L n).le)]
    exact Icc_subset_Icc le_rfl hs.2)
  have hm:=intervalIntegral.integral_mono_on hs.1 hi (intervalIntegrable_const (c:=price))
    (fun v hv=>hCostBound v ⟨hv.1,hv.2.trans hs.2⟩)
  have hp:(∫v in 0..s,cost v)≤price*s:=by
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using hm
  have hb:=mul_le_mul_of_nonneg_left hp hCphase.le
  rw [←mul_assoc] at hb
  exact ⟨(hInt s hs).1.trans hb,(hInt s hs).2.trans hb⟩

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

private theorem angular_price_small {q tol Cp:ℝ} (hq:3≤q) (htol:0<tol)
    (hCp:0<Cp) (CA CV Cchi κ Csched:ℝ) : ∀ᶠ L:ℝ in atTop, ∀ n:ℕ, ∀ T:ℝ,
    0<T → T≤1 → T/Scales.tau q L n≤Csched*(1+Scales.ell q L n) →
    Cp*((|CV|+|CA| *(T/Scales.tau q L n))*Scales.ReferenceBox.width q L n+
      (|Cchi| *Scales.h L^(3*Scales.beta q)*Scales.R L n^(9*Scales.alpha q)+
        Scales.h L^Scales.beta q)*Scales.tau q L n+κ*(Scales.eta q L n)^2)*
      (T/Scales.tau q L n)≤tol:=by
  let K:=1+|Cchi|+|κ|
  have hK:0<K:=by dsimp only [K];positivity
  filter_upwards [width_horizon_small hq (div_pos (half_pos htol) hCp) CA CV Csched,
    Scales.SourceErrorSmall.eventually_all_small hq (mul_pos hCp hK).le (half_pos htol),
    eventually_ge_atTop (Real.log 8)] with L hWidth hCost hL
  intro n T hT hT1 hClock
  let τ:=Scales.tau q L n
  let S:=T/τ
  let hb:=Scales.h L^Scales.beta q
  have hτ:0<τ:=Scales.tau_pos q L n
  have hS:0≤S:=(div_pos hT hτ).le
  have hTS:τ*S=T:=by dsimp only [S];rw [mul_div_cancel₀ _ hτ.ne']
  have hβ:0≤hb:=Real.rpow_nonneg (Scales.h_pos L).le _
  have hh:Scales.h L≤1:=by rw [Scales.h,Real.exp_le_one_iff];linarith only [Scales.L_pos_of_log_eight_le hL]
  have hPow:Scales.h L^(3*Scales.beta q)≤hb:=Real.rpow_le_rpow_of_exponent_ge
    (Scales.h_pos L) hh (by linarith only [Scales.beta_pos hq])
  have hR:Scales.R L n^(9*Scales.alpha q)≤1:=
    Scales.ExteriorHierarchySums.radius_power_le_one (Scales.L_pos_of_log_eight_le hL).le
      (mul_nonneg (by norm_num) (Scales.alpha_pos hq).le) n
  have hSmall:Scales.h L^(3*Scales.beta q)*Scales.R L n^(9*Scales.alpha q)≤hb:=
    (mul_le_of_le_one_right (Real.rpow_nonneg (Scales.h_pos L).le _) hR).trans hPow
  have hPhysical:(|Cchi| *Scales.h L^(3*Scales.beta q)*Scales.R L n^(9*Scales.alpha q)+hb)*τ*S≤
      (|Cchi|+1)*hb:=by
    have hNon:0≤|Cchi| *Scales.h L^(3*Scales.beta q)*Scales.R L n^(9*Scales.alpha q)+hb:=
      add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Scales.h_pos L).le _))
        (Real.rpow_nonneg (Scales.R_pos L n).le _)) hβ
    calc
      _=(|Cchi| *Scales.h L^(3*Scales.beta q)*Scales.R L n^(9*Scales.alpha q)+hb)*T:=by rw [mul_assoc,hTS]
      _≤|Cchi| *Scales.h L^(3*Scales.beta q)*Scales.R L n^(9*Scales.alpha q)+hb:=mul_le_of_le_one_right hNon hT1
      _≤(|Cchi|+1)*hb:=by nlinarith only [mul_le_mul_of_nonneg_left hSmall (abs_nonneg Cchi)]
  have hVar:κ*(Scales.eta q L n)^2*S≤|κ| *((Scales.eta q L n)^2/τ):=by
    calc
      _≤|κ| *(Scales.eta q L n)^2*S:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) hS
      _=|κ| *((Scales.eta q L n)^2/τ)*T:=by dsimp only [S];ring
      _≤_:=mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (div_nonneg (sq_nonneg _) hτ.le)) hT1
  have hBase:hb+(Scales.eta q L n)^2/τ≤Scales.SourceErrorSmall.cost q L n:=by
    dsimp only [Scales.SourceErrorSmall.cost,hb,τ]
    exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (Scales.h_pos L).le _) (Real.rpow_nonneg (Scales.R_pos L n).le _))
  have hRest:(|Cchi|+1)*hb+|κ| *((Scales.eta q L n)^2/τ)≤K*Scales.SourceErrorSmall.cost q L n:=by
    have hn:0≤(Scales.eta q L n)^2/τ:=div_nonneg (sq_nonneg _) hτ.le
    calc
      _≤K*(hb+(Scales.eta q L n)^2/τ):=by dsimp only [K];nlinarith only [mul_nonneg (abs_nonneg κ) hβ,mul_nonneg (add_nonneg zero_le_one (abs_nonneg Cchi)) hn]
      _≤_:=mul_le_mul_of_nonneg_left hBase hK.le
  have hWidth0:=hWidth n 0 S le_rfl hS (by simpa only [zero_div,zero_add] using hClock) S ⟨hS,le_rfl⟩
  simp only [zero_div,zero_add] at hWidth0
  have hW:=mul_le_mul_of_nonneg_left hWidth0 hCp.le
  rw [mul_div_cancel₀ _ hCp.ne'] at hW
  have hRpaid:Cp*((|Cchi|+1)*hb+|κ| *((Scales.eta q L n)^2/τ))≤tol/2:=by
    exact (mul_le_mul_of_nonneg_left hRest hCp.le).trans (by
      rw [←mul_assoc]
      exact (hCost.2 n).le)
  have hP:=mul_le_mul_of_nonneg_left hPhysical hCp.le
  have hV:=mul_le_mul_of_nonneg_left hVar hCp.le
  change Cp*((|CV|+|CA| *S)*Scales.ReferenceBox.width q L n+
      (|Cchi| *Scales.h L^(3*Scales.beta q)*Scales.R L n^(9*Scales.alpha q)+hb)*τ+
      κ*(Scales.eta q L n)^2)*S≤tol
  linarith only [hW,hRpaid,hP,hV]


theorem uniformly_small {q B δ rn C ε η Csched tol:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrnmax:rn≤1/16)
    (hC:1≤C) (htol:0<tol):∀ᶠ L:ℝ in atTop,∀{T:ℝ},0<T→T≤1→
    ∀ (degrees : Finset ℕ) (_hNumeric : QuietNumericalData q L B ε δ rn η (2*C) degrees)
    {N : ℕ} {hq0 : 1 < q}
    {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet : Parameters q L B N} {u : ℝ → VortexState}
    {eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ)}
    (_hQuiet : QuietData q L B δ rn C N eQ pquiet)
    (_hTagT : TriggeredHierarchyEulerParameterFamily.TagData pquiet (u 0) eT)
    (_hLower : LowerMatchingData q L B N pquiet u eQ eT)
    (ψ : ℝ) (n : Fin (N+1)) (_hn : (n:ℕ) < N),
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
    T/τ≤Csched*(1+Scales.ell q L n) →
    let S:=T/τ
    let γ:=fun s=>axes q L n (μ 1) (time 0 τ s)
    let A:=fun s=>Intrinsic.A (γ s).1.1 (γ s).1.2
    let U:=fun s=>ActualSaddle.U (γ s).1.1 (γ s).1.2
    let V:=fun s=>ActualSaddle.V (γ s).1.1 (γ s).1.2
    let ξ:=fun s=>(γ s).2
    ∃ θ:ℝ→ℝ, AbsolutelyContinuousOnInterval θ 0 S ∧ ContinuousOn θ (Icc (0:ℝ) S) ∧
      θ 0=0 ∧
      (∀s∈Icc (0:ℝ) S,γ s=FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s))) ∧
      let R:=fun s=>θ s+s-PhasePrimitive.P (U s)
      AbsolutelyContinuousOnInterval U 0 S ∧ AbsolutelyContinuousOnInterval R 0 S ∧
      IntervalIntegrable (fun s=>|deriv R s|) volume 0 S ∧
      ∀s∈Icc (0:ℝ) S,
        (∫v in 0..s,|deriv R v|)≤tol ∧ |R s-R 0|≤tol := by
  obtain ⟨Cp,hCp,hBound⟩:=exists_bound
  filter_upwards [angular_price_small hq htol hCp
    (HierarchySourceActionIntegralC1.actionConstant (2*C))
    (HierarchySourceStableBoundC1.stableConstant (2*C))
    (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) (4*(2*C)*(8192+256)) Csched] with L hPay
  intro T hT hEnd degrees hNumeric N hq0 eQ pquiet u eT hQuiet hTagT hLower ψ n hn
  dsimp only
  intro hMacro hBox hCore hVar hClock
  obtain ⟨θ,hθAC,hθC,hθ0,hChart,hUAC,hRAC,hRI,hInt⟩:=hBound hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacro hBox hCore hVar
  refine ⟨θ,hθAC,hθC,hθ0,hChart,hUAC,hRAC,hRI,?_⟩
  have hPaid:=hPay n T hT hEnd hClock
  have hS:0<T/Scales.tau q L n:=div_pos hT (Scales.tau_pos q L n)
  have hI0:=intervalIntegral.integral_nonneg (μ:=(volume:Measure ℝ)) hS.le
    (fun s _=>abs_nonneg (deriv (fun s=>θ s+s-PhasePrimitive.P
      (ActualSaddle.U (axes q L n (TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ)
        (time 0 (Scales.tau q L n) s)).1.1
        (axes q L n (TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ)
          (time 0 (Scales.tau q L n) s)).1.2)) s))
  have hCoef:=nonneg_of_mul_nonneg_left (hI0.trans (hInt _ ⟨hS.le,le_rfl⟩).1) hS
  intro s hs
  have hm:=mul_le_mul_of_nonneg_left hs.2 hCoef
  exact ⟨(hInt s hs).1.trans (hm.trans hPaid),(hInt s hs).2.trans (hm.trans hPaid)⟩

private theorem exists_lipschitz_P : ∃ Cp:ℝ,0<Cp ∧
    ∀u∈Icc (-(1:ℝ)/16) (1/16),∀v∈Icc (-(1:ℝ)/16) (1/16),
      |PhasePrimitive.P u-PhasePrimitive.P v|≤Cp*|u-v|:=by
  obtain ⟨Cp,hCp,hBound⟩:=PhasePrimitive.exists_bound_deriv_P_near_zero
  refine ⟨Cp,hCp,?_⟩
  intro u hu v hv
  simpa only [Real.norm_eq_abs] using (convex_Icc (-(1:ℝ)/16) (1/16)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx=>(PhasePrimitive.hasDerivAt_P (by linarith only [hx.1])).differentiableAt)
    (fun x hx=>by
      rw [Real.norm_eq_abs]
      exact hBound x ⟨by linarith only [hx.1],by linarith only [hx.2]⟩) hv hu

theorem at_positive_crossing {q B δ rn C ε η Csched tol:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrnmax:rn≤1/16)
    (hC:1≤C) (htol:0<tol):∀ᶠ L:ℝ in atTop,∀{T:ℝ},0<T→T≤1→
    ∀ (degrees : Finset ℕ) (_hNumeric : QuietNumericalData q L B ε δ rn η (2*C) degrees)
    {N : ℕ} {hq0 : 1 < q}
    {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet : Parameters q L B N} {u : ℝ → VortexState}
    {eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ)}
    (_hQuiet : QuietData q L B δ rn C N eQ pquiet)
    (_hTagT : TriggeredHierarchyEulerParameterFamily.TagData pquiet (u 0) eT)
    (_hLower : LowerMatchingData q L B N pquiet u eQ eT)
    (ψ : ℝ) (n : Fin (N+1)) (_hn : (n:ℕ) < N),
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
    T/τ≤Csched*(1+Scales.ell q L n) →
    let S:=T/τ
    let γ:=fun s=>axes q L n (μ 1) (time 0 τ s)
    let A:=fun s=>Intrinsic.A (γ s).1.1 (γ s).1.2
    let U:=fun s=>ActualSaddle.U (γ s).1.1 (γ s).1.2
    let V:=fun s=>ActualSaddle.V (γ s).1.1 (γ s).1.2
    let ξ:=fun s=>(γ s).2
    ∃ θ:ℝ→ℝ, AbsolutelyContinuousOnInterval θ 0 S ∧ ContinuousOn θ (Icc (0:ℝ) S) ∧
      θ 0=0 ∧
      (∀s∈Icc (0:ℝ) S,γ s=FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s))) ∧
      let R:=fun s=>θ s+s-PhasePrimitive.P (U s)
      AbsolutelyContinuousOnInterval U 0 S ∧ AbsolutelyContinuousOnInterval R 0 S ∧
      IntervalIntegrable (fun s=>|deriv R s|) volume 0 S ∧
      ∀sexit∈Icc (0:ℝ) S,∀hStar∈Icc (0:ℝ) (1/16),
        unstable q L n (μ 1) (time 0 τ sexit)-unstable q L n (μ 0) (time 0 τ sexit)=hStar →
        |θ sexit+sexit-PhasePrimitive.P hStar-θ 0|≤tol := by
  obtain ⟨Cp,hCp,hLip⟩:=exists_lipschitz_P
  filter_upwards [uniformly_small (B:=B) (ε:=ε) (η:=η) (Csched:=Csched)
      hq hδ hδmax hrn hrnmax hC (half_pos htol),
    Scales.ReferenceBox.eventually_all_small hq (by positivity : 0≤2*Cp*|B|) (half_pos htol)] with L hPhase hSmall
  intro T hT hEnd degrees hNumeric N hq0 eQ pquiet u eT hQuiet hTagT hLower ψ n hn
  dsimp only
  intro hMacro hBox hCore hVar hClock
  obtain ⟨θ,hθAC,hθC,hθ0,hChart,hUAC,hRAC,hRI,hInt⟩:=hPhase hT hEnd degrees hNumeric hQuiet hTagT hLower
    ψ n hn hMacro hBox hCore hVar hClock
  refine ⟨θ,hθAC,hθC,hθ0,hChart,hUAC,hRAC,hRI,?_⟩
  let τ:=Scales.tau q L n
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
    else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
  let U:=fun s=>ActualSaddle.U (axes q L n (μ 1) (time 0 τ s)).1.1
    (axes q L n (μ 1) (time 0 τ s)).1.2
  let R:=fun s=>θ s+s-PhasePrimitive.P (U s)
  have hτ:0<τ:=Scales.tau_pos q L n
  have hS:0≤T/τ:=(div_pos hT hτ).le
  have hTime (s:ℝ)(hs:s∈Icc (0:ℝ) (T/τ)):time 0 τ s∈Icc (0:ℝ) T:=by
    constructor
    · exact add_nonneg le_rfl (mul_nonneg hτ.le hs.1)
    · simpa only [time,zero_add,mul_comm] using (le_div_iff₀ hτ).mp hs.2
  have hUEq (s:ℝ)(hs:s∈Icc (0:ℝ) (T/τ)):
      unstable q L n (μ 1) (time 0 τ s)=U s:=(SourceQuietChartPaths.coordinates (hBox _ (hTime s hs))).1
  have hUbox (s:ℝ)(hs:s∈Icc (0:ℝ) (T/τ)):U s∈Icc (-(1:ℝ)/16) (1/16):=by
    have hu:|U s|≤1/16:=by
      rw [←hUEq s hs]
      exact (SourceQuietChartPaths.coordinates (hBox _ (hTime s hs))).2.2.2.1
    exact ⟨by linarith only [(abs_le.mp hu).1],(abs_le.mp hu).2⟩
  have hw:0≤Scales.ReferenceBox.width q L n:=add_nonneg
    (mul_nonneg hτ.le (Real.rpow_nonneg (Scales.h_pos L).le _)) (sq_nonneg _)
  have hRows:=OriginalReceiverSaddleRows.on_original_history hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacro hBox hCore hVar
  have hU0:|U 0|≤|B| *Scales.ReferenceBox.width q L n:=by
    have hInit:unstable q L n (μ 1) (time 0 τ 0)=pquiet.val n:=hRows.1
    rw [←hUEq 0 ⟨le_rfl,hS⟩,hInit]
    exact (pquiet.property n).trans (mul_le_mul_of_nonneg_right (le_abs_self B) hw)
  have hP0:|PhasePrimitive.P (U 0)|≤Cp*(|B| *Scales.ReferenceBox.width q L n):=by
    have hp:=hLip (U 0) (hUbox 0 ⟨le_rfl,hS⟩) 0 (by norm_num)
    rw [PhasePrimitive.P_zero,sub_zero,sub_zero] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left hU0 hCp.le)
  have hAbs:=OriginalAbsoluteReceiverShape.on_original_history hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacro hBox hCore hVar
  intro sexit hs hStar hh hCross
  have hUexit:|U sexit-hStar|≤|B| *Scales.ReferenceBox.width q L n:=by
    rw [hUEq sexit hs] at hCross
    have he:U sexit-hStar=unstable q L n (μ 0) (time 0 τ sexit):=by linarith only [hCross]
    rw [he]
    exact (hAbs.1.2.2 _ (hTime sexit hs)).2.2.1
  have hPexit:|PhasePrimitive.P (U sexit)-PhasePrimitive.P hStar|≤Cp*(|B| *Scales.ReferenceBox.width q L n):=
    (hLip (U sexit) (hUbox sexit hs) hStar ⟨by linarith only [hh.1],hh.2⟩).trans
      (mul_le_mul_of_nonneg_left hUexit hCp.le)
  have hErr:θ sexit+sexit-PhasePrimitive.P hStar-θ 0=
      (R sexit-R 0)+(PhasePrimitive.P (U sexit)-PhasePrimitive.P hStar)-PhasePrimitive.P (U 0):=by
    dsimp only [R];ring
  rw [hErr]
  have hTri1:=abs_sub_le ((R sexit-R 0)+(PhasePrimitive.P (U sexit)-PhasePrimitive.P hStar)) 0 (PhasePrimitive.P (U 0))
  simp only [sub_zero,zero_sub,abs_neg] at hTri1
  have hTri2:=abs_add_le (R sexit-R 0) (PhasePrimitive.P (U sexit)-PhasePrimitive.P hStar)
  have hBound:|R sexit-R 0|≤tol/2:=(hInt sexit hs).2
  have hTotal:(|R sexit-R 0|+|PhasePrimitive.P (U sexit)-PhasePrimitive.P hStar|)+
      |PhasePrimitive.P (U 0)|≤tol:=by nlinarith only [hBound,hPexit,hP0,hSmall.2 (n:ℕ)]
  exact hTri1.trans ((add_le_add hTri2 (le_refl |PhasePrimitive.P (U 0)|)).trans hTotal)

end EulerLean.Patch.OriginalReceiverAngularIntegral

namespace EulerLean.Patch.OriginalReceiverAngularIntegral
/-- Callable numerical payment for the unchanged angular price: one
scale precedes every receiver, cutoff and physical stopped horizon. -/
theorem angular_price_small_uniform {q tol Cp:ℝ} (hq:3≤q) (htol:0<tol)
    (hCp:0<Cp) (CA CV Cchi κ Csched:ℝ) : ∀ᶠ L:ℝ in Filter.atTop, ∀ n:ℕ, ∀ T:ℝ,
    0<T → T≤1 → T/Scales.tau q L n≤Csched*(1+Scales.ell q L n) →
    Cp*((|CV|+|CA| *(T/Scales.tau q L n))*Scales.ReferenceBox.width q L n+
      (|Cchi| *Scales.h L^(3*Scales.beta q)*Scales.R L n^(9*Scales.alpha q)+
        Scales.h L^Scales.beta q)*Scales.tau q L n+κ*(Scales.eta q L n)^2)*
      (T/Scales.tau q L n)≤tol :=
  angular_price_small hq htol hCp CA CV Cchi κ Csched
end EulerLean.Patch.OriginalReceiverAngularIntegral

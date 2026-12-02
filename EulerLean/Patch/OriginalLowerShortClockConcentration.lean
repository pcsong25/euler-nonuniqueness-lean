import EulerLean.Patch.OriginalFamilyCurrentPairGap
import EulerLean.Patch.OriginalShortClockGeometry
import EulerLean.Patch.ActualReceiverShapeBounds
import EulerLean.Patch.SelectedCurrentStrictGeometry
import EulerLean.Scales.ReceiverComparisonMargins

/-! Actual inactive lower histories use their own short native clock and the SAME selected concentration capability. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalLowerShortClockConcentration
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic TransportMoment
open SourceNormalizationJetsC1 HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open HierarchySourceCurrentWeightedDefectC1 HierarchyQuietSelectedCurrentConcentrationC1
open scoped ENNReal Topology

private theorem ac_increment_bound {f:ℝ→ℝ} {S K:ℝ} (hS:0≤S)
    (hf:AbsolutelyContinuousOnInterval f 0 S)
    (hd:∀s∈Ioo (0:ℝ) S,|deriv f s|≤K):
    ∀σ∈Icc (0:ℝ) S,|f σ-f 0|≤σ*K:=by
  intro σ hσ
  have hSub:uIcc (0:ℝ) σ⊆uIcc 0 S:=by
    simpa only [uIcc_of_le hσ.1,uIcc_of_le hS] using Icc_subset_Icc le_rfl hσ.2
  have hI:=(hf.mono hSub).intervalIntegrable_deriv
  have hAE:∀ᵐs∂((volume:Measure ℝ).restrict (Icc 0 σ)),‖deriv f s‖≤K:=by
    rw [←Measure.restrict_congr_set (μ:=volume) (s:=Ioo 0 σ) (t:=Icc 0 σ) Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simpa only [Real.norm_eq_abs] using hd s ⟨hs.1,hs.2.trans_le hσ.2⟩
  have hCmp:=intervalIntegral.integral_mono_ae_restrict hσ.1 hI.norm
    (intervalIntegrable_const (c:=K)) hAE
  have hn:=intervalIntegral.norm_integral_le_integral_norm (f:=deriv f) (μ:=volume) hσ.1
  rw [(hf.mono hSub).integral_deriv_eq_sub] at hn
  simpa only [Real.norm_eq_abs,intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hn.trans hCmp

theorem unstable_increment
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
    ∀ s ∈ Icc (0:ℝ) (T/τ),
      |unstable q L n (μ 1) (time 0 τ s)-pquiet.val n| ≤
        s*(OriginalShortClockGeometry.rateConstant/16+
          |HierarchySourceStableBoundC1.stableConstant (2*C)| *Scales.ReferenceBox.width q L n) ∧
      |unstable q L n (μ 1) (time 0 τ s)-unstable q L n (μ 0) (time 0 τ s)| ≤
        s*(OriginalShortClockGeometry.rateConstant/16+
          |HierarchySourceStableBoundC1.stableConstant (2*C)| *Scales.ReferenceBox.width q L n)+
          2*|B| *Scales.ReferenceBox.width q L n := by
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
  let CV := |HierarchySourceStableBoundC1.stableConstant (2*C)|
  let w := Scales.ReferenceBox.width q L n
  have hw : 0≤w := add_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (Scales.h_pos L).le _)) (sq_nonneg _)
  have hOld := ActualReceiverShapeBounds.on_original_history hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacroStop hBoxStop hHalfCore hVariance
  have hResidual := hStable.2.2.2.2.2.2.1
  have hRate : ∀ s∈Ioo (0:ℝ) (T/τ),
      |deriv (fun s=>unstable q L n (μ 1) (time 0 τ s)) s| ≤
        OriginalShortClockGeometry.rateConstant/16+CV*w := by
    intro s hs
    have he := hResidual s hs
    have hr : |deriv (fun s=>(p s).1.2.1) s-coordinateRate (p s).1*(p s).1.2.1|≤CV*w := by
      have hCV := mul_le_mul_of_nonneg_right (le_abs_self (HierarchySourceStableBoundC1.stableConstant (2*C))) hw
      dsimp only [CV,w,Scales.ReferenceBox.width] at hCV ⊢
      linarith only [he,hCV,abs_nonneg (deriv (fun s=>(p s).1.1) s),
        abs_nonneg (deriv (fun s=>(p s).1.2.2) s+coordinateRate (p s).1*(p s).1.2.2)]
    have hB := hBounds s (Ioo_subset_Icc_self hs)
    have hp := mul_le_mul
      (OriginalShortClockGeometry.rateConstant_spec.2 (p s).1.1 (p s).1.2.1 (p s).1.2.2 hB.1 hB.2.1 hB.2.2.1)
      hB.2.1 (abs_nonneg _) (zero_le_one.trans OriginalShortClockGeometry.rateConstant_spec.1)
    have ht := abs_add_le (deriv (fun s=>(p s).1.2.1) s-coordinateRate (p s).1*(p s).1.2.1)
      (coordinateRate (p s).1*(p s).1.2.1)
    rw [sub_add_cancel,abs_mul] at ht
    change |deriv (fun s=>(p s).1.2.1) s|≤_
    linarith only [ht,hr,hp]
  have hInc := ac_increment_bound (div_nonneg hT.le hτ.le) hStable.2.2.2.1 hRate
  have hInit : unstable q L n (μ 1) (time 0 τ 0)=pquiet.val n := hStable.1
  have hInitialBound : |pquiet.val n|≤|B| *w :=
    (pquiet.property n).trans (mul_le_mul_of_nonneg_right (le_abs_self B) hw)
  intro s hs
  have hi : |unstable q L n (μ 1) (time 0 τ s)-pquiet.val n|≤
      s*(OriginalShortClockGeometry.rateConstant/16+CV*w) := by
    change |(p s).1.2.1-pquiet.val n|≤_
    rw [←hStable.1]
    exact hInc s hs
  have hqU := (hOld.2.2 _ (hNativeTime s hs)).2.2
  have ht := abs_sub_le (unstable q L n (μ 1) (time 0 τ s)) (pquiet.val n)
    (unstable q L n (μ 0) (time 0 τ s))
  have hb := abs_sub_le (pquiet.val n) 0 (unstable q L n (μ 0) (time 0 τ s))
  simp only [sub_zero,zero_sub,abs_neg] at hb
  refine ⟨hi,?_⟩
  change |unstable q L n (μ 1) (time 0 τ s)-unstable q L n (μ 0) (time 0 τ s)|≤
    s*(OriginalShortClockGeometry.rateConstant/16+CV*w)+2*|B| *w
  change |unstable q L n (μ 0) (time 0 τ s)|≤|B| *w at hqU
  linarith only [ht,hb,hi,hInitialBound,hqU]

/-- One scale pays both the original lower clock and its absolute increment,
before every finite cutoff and every schedule endpoint. -/
theorem eventually_early_margin {q B C hStar sEnt Csched:ℝ}
    (hq:3≤q) (hh:0<hStar) (he:0<sEnt) (hCs:0≤Csched):
    ∀ᶠL:ℝ in atTop,∀j m N:ℕ,j<m→∀T:ℝ,0≤T→
      T≤Csched*(∑k∈Finset.Icc m N,tau q L k*(1+ell q L k))→
      T/tau q L j<sEnt ∧ ReferenceBox.width q L j≤1 ∧
      (T/tau q L j)*(OriginalShortClockGeometry.rateConstant/16+
        |HierarchySourceStableBoundC1.stableConstant (2*C)|)+
        2*|B| *ReferenceBox.width q L j≤min hStar (1/64):=by
  let d:=min hStar (1/64:ℝ)
  have hd:0<d:=lt_min hh (by norm_num)
  let K:=OriginalShortClockGeometry.rateConstant/16+|HierarchySourceStableBoundC1.stableConstant (2*C)|
  have hK:0≤K:=add_nonneg (div_nonneg (zero_le_one.trans OriginalShortClockGeometry.rateConstant_spec.1) (by norm_num)) (abs_nonneg _)
  let D:=2*|B|+1
  have hD:0<D:=by dsimp only [D];positivity
  let w0:=min (1:ℝ) (d/2)/D
  have hw0:0<w0:=div_pos (lt_min zero_lt_one (half_pos hd)) hD
  filter_upwards [ReceiverComparisonMargins.comparison hq hw0 0,
    SourceComparisonShortClock.eventually_finite_schedule (ε:=min sEnt (d/(2*(K+1)))) hq hCs
      (lt_min he (div_pos hd (mul_pos (by norm_num) (by linarith only [hK]))))]
      with L hWidth hClock
  intro j m N hj T hT hSchedule
  have hShort:=hClock.2.2 j m N hj T hT hSchedule
  have hw:0≤ReferenceBox.width q L j:=add_nonneg (mul_nonneg (tau_pos q L j).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hε:0<epsilon q L j:=epsilon_pos (L_pos_of_log_eight_le hClock.1) q j
  have hOther:0≤(positionRatio q L j)^2+(eta q L j)^2/epsilon q L j:=by positivity
  have hW:ReferenceBox.width q L j≤w0:=by
    have h:=hWidth j
    simp only [pow_zero,one_mul] at h
    linarith only [h,hOther]
  have hWD:ReferenceBox.width q L j*D≤min (1:ℝ) (d/2):=(le_div_iff₀ hD).mp hW
  have hD1:1≤D:=by dsimp only [D];linarith only [abs_nonneg B]
  have hWone:ReferenceBox.width q L j≤1:=
    (le_mul_of_one_le_right hw hD1).trans (hWD.trans (min_le_left _ _))
  have hBW:2*|B| *ReferenceBox.width q L j≤d/2:=by
    have h:=hWD.trans (min_le_right _ _)
    dsimp only [D] at h
    nlinarith only [h,hw]
  have hS:0≤T/tau q L j:=div_nonneg hT (tau_pos q L j).le
  have hSk:(T/tau q L j)*K≤d/2:=by
    have hs:=hShort.trans_le (min_le_right _ _)
    have hMul: (T/tau q L j)*(2*(K+1))≤d:=
      ((le_div_iff₀ (by linarith only [hK] : 0<2*(K+1))).mp hs.le)
    nlinarith only [hMul,hS]
  exact ⟨hShort.trans_le (min_le_left _ _),hWone,by
    change (T/tau q L j)*K+2*|B| *ReferenceBox.width q L j≤d
    linarith only [hSk,hBW]⟩

/-- Every inactive lower receiver uses the SAME selected concentration
capability on its own native clock. The real early guard is proved from
its original tags; no late signed face or narrow quiet bound is assumed. -/
theorem eventually_on_original_lower
    {q B δ rn C c Cfr hStar sEnt Csched:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrnmax:rn≤1/16)
    (hC:1≤C) (hh:0<hStar) (he:0<sEnt) (hCs:0≤Csched):
    ∀ᶠL:ℝ in atTop,∀{ε η T:ℝ}{N:ℕ}{hq₀:1<q},
    ∀(degrees:Finset ℕ),QuietNumericalData q L B ε δ rn η (2*C) degrees→
    ∀(p:Parameters q L B N)(u:ℝ→VortexState)
      (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn C N eQ p→TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    LowerMatchingData q L B N p u eQ eT→
    SelectedCurrentConcentrationCapability q L B δ rn c C Cfr hStar sEnt N p u eQ eT→
    ∀(ψ:ℝ)(m:ℕ),m≤N→∀j:Fin (N+1),(j:ℕ)<m→
    0<T→T≤1→T≤Csched*(∑k∈Finset.Icc m N,tau q L k*(1+ell q L k))→
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (centers (μ 1 k))
    let macroR:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (fun _ t=>Z t+(R L k:Plane))
    let S:=T/tau q L j
    (∀t∈Icc (0:ℝ) T,∀k≤N,macroR k t≤δ*R L k)→
    (∀t∈Icc (0:ℝ) T,axes q L j (μ 1) t∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,core j t≤d q L j*(rn/2))→
    (∀t∈Icc (0:ℝ) T,(∑i:Fin 4,variance (μ 1 j i t))≤8*C*(a q L j)^2)→
    (∀t∈Ioo (0:ℝ) T,∀k∈(Finset.range (N+1)).erase (j:ℕ),∀i l:Fin 4,l≠i→
      c*d q L k+2*core k t≤‖centers (μ 1 k) i t-centers (μ 1 k) l t‖)→
    CurrentConcentrationData q L δ rn c C Cfr hStar sEnt 0 S j Ω μ ∧
    (∀s∈Icc (0:ℝ) S,
      |unstable q L j (μ 1) (time 0 (tau q L j) s)|≤min hStar (1/64) ∧
      |unstable q L j (μ 1) (time 0 (tau q L j) s)-unstable q L j (μ 0) (time 0 (tau q L j) s)|≤min hStar (1/64)) ∧
    ∀t∈Icc (0:ℝ) T,
      core j t<d q L j*(rn/2) ∧ macroR j t<δ*R L j ∧
      (∑i:Fin 4,variance (μ 1 j i t))<8*C*(a q L j)^2 ∧
      axes q L j (μ 1) t∈interior SourceQuietChartClosure.sourceBox:=by
  filter_upwards [eventually_early_margin (B:=B) (C:=C) hq hh he hCs] with L hMargin
  intro ε η T N hq₀ degrees hNum p u eQ eT hQ hTag hMatch hConc ψ m hm j hj hT hT1 hSched
  dsimp only
  intro hMacro hBox hCore hVar hGap
  let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let τ:=tau q L j
  let S:=T/τ
  let w:=ReferenceBox.width q L j
  let CV:=|HierarchySourceStableBoundC1.stableConstant (2*C)|
  let K:=OriginalShortClockGeometry.rateConstant/16+CV
  have hτ:0<τ:=tau_pos q L j
  have hS:0≤S:=div_nonneg hT.le hτ.le
  have hClock:(0:ℝ)+τ*S=T:=by dsimp only [S];rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hClock':(0:ℝ)+tau q L j*S=T:=hClock
  have hjN:(j:ℕ)<N:=hj.trans_le hm
  obtain ⟨hShort,hWone,hPay⟩:=hMargin j m N hj T hT.le hSched
  have hw:0≤w:=add_nonneg (mul_nonneg (tau_pos q L j).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hRate0:0≤K:=add_nonneg (div_nonneg (zero_le_one.trans OriginalShortClockGeometry.rateConstant_spec.1) (by norm_num)) (abs_nonneg _)
  have hK:OriginalShortClockGeometry.rateConstant/16+CV*w≤K:=by
    have h:=mul_le_mul_of_nonneg_left hWone (abs_nonneg (HierarchySourceStableBoundC1.stableConstant (2*C)))
    change CV*w≤CV*1 at h
    dsimp only [K];linarith only [h]
  have hInc:=unstable_increment hq hδ hδmax hrn hrnmax hC hT hT1 degrees hNum hQ hTag hMatch ψ j hjN
    hMacro hBox hCore hVar
  have hAll:∀s∈Icc (0:ℝ) S,
      |unstable q L j (μ 1) (time 0 τ s)|≤min hStar (1/64) ∧
      |unstable q L j (μ 1) (time 0 τ s)-unstable q L j (μ 0) (time 0 τ s)|≤min hStar (1/64):=by
    intro s hs
    obtain ⟨hI,hD⟩:=hInc s hs
    have hsk:s*(OriginalShortClockGeometry.rateConstant/16+CV*w)≤S*K:=
      (mul_le_mul_of_nonneg_left hK hs.1).trans (mul_le_mul_of_nonneg_right hs.2 hRate0)
    have hp:|p.val j|≤|B| *w:=
      (p.property j).trans (mul_le_mul_of_nonneg_right (le_abs_self B) hw)
    have hb:=abs_add_le (unstable q L j (μ 1) (time 0 τ s)-p.val j) (p.val j)
    rw [sub_add_cancel] at hb
    change S*K+2*|B| *w≤min hStar (1/64) at hPay
    change |unstable q L j (μ 1) (time 0 τ s)-p.val j|≤s*(OriginalShortClockGeometry.rateConstant/16+CV*w) at hI
    change |unstable q L j (μ 1) (time 0 τ s)-unstable q L j (μ 0) (time 0 τ s)|≤
      s*(OriginalShortClockGeometry.rateConstant/16+CV*w)+2*|B| *w at hD
    exact ⟨by nlinarith only [hb,hI,hsk,hp,hPay,mul_nonneg (abs_nonneg B) hw],
      by linarith only [hD,hsk,hPay]⟩
  have hSelected:=hConc ψ j hjN 0 S le_rfl hS (hClock.trans_le hT1) (by simp)
  have hCurrent:CurrentConcentrationData q L δ rn c C Cfr hStar sEnt 0 S j Ω μ:=by
    apply hSelected
    · simpa only [hClock'] using hMacro
    · simpa only [hClock'] using hBox
    · simpa only [hClock'] using hCore
    · simpa only [hClock'] using hVar
    · simpa only [hClock'] using hGap
    · intro s hs _
      exact ((hAll s hs).2.trans (min_le_left _ _)).trans (by linarith only [hh])
    · intro s hs
      exact False.elim (not_le_of_gt hShort (hs.1.trans hs.2))
    · intro hLate
      exact False.elim (not_le_of_gt hShort hLate)
  have hStrict:=SelectedCurrentStrictGeometry.on_original_tags hδ hrn hC le_rfl hS p (u 0) eT hTag ψ j
    (eQ p).vorticity (QuietHierarchyInitialCarrier.tag eQ p) (hClock.trans_le hT1) (by rw [hClock];exact hT) hCurrent
  refine ⟨hCurrent,hAll,?_⟩
  intro t ht
  have ht':t∈Icc (0:ℝ) (0+τ*S):=by simpa only [hClock] using ht
  have hhStrict:=hStrict.2.2.2.2 t ht'
  have hNative:t/τ∈Icc (0:ℝ) S:=⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
  have hAt:time 0 τ (t/τ)=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hU:|unstable q L j (μ 1) t|<1/16:=by
    have hu:=(hAll _ hNative).1.trans (min_le_right _ _)
    rw [hAt] at hu
    exact hu.trans_lt (by norm_num)
  refine ⟨hhStrict.2.1,hhStrict.2.2.2.1,hhStrict.2.2.2.2.2.1,?_⟩
  have hc:=SourceQuietChartPaths.coordinates (hBox t ht)
  apply SourceQuietChartInterior.mem_interior (hBox t ht)
  · exact hhStrict.2.2.2.2.2.2.1.trans (by norm_num)
  · rw [←hc.1]
    exact hU
  · rw [←hc.2.1]
    exact hhStrict.2.2.2.2.2.2.2.1.trans (by norm_num)
  · exact hhStrict.2.2.2.2.2.2.2.2.trans (by norm_num)

/-- On a common original stop the lower bootstrap guards jointly give
all lower strict improvements. Pair clearance is derived from the source
chart and the honest higher material geometry, not assumed as a result. -/
theorem eventually_on_original_family
    {q B δ rn ap C c Cfr hStar sEnt Csched:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrnmax:rn≤ap/64)
    (hapmax:ap≤1/2) (hc:c≤ap/4) (hC:1≤C) (hh:0<hStar) (he:0<sEnt) (hCs:0≤Csched):
    ∀ᶠL:ℝ in atTop,∀{ε η T:ℝ}{N:ℕ}{hq₀:1<q},
    ∀(degrees:Finset ℕ),QuietNumericalData q L B ε δ rn η (2*C) degrees→
    ∀(p:Parameters q L B N)(u:ℝ→VortexState)
      (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn C N eQ p→TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    LowerMatchingData q L B N p u eQ eT→
    SelectedCurrentConcentrationCapability q L B δ rn c C Cfr hStar sEnt N p u eQ eT→
    ∀(ψ:ℝ)(m:ℕ),m≤N→0<T→T≤1→T≤Csched*(∑k∈Finset.Icc m N,tau q L k*(1+ell q L k))→
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (centers (μ 1 k))
    let macroR:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (fun _ t=>Z t+(R L k:Plane))
    (∀t∈Icc (0:ℝ) T,∀k≤N,macroR k t≤δ*R L k)→
    (∀t∈Icc (0:ℝ) T,∀k≤m,axes q L k (μ 1) t∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k≤m,core k t≤d q L k*(rn/2))→
    (∀t∈Icc (0:ℝ) T,∀k<m,(∑i:Fin 4,variance (μ 1 k i t))≤8*C*(a q L k)^2)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,m<k→∀i l:Fin 4,l≠i→(ap/2)*d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) l t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,m<k→core k t≤d q L k*(ap/64))→
    ∀j:Fin (N+1),(j:ℕ)<m→
    CurrentConcentrationData q L δ rn c C Cfr hStar sEnt 0 (T/tau q L j) j Ω μ ∧
    (∀s∈Icc (0:ℝ) (T/tau q L j),
      |unstable q L j (μ 1) (time 0 (tau q L j) s)|≤min hStar (1/64) ∧
      |unstable q L j (μ 1) (time 0 (tau q L j) s)-unstable q L j (μ 0) (time 0 (tau q L j) s)|≤min hStar (1/64)) ∧
    ∀t∈Icc (0:ℝ) T,
      core j t<d q L j*(rn/2) ∧ macroR j t<δ*R L j ∧
      (∑i:Fin 4,variance (μ 1 j i t))<8*C*(a q L j)^2 ∧
      axes q L j (μ 1) t∈interior SourceQuietChartClosure.sourceBox:=by
  have hr:rn≤1/16:=by linarith only [hrnmax,hapmax]
  filter_upwards [eventually_on_original_lower (B:=B) (c:=c) (Cfr:=Cfr) hq hδ hδmax hrn hr hC hh he hCs] with L hLower
  intro ε η T N hq₀ degrees hNum p u eQ eT hQ hTag hMatch hConc ψ m hm hT hT1 hSched
  dsimp only
  intro hMacro hBox hCore hVar hHighGap hHighCore j hj
  have hGap:=OriginalFamilyCurrentPairGap.on_original_tags (n:=m) hδ.le hT1 hrn hrnmax hapmax hc p (u 0) hTag ψ
    hMacro hBox (fun t ht k hk=>(hCore t ht k hk).trans (mul_le_mul_of_nonneg_left (by linarith only [hrn] : rn/2≤rn) (d_pos q L k).le))
    hHighGap hHighCore
  exact hLower degrees hNum p u eQ eT hQ hTag hMatch hConc ψ m hm j hj hT hT1 hSched
    hMacro (fun t ht=>hBox t ht j hj.le) (fun t ht=>hCore t ht j hj.le) (fun t ht=>hVar t ht j hj)
    (fun t ht k hk i l hli=>hGap.2 t (Ioo_subset_Icc_self ht) k
      (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))) i l hli)

end EulerLean.Patch.OriginalLowerShortClockConcentration

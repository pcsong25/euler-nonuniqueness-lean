import EulerLean.Patch.OriginalPositiveCrossingContinuity
import EulerLean.Patch.ActualReceiverShapeBounds

/-! The positive derivative at a physical crossing, evaluated from the
original quiet and triggered hierarchy and their actual four monitors.
The loose tests can extend to the right of the crossing. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalPositiveFaceOnHistory
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchySourceCurrentWeightedDefectC1 MaterialCombinedGeometricStop
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology ENNReal

/-- One scale makes every original positive face transverse on the
interior of an available physical interval; all input jets are derived
from the original tags and their physical-zero disk moments. -/
theorem eventually_transverse {q B δ rn C hStar : ℝ} (hq : 3≤q) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hrn : 0<rn) (hrnmax : rn≤1/16) (hC : 1≤C) (hh : 0<hStar) :
    ∀ᶠ L : ℝ in atTop,∀ {ε η T : ℝ} {N : ℕ} {hq0 : 1<q},0<T → T≤1 →
    ∀ degrees : Finset ℕ,QuietNumericalData q L B ε δ rn η (2*C) degrees →
    ∀ (pquiet : Parameters q L B N) (u : ℝ→VortexState)
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ)),
    QuietData q L B δ rn C N eQ pquiet → TriggeredHierarchyEulerParameterFamily.TagData pquiet (u 0) eT →
    LowerMatchingData q L B N pquiet u eQ eT → ∀ (ψ : ℝ) (n : Fin (N+1)),(n:ℕ)<N →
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
    ∀ t∈Ioo (0:ℝ) T,physicalDifference q L n μ t=hStar →
      ∃ v : ℝ,HasDerivAt (physicalDifference q L n μ) v t ∧ (lambda/4*hStar)/τ≤v ∧
        0<v ∧ ∀ᶠ z in 𝓝[>] t,hStar<physicalDifference q L n μ z := by
  have hcvar : 0≤2*C := by linarith only [hC]
  obtain ⟨Cb,_,Cf,_,hPrice,hFace⟩ := OriginalPositiveCrossingContinuity.positive_faces (2*C) B hcvar
  filter_upwards [hPrice hq hh] with L hPriced
  intro ε η T N hq0 hT hEnd degrees hNumeric pquiet u eQ eT hQuiet hTagT hLower ψ n hn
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
  have hProb (h:Fin 2)(t:ℝ)(ht:t∈Icc (0:ℝ) T)(i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport ((hFlow h).inverse_at t ht)
      (hTr h n i t ht) (memLp_one_iff_integrable.mp ((hAll h).2.2.2.2.2.2.1 n hn.le i).1)
      ((hAll h).2.2.2.2.2.2.1 n hn.le i).2.2.1
  have hCenters (h:Fin 2)(t:ℝ)(ht:t∈Icc (0:ℝ) T)(i:Fin 4):centers (μ h n) i t∈
      Metric.closedBall (Z h t+(Scales.R L n:Plane)) (δ*Scales.R L n):=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hFlow h) (hTr h n i)
        ((hAll h).2.2.2.2.2.2.1 n hn.le i).1 t ht).1
      (hTop h t ht i) (hProb h t ht i).2.1
      ((hProb h t ht i).2.2.trans ((hAll h).2.2.2.2.2.2.1 n hn.le i).2.2.2.1)
      (mul_nonneg hδ.le (Scales.R_pos L n).le) (hMacro h t ht n hn.le i)).2.2
  have hQBounds (t:ℝ) (ht:t∈Icc (0:ℝ) T) := hQuiet.2.2.2.2.2.2.2.2.2.2 t (hTime t ht) n
  have hBox (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) : axes q L n (μ h) t∈SourceQuietChartClosure.sourceBox := by
    fin_cases h
    · exact interior_subset (hQBounds t ht).1
    · exact hBoxStop t ht
  have hPhase (h:Fin 2) := SourceQuietChartPaths.exists_phase (axes q L n (μ h)) (Icc (0:ℝ) T) (hBox h)
  choose Φ hΦ using hPhase
  let ν := fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let p := fun (h:Fin 2) s=>
    ((action q L n (μ h) (time 0 τ s),unstable q L n (μ h) (time 0 τ s),stable q L n (μ h) (time 0 τ s)),
      (Φ h (time 0 τ s),offset q L n (μ h) (time 0 τ s)))
  have hNativeTime (s:ℝ)(hs:s∈Icc (0:ℝ) (T/τ)):time 0 τ s∈Icc (0:ℝ) T:=by
    constructor
    · simp only [time,zero_add];exact mul_nonneg hτ.le hs.1
    · simp only [time,zero_add];simpa only [mul_comm] using (le_div_iff₀ hτ).mp hs.2
  have hAt (t:ℝ):time 0 τ (t/τ)=t:=by simp only [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hBounds (h:Fin 2)(s:ℝ)(hs:s∈Icc (0:ℝ) (T/τ)):
      |(p h s).1.1-1|≤1/16 ∧ |(p h s).1.2.1|≤1/16 ∧ |(p h s).1.2.2|≤1/16 ∧ ‖(p h s).2.2‖≤1/16:=by
    have hh := hΦ h _ (hNativeTime s hs)
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1⟩
  have hChart (h:Fin 2)(s:ℝ)(hs:s∈Icc (0:ℝ) (T/τ)):
      CenteredChart.axesCLM (fun i=>centers (ν h) i s)=FullChartSmooth.inverseTuple (p h s) :=
    (hΦ h _ (hNativeTime s hs)).2.2.2.2
  have hRadius (h:Fin 2)(t:ℝ)(ht:t∈Icc (0:ℝ) T):∀i,
      ‖centers (μ h n) i t-Vortex.centroid (centers (μ h n) 0 t) (centers (μ h n) 1 t)
        (centers (μ h n) 2 t) (centers (μ h n) 3 t)‖≤2*d:=by
    have hb := hΦ h t ht
    exact (SourceChartPhysicalRadiusC1.bound_at hd (μ h n · t) (hTop h t ht)
      (fun _=>Z h t+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n) (hMacro h t ht n hn.le)
      hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2).2
  have hVar (h:Fin 2)(t:ℝ)(ht:t∈Icc (0:ℝ) T):(∑i,variance (μ h n i t))≤4*(2*C)*(Scales.a q L n)^2:=by
    rw [show 4*(2*C)=8*C by ring]
    fin_cases h
    · exact (hQBounds t ht).2.2.2.le
    · exact hVariance t ht
  have hSupp (h:Fin 2)(s:ℝ)(hs:s∈Icc (0:ℝ) (T/τ))(i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers (ν h) i s) rn→ν h i s x=0:=by
    let t:=time 0 τ s
    have ht:=hNativeTime s hs
    have hcBound : SourceSupportRadiusContinuity.rawRadius (μ0 h n)
        (IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity (Ω h s))) (centers (μ h n)) t≤d*(rn/2) := by
      fin_cases h
      · exact (hQBounds t ht).2.1.le
      · exact hHalfCore t ht
    have hPhysical:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μ h n) i t) (d*(rn/2))→μ h n i t x=0:=
      (((hReg h n).2.2.2.2.1 t (hTime t ht) _ (mul_nonneg hd.le (half_pos hrn).le)).mp hcBound) i
    have hc:=(SourceCenteredCarrierScalingC1.properties hd (hTop h t ht i) (hMacro h t ht n hn.le i)).2.2.2.mp hPhysical
    filter_upwards [hc] with x hx hxOut
    exact hx (fun hin=>hxOut (Metric.closedBall_subset_ball (half_lt_self hrn) hin))
  have hDisk (h:Fin 2) (i:Fin 4):μ0 h n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      ((Scales.R L n:Plane)+d • CenteredGeometry.configuration 1 (pquiet.val n) 0 0 0 i):=by
    have hQ : QuietHierarchyInitialCarrier.initialTag q L B pquiet n i=ᵐ[volume]
        InitialClusterEnergy.translatedDensity (Scales.a q L n) ((Scales.R L n:Plane)+d • CenteredGeometry.configuration 1 (pquiet.val n) 0 0 0 i) := by
      apply Eventually.of_forall
      intro x
      simp only [QuietHierarchyInitialCarrier.initialTag,dif_pos hn.le,QuietHierarchyEulerParameterFamily.centers]
      rfl
    fin_cases h
    · exact hQ
    · change TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) ψ n i=ᵐ[volume] _
      rw [(hLower ψ n hn i).2.1]
      exact hQ
  have hUi := (pquiet.property n).trans (hNumeric.2.2.2.2.2.2.2.2.2.1 n).le
  have hRef (h:Fin 2) := TransportedCanonicalReference.bounds (q:=(3:ℝ))
    (M:=(eLpNorm (Ω0 h) 1 volume).toReal+(eLpNorm (Ω0 h) (ENNReal.ofReal 3) volume).toReal)
    zero_lt_one (by norm_num) (hAll h).1 (hAll h).2.1 (hAll h).2.2.1 (hAll h).2.2.2.1 le_rfl
  have hBoth := hFace hT hEnd hq hL hScale hδ hδmax hrn hrnmax hn.le (hNumeric.2.2.2.2.1 n)
    Ω Ω0 X Y hFlow hOmegaTr (fun h=>(hAll h).2.2.1) (fun h=>(hAll h).2.2.2.1) μ μ0 (fun h k _ i=>hTr h k i)
    (fun h=>(hAll h).2.2.2.2.1.eventuallyEq) (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.1) (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.1) (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.2.1)
    hMu Z (fun h=>(hRef h).1.continuous.continuousOn) hMacro hCenters hRadius hVar
    (fun _=>(Scales.R L n:Plane)) (fun _=>pquiet.val n) (fun _=>0) (fun _=>hUi) hDisk hSupp
    (fun h s=>(p h s).1.1) (fun h s=>(p h s).1.2.1) (fun h s=>(p h s).1.2.2) (fun h s=>(p h s).2.1) (fun h s=>(p h s).2.2)
    (fun h s hs=>(hBounds h s hs).1) (fun h s hs=>(hBounds h s hs).2.1)
    (fun h s hs=>(hBounds h s hs).2.2.1) (fun h s hs=>(hBounds h s hs).2.2.2) hChart
  have hOld := ActualReceiverShapeBounds.on_original_history hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacroStop hBoxStop hHalfCore hVariance
  intro t ht hD
  have hs : t/τ∈Ioo (0:ℝ) (T/τ) := ⟨div_pos ht.1 hτ,(div_lt_div_iff_of_pos_right hτ).mpr ht.2⟩
  have hdif : (p 1 (t/τ)).1.2.1-(p 0 (t/τ)).1.2.1=hStar := by
    change physicalDifference q L n μ (time 0 τ (t/τ))=hStar
    rw [hAt]
    exact hD
  have hqU : |(p 0 (t/τ)).1.2.1|≤|B| *ReferenceBox.width q L n := by
    change |unstable q L n (μ 0) (time 0 τ (t/τ))|≤_
    rw [hAt]
    exact (hOld.2.2 t (Ioo_subset_Icc_self ht)).2.2
  obtain ⟨_,hLo,_,hd',hv,hes⟩ := hBoth (t/τ) hs hStar hh hdif hqU (hPriced n).1 (hPriced n).2
  rw [hAt] at hd' hes
  exact ⟨_,hd',div_le_div_of_nonneg_right hLo hτ.le,hv,hes⟩

end EulerLean.Patch.OriginalPositiveFaceOnHistory

import EulerLean.Patch.HierarchyQuietSelectedCurrentConcentrationC1
import EulerLean.Patch.HierarchySourceWeightedRotationNumericalC1

/-!
SAME-selected numerical rotation query.  Only already-proved quiet,
triggered-tag and numeric packets are input.  All original flows/transports
and product ASM are genuinely restricted from physical zero to current T.
The provisional triggered8C variance remains an honest stopped query guard;
quiet variance, raw disks, actual moments and native geometry are derived.
No new factory, phase, scale, threshold, improved variance or allowance.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedRotationNumericalC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField ClusterCorrectedTransport CorrectedEnergyStatic
open CanonicalSpatialRescaling SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

def RotationNumericalData (q L Cquiet tin S : ℝ) (n : ℕ)
    (Ω : ℝ→Plane→ℝ) (μ : ℕ→Fin 4→ℝ→Plane→ℝ) : Prop :=
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let y := fun z i=>centers ν i z
    let A := fun z=>Intrinsic.A (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2
    let O := fun z=>τ*SourceActionRotationC0.rotation τ d (μ n) (time tin τ z)
    let I := fun z=>∑ i, CorrectedEnergyStatic.variance (ν i z)
    AbsolutelyContinuousOnInterval A 0 S ∧ AbsolutelyContinuousOnInterval O 0 S ∧
    Integrable (fun z=>|deriv O z|) ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
    ContinuousOn I (Icc (0 : ℝ) S) ∧
    (∀ z∈Icc (0 : ℝ) S,
      ‖(CenteredChart.axesCLM (y z)).2‖^2≤
        HierarchySourceMidpointScaleC1.offsetConstant (2*Cquiet)*(τ*Scales.h L^Scales.beta q) ∧
      I z≤8*Cquiet*(Scales.eta q L n)^2) ∧
    ∀ σ∈Icc (0 : ℝ) S, ∀ w : ℝ→ℝ, ContinuousOn w (Icc (0 : ℝ) σ) →
      (∀ z∈Icc (0 : ℝ) σ, 0≤w z) →
      AbsolutelyContinuousOnInterval O 0 σ ∧
      Integrable (fun z=>w z*|deriv O z|) ((volume : Measure ℝ).restrict (Icc 0 σ)) ∧
      Integrable (fun z=>w z*‖(CenteredChart.axesCLM (y z)).2‖^2) ((volume : Measure ℝ).restrict (Icc 0 σ)) ∧
      Integrable (fun z=>w z*I z) ((volume : Measure ℝ).restrict (Icc 0 σ)) ∧
      (∫ z in 0..σ, w z*|deriv O z|)≤
        384*(∫ z in 0..σ, w z*‖(CenteredChart.axesCLM (y z)).2‖^2)+
        (2304*τ*Scales.h L^Scales.beta q)*(∫ z in 0..σ, w z)+
        (24*(8192+256*(Scales.positionRatio q L n)^3))*(∫ z in 0..σ, w z*I z) ∧
      (∫ z in 0..σ, w z*|deriv O z|)≤
        4*HierarchySourceActionIntegralC1.actionConstant (2*Cquiet)*
          (τ*Scales.h L^Scales.beta q+(Scales.eta q L n)^2)*(∫ z in 0..σ, w z) ∧
      (∀ c : ℝ, 0<c → (∀ z∈Icc (0 : ℝ) σ, w z≤1) →
        (∫ z in 0..σ, w z*|deriv O z|)≤
          HierarchySourceBudgetSmallC1.remainderCoefficient (2*Cquiet) c*Scales.SourceErrorSmall.cost q L n)

theorem selected_rotation_query {q L B δ rn Cquiet ε ηQuiet : ℝ} {N : ℕ}
    {p : Parameters q L B N} {u : ℝ→VortexState} {hq₁ : 1<q}
    {eQ : ∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT : ∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hq : 3≤q) (hδ : 0<δ) (hδmax : δ≤1/64) (hrn : 0<rn) (hrnmax : rn≤1/16)
    (hCquiet : 0≤Cquiet) (degrees : Finset ℕ)
    (hNumeric : QuietNumericalData q L B ε δ rn ηQuiet (2*Cquiet) degrees)
    (hQuiet : QuietData q L B δ rn Cquiet N eQ p)
    (hTagT : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT) :
    ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀T:ℝ,0<T→T≤1→
    ∀tin S:ℝ,0≤tin→0≤S→tin+Scales.tau q L n*S≤T→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,(∑i:Fin 4,variance (μ 1 n i t))≤8*Cquiet*(Scales.a q L n)^2)→
    ∀h:Fin 2,RotationNumericalData q L Cquiet tin S n (Ω h) (μ h) := by
  classical
  dsimp only
  intro ψ n hn T hT hT1 tin S htin hS hEnd hMacroStop hBoxStop hCoreStop hVarStop
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let Ω0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyEulerParameterFamily.initial q L B p
    else TriggeredHierarchyInitialData.initial q L B p (u 0) ψ
  let X:=fun (h:Fin 2)=>if h=0 then (eQ p).flow else (eT ψ).flow
  let Y:=fun (h:Fin 2)=>if h=0 then (eQ p).inverseFlow else (eT ψ).inverseFlow
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let Z:=fun h=>TransportedCanonicalReference.reference 1 (Ω h)
  let ν:=fun h=>SourceNormalizationExteriorC1.components tin τ d (μ h n)
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hQP:=QuietHierarchyFiniteTagDataC1.properties hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 p
  have hTP:=TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTagT ψ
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
  have hReg (h:Fin 2) (k:Fin (N+1)):=CanonicalQuietStopMonitorsC1.properties zero_lt_one
    (Scales.d_pos q L k) (hAll h).1 (hAll h).2.1 (hAll h).2.2.1 (hAll h).2.2.2.1
    (μ h k) (μ0 h k) ((hAll h).2.2.2.2.2.1 k)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.2) (Scales.R L k:Plane)
  have hQData:=hQuiet.2.2.2.2.2.2.2.2.2.2
  have hPhysicalTime (t:ℝ) (ht:t∈Icc (0:ℝ) T) : t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hT1⟩
  have hf (h:Fin 2) : Flow.IsInvertibleRegularLagrangianFlowOn T
      (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h):=(hAll h).1.restrict hT.le hT1
  have hΩtrT (h:Fin 2) : Flow.ExactTransportOn T (Ω h) (Ω0 h) (X h):=(hAll h).2.1.restrict hT1
  have htrT (h:Fin 2) (k:ℕ) (_hk:k≤N) (i:Fin 4):Flow.ExactTransportOn T (μ h k i) (μ0 h k i) (X h):=
    ((hAll h).2.2.2.2.2.1 k i).restrict hT1
  have hμT (h:Fin 2) (k:ℕ) (hk:k≤N) (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ h k i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict
      ((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.2.2 hT1
  have hCarrier (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z h t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ h k i t x=0:=by
    let j:Fin (N+1):=⟨k,Nat.lt_succ_of_le hk⟩
    apply (((hReg h j).2.2.2.2.2.1 t (hPhysicalTime t ht) _
      (mul_nonneg hδ.le (Scales.R_pos L k).le)).mp ?_) i
    fin_cases h
    · exact (hQData t (hPhysicalTime t ht) j).2.2.1.le
    · exact hMacroStop t ht k hk
  have hBox (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T):CenteredChart.axesCLM
      (fun i=>center (density d 1 (μ h n i t)))∈SourceQuietChartClosure.sourceBox:=by
    fin_cases h
    · exact interior_subset (hQData t (hPhysicalTime t ht) n).1
    · exact hBoxStop t ht n le_rfl
  have hVar (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      (∑i:Fin 4,variance (μ h n i t))≤8*Cquiet*(Scales.a q L n)^2:=by
    fin_cases h
    · exact (hQData t (hPhysicalTime t ht) n).2.2.2.le
    · exact hVarStop t ht
  have hTopNow (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):MemLp (μ h n i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hf h) (htrT h n hn.le i)
      ((hAll h).2.2.2.2.2.2.1 n hn.le i).2.1 t ht).1
  have hCenters (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):
      centers (μ h n) i t∈Metric.closedBall (Z h t+(Scales.R L n:Plane)) (δ*Scales.R L n):=by
    have hp:=ActiveTransportTransfer.properties_of_original_transport ((hf h).inverse_at t ht)
      (htrT h n hn.le i t ht) (memLp_one_iff_integrable.mp ((hAll h).2.2.2.2.2.2.1 n hn.le i).1)
      ((hAll h).2.2.2.2.2.2.1 n hn.le i).2.2.1
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hf h) (htrT h n hn.le i)
        ((hAll h).2.2.2.2.2.2.1 n hn.le i).1 t ht).1
      (hTopNow h t ht i) hp.2.1 (hp.2.2.trans ((hAll h).2.2.2.2.2.2.1 n hn.le i).2.2.2.1)
      (mul_nonneg hδ.le (Scales.R_pos L n).le) (hCarrier h t ht n hn.le i)).2.2
  have hCoord (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      ∃A U V θ:ℝ,∃ξ:Plane,|A-1|≤1/16 ∧ |U|≤1/16 ∧ |V|≤1/16 ∧ ‖ξ‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density d 1 (μ h n i t)))=
        FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ)):=by
    obtain ⟨p0,hp,hξ,hchart⟩:=hBox h t ht
    refine ⟨p0.1.1,p0.1.2.1,p0.1.2.2,p0.2.1,p0.2.2,?_,?_,?_,hξ,hchart⟩
    · exact abs_le.mpr ⟨by linarith only [hp.1.1],by linarith only [hp.1.2]⟩
    · exact abs_le.mpr ⟨by linarith only [hp.2.1.1],hp.2.1.2⟩
    · exact abs_le.mpr ⟨by linarith only [hp.2.2.1],hp.2.2.2⟩
  have hRadius (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):
      ‖centers (μ h n) i t-Vortex.centroid (centers (μ h n) 0 t) (centers (μ h n) 1 t)
        (centers (μ h n) 2 t) (centers (μ h n) 3 t)‖≤2*d:=by
    obtain ⟨A,U,V,θ,ξ,hA,hU,hV,hξ,hchart⟩:=hCoord h t ht
    exact (SourceChartPhysicalRadiusC1.bound_at hd (fun i=>μ h n i t) (hTopNow h t ht)
      (fun _=>Z h t+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n) (hCarrier h t ht n hn.le)
      hA hU hV hξ hchart).2 i
  have hDisk (h:Fin 2) (i:Fin 4):μ0 h n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      ((Scales.R L n:Plane)+d • CenteredGeometry.configuration 1 (p.val n) 0 0 0 i):=by
    apply Eventually.of_forall
    intro x
    fin_cases h
    · change QuietHierarchyInitialCarrier.initialTag q L B p n i x=_
      simp only [QuietHierarchyInitialCarrier.initialTag,dif_pos hn.le,
        QuietHierarchyEulerParameterFamily.centers,TranslatedDiskLp.density,
        InitialClusterEnergy.translatedDensity,sub_eq_add_neg,d]
    · change TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ n i x=_
      simp only [TriggeredHierarchyFiniteTagDataC1.initialTag,dif_pos hn.le,
        TriggeredHierarchyInitialData.initialTag,TriggeredHierarchyInitialData.centers,if_neg hn.ne,
        QuietHierarchyEulerParameterFamily.radii,QuietHierarchyEulerParameterFamily.centers,
        TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg,d]
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) S):time tin τ s∈Icc (0:ℝ) T:=by
    constructor
    · exact add_nonneg htin (mul_nonneg hτ.le hs.1)
    · dsimp only [time]
      linarith only [mul_le_mul_of_nonneg_left hs.2 hτ.le,hEnd]
  have hCoreCarrier (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μ h n) i t) (d*rn)→μ h n i t x=0:=by
    apply (((hReg h n).2.2.2.2.1 t (hPhysicalTime t ht) _ (mul_nonneg hd.le hrn.le)).mp ?_) i
    fin_cases h
    · exact ((hQData t (hPhysicalTime t ht) n).2.1.le).trans
        (mul_le_mul_of_nonneg_left (half_le_self hrn.le) hd.le)
    · exact hCoreStop t ht n le_rfl
  have hOpenCore (h:Fin 2) (s:ℝ) (hs:s∈Ioo (0:ℝ) S) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers (ν h) i s) rn→ν h i s x=0:=by
    have ht:=hTime s (Ioo_subset_Icc_self hs)
    have hSmall:=(SourceCenteredCarrierScalingC1.properties (r:=rn) hd (hTopNow h _ ht i)
      (hCarrier h _ ht n hn.le i)).2.2.2.mp (hCoreCarrier h _ ht i)
    have hSphere:∀ᵐx∂(volume:Measure Plane),x∉Metric.sphere (centers (ν h) i s) rn:=by
      apply ae_iff.mpr
      have hSet:{x:Plane|¬x∉Metric.sphere (centers (ν h) i s) rn}=Metric.sphere (centers (ν h) i s) rn:=by ext x;simp
      rw [hSet]
      exact Measure.addHaar_sphere (volume:Measure Plane) (centers (ν h) i s) rn
    filter_upwards [hSmall,hSphere] with x hx hxs
    intro hout
    apply hx
    intro hclosed
    apply hxs
    rw [←Metric.closedBall_sdiff_ball]
    exact ⟨hclosed,hout⟩
  have hGeometry (h:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) S):
      let y:=fun i=>centers (ν h) i s
      let a:=CenteredChart.axesCLM y
      (1/2:ℝ)≤Intrinsic.A a.1.1 a.1.2 ∧ ‖a.1.1‖≤3/2 ∧ ‖a.1.2‖≤3/2 ∧ ‖a.2‖≤1/16 ∧
      3/4≤‖a.1.1-a.1.2‖ ∧ 3/4≤‖a.1.1+a.1.2‖ ∧
      (∀i j:Fin 4,j≠i→(1/2:ℝ)≤‖y i-y j‖):=by
    obtain ⟨A,U,V,θ,ξ,hA,hU,hV,hξ,hchart⟩:=hCoord h _ (hTime s hs)
    let y:=fun i=>centers (ν h) i s
    have hC:CenteredChart.axesCLM y=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ)):=hchart
    have hPair:=ChartBounds.fromSaddle_pair_bounds A U V θ hA hU hV
    have hAxes:=congrArg Prod.fst hC
    have hXi:=congrArg Prod.snd hC
    have hAct:= (SourceShapePathRegularity.coordinates_eq ((A,U,V),(θ,ξ))
      ⟨⟨by linarith only [(abs_le.mp hA).1],by linarith only [(abs_le.mp hA).2]⟩,
        ⟨by linarith only [(abs_le.mp hU).1],(abs_le.mp hU).2⟩,
        ⟨by linarith only [(abs_le.mp hV).1],(abs_le.mp hV).2⟩⟩ hC).1
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [hAct]
      linarith only [(abs_le.mp hA).1]
    · rw [hAxes];exact hPair.1
    · rw [hAxes];exact hPair.2.1
    · rw [hXi];exact hξ
    · rw [hAxes];exact hPair.2.2.2.2.1
    · rw [hAxes];exact hPair.2.2.2.2.2
    · intro i j hji
      have hRec:=OffsetErrors.configuration_reconstruction y
      have hi:=congrFun hRec i
      have hj:=congrFun hRec j
      rw [hC] at hi hj
      have he:y i-y j=CenteredGeometry.configuration A U V θ ξ i-CenteredGeometry.configuration A U V θ ξ j:=by
        rw [←hi,←hj]
        exact add_sub_add_left_eq_sub _ _ _
      rw [he]
      exact (CenteredGeometry.source_box_geometry A U V θ ξ hA hU hV hξ).2.2 i j hji.symm
  intro h
  dsimp only [RotationNumericalData]
  have hNum:=HierarchySourceWeightedRotationNumericalC1.weighted_numerical_prefix
    hT hq hNumeric.1 hNumeric.2.1 hδ hδmax hn.le hS htin hEnd
    (hf h) (hΩtrT h) (hAll h).2.2.1 (hAll h).2.2.2.1 (μ h) (μ0 h) (htrT h)
    (Eventually.of_forall (fun x=>congrFun (hAll h).2.2.2.2.1 x))
    (fun k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).1)
    (fun k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.1)
    (fun k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.1)
    (fun k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.1)
    (fun k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.2.1) (hμT h)
    hT1 hCquiet (Z h) (hCarrier h) (hCenters h) (hRadius h) (hVar h)
    (Scales.R L n:Plane) 1 (p.val n) 0 0 (hDisk h)
    (fun s hs=>(hGeometry h s hs).1)
  rcases hNum with ⟨hA,hO,hOI,hIC,hCap,hWeighted⟩
  refine ⟨hA,hO,hOI,hIC,hCap,?_⟩
  exact hWeighted rn hrn hrnmax (hNumeric.2.2.2.2.1 n) (hOpenCore h)
    (fun s hs=>(hGeometry h s (Ioo_subset_Icc_self hs)).2.2.2.2.2.2)
    (fun s hs=>(hGeometry h s (Ioo_subset_Icc_self hs)).2.1)
    (fun s hs=>(hGeometry h s (Ioo_subset_Icc_self hs)).2.2.1)
    (fun s hs=>(hGeometry h s (Ioo_subset_Icc_self hs)).2.2.2.1)
    (fun s hs=>(hGeometry h s (Ioo_subset_Icc_self hs)).2.2.2.2.1)
    (fun s hs=>(hGeometry h s (Ioo_subset_Icc_self hs)).2.2.2.2.2.1)

end EulerLean.Patch.HierarchyQuietSelectedRotationNumericalC1

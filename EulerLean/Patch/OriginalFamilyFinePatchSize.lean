import EulerLean.Patch.OriginalFamilyScaledOffset
import EulerLean.Patch.HierarchyVarianceFactorScaling
import EulerLean.Patch.SelectedFineTriangularWeightedRemainderC1

/-! Actual fine-patch size on the SAME original histories.
Source printed 23,(3.11); 53--54; 75,(7.1). The raw transports and honest
current geometry derive the true probability/moment/Hessian/error rows;
no selected family, temporal lift or variance cap is assumed or chosen.
The centroid-error assembly follows the public SourceShapeRateC1 proof. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFamilyFinePatchSizeHelper
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open SelectedFineTriangularWeightedRemainderHelper
open scoped ENNReal Topology

private theorem one_history {q L δ r t:ℝ} {n N:ℕ}
    (hq:3≤q) (hL:Real.log 8≤L) (hδ:0<δ) (hδmax:δ≤1/64)
    (hr:0<r) (hrmax:r≤1/16) (hn:n≤N)
    (hMargin:4*(Scales.d q L n*(2*r))<δ*Scales.R L n)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun z=>canonicalVelocity (Ω z)) X Y)
    (hΩtr:Flow.ExactTransportOn 1 Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀i,Flow.ExactTransportOn 1 (μ k i) (μ₀ k i) X)
    (hInit:Ω₀=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1:∀k≤N,∀i,MemLp (μ₀ k i) 1 volume)
    (hTop:∀k≤N,∀i,MemLp (μ₀ k i) ⊤ volume)
    (hpos:∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ k i x)
    (hmass:∀k≤N,∀i,(∫x:Plane,μ₀ k i x)=1)
    (hc:∀k≤N,∀i,HasCompactSupport (μ₀ k i))
    (hμ:∀k≤N,∀i,AEStronglyMeasurable (Function.uncurry (μ k i))
      (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane)))
    (ht:t∈Ioo (0:ℝ) 1) (Z:Plane)
    (hMacro:∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k i t x=0)
    (hBox:CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ n i t)))∈
      SourceQuietChartClosure.sourceBox)
    (hCore:∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centers (μ n) i t) (Scales.d q L n*(r/2))→μ n i t x=0):
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let u:=t/τ
    let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
    let un:=velocity 0 τ d (fun z=>canonicalVelocity (Ω z))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let H:=SourceExteriorNormIdentification.hessianNorm (2*(2*r)) (centers ν) Vn u
    let A:=∑i:Fin 4,variance (ν i u)
    let e:=fun i=>deriv (centroid (ν i)) u-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn u i
    (∀i,Integrable (fun x:Plane=>μ n i t x • x) volume ∧
      Integrable (fun x:Plane=>μ n i t x*‖x-center (μ n i t)‖^2) volume) ∧
    0≤H ∧ H≤256*(Scales.h L)^3 ∧ 0≤A ∧ ‖e‖≤(8192+H)*A:=by
  classical
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un:=velocity 0 τ d (fun z=>canonicalVelocity (Ω z))
  let Vp:=ClusterVarianceDynamics.exteriorField (fun i=>Scales.Gamma q L n*strength i) (μ n)
    (fun z=>canonicalVelocity (Ω z))
  let W:=velocity 0 τ d Vp
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let H:=SourceExteriorNormIdentification.hessianNorm (2*(2*r)) (centers ν) Vn u
  let A:=∑i:Fin 4,variance (ν i u)
  let e:=fun i=>deriv (centroid (ν i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn u i
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hTime:time 0 τ u=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have htC:t∈Icc (0:ℝ) 1:=Ioo_subset_Icc_self ht
  have hs:u∈Ioo (0:ℝ) (1/τ):=⟨div_pos ht.1 hτ,(div_lt_div_iff_of_pos_right hτ).mpr ht.2⟩
  have htN:time 0 τ u∈Icc (0:ℝ) 1:=by rwa [hTime]
  have hε (i:Fin 4):|strength i|=1:=by fin_cases i <;> norm_num [strength]
  have hTopNow (i:Fin 4):MemLp (μ n i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hn i) (hTop n hn i) t htC).1
  have hp (i:Fin 4):=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htC)
    (htr n hn i t htC) (memLp_one_iff_integrable.mp (h1 n hn i)) (hpos n hn i)
  have hFirst (i:Fin 4):=SourceProbabilityMoments.centroid hd (hTopNow i) (hMacro n hn i)
  have hSquare (i:Fin 4):=SourceProbabilityMoments.variance_and_twentyFourth hd (hTopNow i)
    (hMacro n hn i) (hp i).2.1
  have hMom (i:Fin 4):Integrable (fun x:Plane=>μ n i t x • x) volume ∧
      Integrable (fun x:Plane=>μ n i t x*‖x-center (μ n i t)‖^2) volume:=
    ⟨(hFirst i).1,(hSquare i).1⟩
  have hVar (i:Fin 4):0≤variance (ν i u):=by
    simpa only [ν,SourceNormalizationExteriorC1.components,hTime] using (hSquare i).2.2.2.2.1
  have hA:0≤A:=Finset.sum_nonneg fun i _=>hVar i
  have hCenters (i:Fin 4):centers (μ n) i t∈Metric.closedBall
      (Z+(Scales.R L n:Plane)) (δ*Scales.R L n):=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hn i) (h1 n hn i) t htC).1
      (hTopNow i) (hp i).2.1 ((hp i).2.2.trans (hmass n hn i))
      (mul_nonneg hδ.le (Scales.R_pos L n).le) (hMacro n hn i)).2.2
  have hSupp (i:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers ν i u) r→ν i u x=0:=by
    have hh:=((SourceCenteredCarrierScalingC1.properties (r:=r/2) hd (hTopNow i)
      (hMacro n hn i)).2.2.2).mp (hCore i)
    change ∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (center (ν i u)) r→ν i u x=0
    simp only [ν,SourceNormalizationExteriorC1.components,hTime]
    filter_upwards [hh] with x hx
    intro hout
    exact hx (fun hin=>hout (Metric.closedBall_subset_ball (half_lt_self hr) hin))
  have hChart:∃p:FullChartSmooth.Parameters,p.1∈smallSaddleBox ∧ ‖p.2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (ν i u))=FullChartSmooth.inverseTuple p:=by
    change ∃p:FullChartSmooth.Parameters,p.1∈smallSaddleBox ∧ ‖p.2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density d 1 (μ n i t)))=FullChartSmooth.inverseTuple p at hBox
    simpa only [ν,SourceNormalizationExteriorC1.components,hTime] using hBox
  obtain ⟨p,hSmall,hξ,hActual⟩:=hChart
  have hAp:|p.1.1-1|≤1/16:=abs_le.mpr ⟨by linarith only [hSmall.1.1],by linarith only [hSmall.1.2]⟩
  have hUp:|p.1.2.1|≤1/16:=abs_le.mpr ⟨by linarith only [hSmall.2.1.1],hSmall.2.1.2⟩
  have hVp:|p.1.2.2|≤1/16:=abs_le.mpr ⟨by linarith only [hSmall.2.2.1],hSmall.2.2.2⟩
  have hRec:=OffsetErrors.configuration_reconstruction (fun i=>center (ν i u))
  rw [hActual] at hRec
  have hGap (i j:Fin 4) (hij:j≠i):(1/2:ℝ)≤‖centers ν i u-centers ν j u‖:=by
    have hi:=congrFun hRec i
    have hj:=congrFun hRec j
    change Vortex.centroid (center (ν 0 u)) (center (ν 1 u)) (center (ν 2 u)) (center (ν 3 u))+
      FullChartSmooth.inverseConfiguration p i=center (ν i u) at hi
    change Vortex.centroid (center (ν 0 u)) (center (ν 1 u)) (center (ν 2 u)) (center (ν 3 u))+
      FullChartSmooth.inverseConfiguration p j=center (ν j u) at hj
    have he:centers ν i u-centers ν j u=FullChartSmooth.inverseConfiguration p i-
        FullChartSmooth.inverseConfiguration p j:=by
      change center (ν i u)-center (ν j u)=_
      rw [←hi,←hj]
      exact add_sub_add_left_eq_sub _ _ _
    rw [he]
    exact (CenteredGeometry.source_box_geometry p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
      hAp hUp hVp hξ).2.2 i j hij.symm
  let U:=Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)
  have hCurrent (k:ℕ) (hk:k≤N) (i:Fin 4):Integrable (μ k i t) volume:=
    memLp_one_iff_integrable.mp
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk i) (h1 k hk i) t htC).1
  have hPhysical:Vp (time 0 τ u)=HierarchyExteriorFiniteGradient.field q L N n strength
      (fun k i=>μ k i t):=by
    rw [hTime]
    funext x
    exact (HierarchyNormalizedSourceIdentificationC1.physical_exterior q L hn strength hflow hΩtr μ μ₀
      htr hInit h1 hTop t htC x).2.2
  have hSlice:ContDiffOn ℝ (⊤:ℕ∞) (Vp (time 0 τ u)) U:=by
    rw [hPhysical]
    exact (HierarchyExteriorSpatialRegularity.spatially_smooth hL hδ.le hδmax strength
      (fun k i=>μ k i t) Z hCurrent hMacro).1
  have hTube (i:Fin 4) (x:Plane)
      (hx:x∈Metric.closedBall (centers (μ n) i (time 0 τ u)) (d*(2*r))):x∈U:=by
    rw [hTime] at hx
    have htri:=dist_triangle x (centers (μ n) i t) (Z+(Scales.R L n:Plane))
    have hxc:=Metric.mem_closedBall.mp hx
    have hbc:=Metric.mem_closedBall.mp (hCenters i)
    change dist x (Z+(Scales.R L n:Plane))<2*δ*Scales.R L n
    nlinarith only [htri,hxc,hbc,hMargin,mul_pos hd hr]
  have hError:=SourceNormalizedCentroidErrorC1.bound_at (τ:=τ) zero_lt_one hd (Scales.Gamma_pos q L n)
    rfl (div_nonneg zero_le_one hτ.le) (by norm_num:0≤(0:ℝ))
    (by rw [zero_add,mul_div_cancel₀ _ hτ.ne']) hflow hΩtr hΩ1 hΩTop strength hε
    (μ n) (μ₀ n) (htr n hn) (h1 n hn) (hTop n hn) (hpos n hn) (hmass n hn) (hc n hn) (hμ n hn)
    u hs hr (by norm_num:0<(1/2:ℝ)) (by norm_num at hrmax ⊢;exact hrmax) hSupp hGap
    Metric.isOpen_ball hSlice hTube
  have hW:W u=Vn u:=funext fun x=>(hError.1 x).symm
  have hHN:SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) W u=
      SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn u:=by
    change (eLpNorm (fderiv ℝ (fderiv ℝ (W u))) ⊤ _).toReal=
      (eLpNorm (fderiv ℝ (fderiv ℝ (Vn u))) ⊤ _).toReal
    rw [hW]
  have hPoint (i:Fin 4):PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) W u i=
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn u i:=by
    simp only [PrescribedExteriorTransport.sourcePointVelocity,hW]
  have hH:=HierarchyNormalizedSourceHessianAt.bound_at hq hL hδ hδmax (by positivity:0<2*r) hn
    hMargin strength hε hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass 0 u htN Z
    (by change ∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
          x∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k i (time 0 τ u) x=0
        rw [hTime];exact hMacro)
    (by change ∀i,centers (μ n) i (time 0 τ u)∈Metric.closedBall
          (Z+(Scales.R L n:Plane)) (δ*Scales.R L n)
        rw [hTime];exact hCenters)
  have hHmono:SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn u≤H:=by
    apply ENNReal.toReal_mono hH.1.ne
    apply eLpNorm_mono_measure
    apply Measure.restrict_mono
    · intro x hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,Metric.ball_subset_ball (by linarith only [hr]) hi⟩
    · exact le_rfl
  have hE (i:Fin 4):‖e i‖≤(8192+H)*A:=by
    have hh:=(hError.2.2 i).2.2
    rw [hHN,hPoint] at hh
    have hi:variance (ν i u)≤A:=Finset.single_le_sum (fun j _=>hVar j) (Finset.mem_univ i)
    change ‖e i‖≤(256*(4:ℝ)/(1/2)^3)*A+
      SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn u*variance (ν i u) at hh
    norm_num only [show (256:ℝ)*4/(1/2)^3=8192 by norm_num] at hh
    calc
      _≤8192*A+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn u*variance (ν i u):=hh
      _≤8192*A+H*A:=add_le_add le_rfl (mul_le_mul hHmono hi (hVar i) hH.2.2.1)
      _=(8192+H)*A:=by ring
  exact ⟨hMom,hH.2.2.1,hH.2.2.2,hA,(pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg (by norm_num) hH.2.2.1) hA)).mpr hE⟩

private theorem bound_at {q L B δ rn CQ t:ℝ} {N:ℕ} {hq₁:1<q}
    (hq:3≤q) (hL:Real.log 8≤L) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hrnmax:rn≤1/16) (n:ℕ) (hn:n≤N)
    (hMargin:8*(Scales.d q L n*rn)<δ*Scales.R L n)
    (p:Parameters q L B N) (v:VortexState)
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p v ψ))
    (hQuiet:QuietData q L B δ rn CQ N eQ p)
    (hTagT:TriggeredHierarchyEulerParameterFamily.TagData p v eT) (ψ:ℝ)
    (ht:t∈Ioo (0:ℝ) 1) (ZT:Plane)
    (hMacroT:∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (ZT+(Scales.R L k:Plane)) (δ*Scales.R L k)→
        TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ k i t x=0)
    (hBoxT:CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1
      (TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ n i t)))∈SourceQuietChartClosure.sourceBox)
    (hCoreT:SourceSupportRadiusContinuity.rawRadius
      (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ n)
      (IntervalContinuousFlow.forward 1 (fun z=>canonicalVelocity ((eT ψ).vorticity z)))
      (centers (TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ n)) t≤Scales.d q L n*(rn/2)):
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ
    ActualFinePatchSizeData q L (2*rn) t n Ω μ:=by
  classical
  dsimp only
  let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ
  let μ₀:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let Ω₀:=fun h:Fin 2=>if h=0 then QuietHierarchyEulerParameterFamily.initial q L B p
    else TriggeredHierarchyInitialData.initial q L B p v ψ
  let X:=fun h:Fin 2=>if h=0 then (eQ p).flow else (eT ψ).flow
  let Y:=fun h:Fin 2=>if h=0 then (eQ p).inverseFlow else (eT ψ).inverseFlow
  let ZQ:=TransportedCanonicalReference.reference 1 (eQ p).vorticity
  let Z:=fun h:Fin 2=>if h=0 then ZQ t else ZT
  have htC:t∈Icc (0:ℝ) 1:=Ioo_subset_Icc_self ht
  have hQ:=QuietHierarchyFiniteTagDataC1.properties hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 p
  have hT:=TriggeredHierarchyFiniteTagDataC1.properties p v hTagT ψ
  have hProps (h:Fin 2):
      Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun z=>canonicalVelocity (Ω h z)) (X h) (Y h) ∧
      Flow.ExactTransportOn 1 (Ω h) (Ω₀ h) (X h) ∧ MemLp (Ω₀ h) 1 volume ∧ MemLp (Ω₀ h) ⊤ volume ∧
      Ω₀ h=HierarchyVelocitySplitting.density q L N strength (μ₀ h) ∧
      (∀k:ℕ,∀i:Fin 4,Flow.ExactTransportOn 1 (μ h k i) (μ₀ h k i) (X h)) ∧
      (∀k≤N,∀i:Fin 4,MemLp (μ₀ h k i) 1 volume ∧ MemLp (μ₀ h k i) ⊤ volume ∧
        (∀ᵐx∂(volume:Measure Plane),0≤μ₀ h k i x) ∧ (∫x:Plane,μ₀ h k i x)=1 ∧
        HasCompactSupport (μ₀ h k i) ∧ AEStronglyMeasurable (Function.uncurry (μ h k i))
          (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane))) ∧
      ∀k:ℕ,N<k→∀i:Fin 4,μ₀ h k i=0 ∧ μ h k i=0:=by
    fin_cases h
    · simpa [Ω,Ω₀,μ,μ₀,X,Y] using hQ
    · simpa [Ω,Ω₀,μ,μ₀,X,Y] using hT
  have hTags (h:Fin 2):= (hProps h).2.2.2.2.2.2.1
  have htr (h:Fin 2):= (hProps h).2.2.2.2.2.1
  have hRegular (h:Fin 2) (k:Fin (N+1)):=CanonicalQuietStopMonitorsC1.properties zero_lt_one
    (Scales.d_pos q L k) (hProps h).1 (hProps h).2.1 (hProps h).2.2.1 (hProps h).2.2.2.1
    (μ h k) (μ₀ h k) (htr h k)
    (fun i=>(hTags h k (Nat.le_of_lt_succ k.isLt) i).1)
    (fun i=>(hTags h k (Nat.le_of_lt_succ k.isLt) i).2.1)
    (fun i=>(hTags h k (Nat.le_of_lt_succ k.isLt) i).2.2.1)
    (fun i=>(hTags h k (Nat.le_of_lt_succ k.isLt) i).2.2.2.1)
    (fun i=>(hTags h k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.1)
    (fun i=>(hTags h k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.2) (Scales.R L k:Plane)
  have hQuietNow:=hQuiet.2.2.2.2.2.2.2.2.2.2 t htC
  let nf:Fin (N+1):=⟨n,Nat.lt_succ_of_le hn⟩
  have hMacroQ:∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (ZQ t+(Scales.R L k:Plane)) (δ*Scales.R L k)→
        QuietHierarchyInitialCarrier.tag eQ p k i t x=0:=by
    intro k hk i
    let kf:Fin (N+1):=⟨k,Nat.lt_succ_of_le hk⟩
    exact (((hRegular 0 kf).2.2.2.2.2.1 t htC (δ*Scales.R L k)
      (mul_nonneg hδ.le (Scales.R_pos L k).le)).mp (hQuietNow kf).2.2.1.le) i
  have hMacro (h:Fin 2):∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z h+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ h k i t x=0:=by
    fin_cases h
    · simpa [μ,Z] using hMacroQ
    · simpa [μ,Z] using hMacroT
  have hBox (h:Fin 2):CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))∈SourceQuietChartClosure.sourceBox:=by
    fin_cases h
    · exact interior_subset (hQuietNow nf).1
    · exact hBoxT
  have hCore (h:Fin 2):∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centers (μ h n) i t) (Scales.d q L n*(rn/2))→μ h n i t x=0:=by
    apply ((hRegular h nf).2.2.2.2.1 t htC (Scales.d q L n*(rn/2))
      (mul_nonneg (Scales.d_pos q L n).le (half_pos hrn).le)).mp
    fin_cases h
    · exact (hQuietNow nf).2.1.le
    · exact hCoreT
  have hActual (h:Fin 2):=one_history hq hL hδ hδmax hrn hrnmax hn
    (by nlinarith only [hMargin]) (hProps h).1 (hProps h).2.1 (hProps h).2.2.1 (hProps h).2.2.2.1
    (μ h) (μ₀ h) (fun k _ i=>htr h k i)
    (Eventually.of_forall fun x=>congrFun (hProps h).2.2.2.2.1 x)
    (fun k hk i=>(hTags h k hk i).1) (fun k hk i=>(hTags h k hk i).2.1)
    (fun k hk i=>(hTags h k hk i).2.2.1) (fun k hk i=>(hTags h k hk i).2.2.2.1)
    (fun k hk i=>(hTags h k hk i).2.2.2.2.1) (fun k hk i=>(hTags h k hk i).2.2.2.2.2)
    ht (Z h) (hMacro h) (hBox h) (hCore h)
  have hScale:=HierarchyVarianceFactorScaling.variance_factor_dilation q L n (fun h i=>μ h n i t)
    (fun h i=>((hActual h).1 i).1) (fun h i=>((hActual h).1 i).2)
  refine ⟨fun h=>(hActual h).2,?_⟩
  change (∑i:Fin 4,variance (density (Scales.d q L n) 1
      (μ 1 n i (time 0 (Scales.tau q L n) (t/Scales.tau q L n)))))+
    (∑i:Fin 4,variance (density (Scales.d q L n) 1
      (μ 0 n i (time 0 (Scales.tau q L n) (t/Scales.tau q L n)))))=
    (Scales.eta q L n)^2*HierarchyNthSourceGradientClock.varianceFactor q L n
      (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  rw [show time 0 (Scales.tau q L n) (t/Scales.tau q L n)=t by
    rw [time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L n).ne']]
  exact hScale.2

theorem exists_threshold {q δ rn:ℝ} (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hrnmax:rn≤1/16) (L₀:ℝ):
    ∃Lmin:ℝ,L₀≤Lmin ∧ ∀L:ℝ,Lmin≤L→Real.log 8≤L ∧
    ∀{B CQ t:ℝ} {N:ℕ} {hq₁:1<q},∀n:ℕ,n≤N→
    ∀(p:Parameters q L B N) (v:VortexState)
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p v ψ))
    (_hQuiet:QuietData q L B δ rn CQ N eQ p)
    (_hTagT:TriggeredHierarchyEulerParameterFamily.TagData p v eT) (ψ:ℝ)
    (_ht:t∈Ioo (0:ℝ) 1) (ZT:Plane)
    (_hMacroT:∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (ZT+(Scales.R L k:Plane)) (δ*Scales.R L k)→
        TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ k i t x=0)
    (_hBoxT:CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1
      (TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ n i t)))∈SourceQuietChartClosure.sourceBox)
    (_hCoreT:SourceSupportRadiusContinuity.rawRadius
      (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ n)
      (IntervalContinuousFlow.forward 1 (fun z=>canonicalVelocity ((eT ψ).vorticity z)))
      (centers (TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ n)) t≤Scales.d q L n*(rn/2)),
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ
    ActualFinePatchSizeData q L (2*rn) t n Ω μ:=by
  have hSmall:∀ᶠL:ℝ in atTop,Scales.h L*(8*rn)<δ:=by
    have ht:Tendsto (fun L:ℝ=>Scales.h L*(8*rn)) atTop (𝓝 0):=by
      simpa only [Scales.h,zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (8*rn)
    exact ht.eventually (gt_mem_nhds hδ)
  obtain ⟨A,hA⟩:=eventually_atTop.mp hSmall
  refine ⟨max L₀ (max A (Real.log 8)),le_max_left _ _,?_⟩
  intro L hLower
  have hL:Real.log 8≤L:=(le_max_right _ _).trans ((le_max_right _ _).trans hLower)
  have hLA:A≤L:=(le_max_left _ _).trans ((le_max_right _ _).trans hLower)
  refine ⟨hL,?_⟩
  intro B CQ t N hq₁ n hn p v eQ eT hQuiet hTagT ψ ht ZT hMacroT hBoxT hCoreT
  have hD:=NonselfCentroidBallSpatial.d_le_h_mul_radius hq (Scales.L_pos_of_log_eight_le hL).le n
  have hMargin:8*(Scales.d q L n*rn)<δ*Scales.R L n:=by
    have hs:=mul_lt_mul_of_pos_right (hA L hLA) (Scales.R_pos L n)
    have hd:=mul_le_mul_of_nonneg_right hD (by positivity:0≤8*rn)
    nlinarith only [hs,hd]
  exact bound_at hq hL hδ hδmax hrn hrnmax n hn hMargin p v eQ eT hQuiet hTagT ψ
    ht ZT hMacroT hBoxT hCoreT

end EulerLean.Patch.OriginalFamilyFinePatchSizeHelper

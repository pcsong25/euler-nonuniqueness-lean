import EulerLean.Patch.MaterialCombinedGeometricStop
import EulerLean.Patch.HierarchySourceStableBoundC1
import EulerLean.Vortex.SourceSaddleRateDifference
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Actual positive expanding faces and first-hit continuity.
Original physical histories and angle are retained. A stopped crossing
needs a genuine right geometry extension before using an interior jet. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalPositiveCrossingContinuity
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField
open CorrectedEnergyStatic ClusterCorrectedTransport SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

/-- Joint C0 of the actual global physical difference follows from the
original tagged moment theorem, even for an already-given angle family. -/
theorem joint_original_difference {q L B δ rn C:ℝ} {N:ℕ} {hq0:1<q}
    (hq:3≤q) (p:Parameters q L B N) (u:ℝ → VortexState)
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hQ:QuietData q L B δ rn C N eQ p)
    (hTag:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT) (k:Fin (N+1)):
    Continuous (fun z:ℝ×Icc (0:ℝ) 1=>
      MaterialCombinedGeometricStop.physicalDifference q L k
        (fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
          else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT z.1) z.2) := by
  let μQ := QuietHierarchyInitialCarrier.tag eQ p
  let μ0Q := QuietHierarchyInitialCarrier.initialTag q L B p
  let μT := fun ψ=>TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let yT := fun (z:ℝ×Icc (0:ℝ) 1) (i:Fin 4)=>
    (d q L k)⁻¹ • ∫x:Plane,TriggeredHierarchyEulerParameterFamily.tag p (u 0) eT z.1 (k,i) z.2 x •x
  have hk : (k:ℕ)≤N := Nat.le_of_lt_succ k.isLt
  have hYT : Continuous yT := by
    apply continuous_pi
    intro i
    simpa only [yT,Pi.smul_apply] using!
      (TriggeredHierarchyEulerParameterFamily.continuous_tag_moments (p:=p) (v:=u 0) hq eT (k,i)
        (show Continuous (fun x:Plane=>x) from continuous_id)).const_smul ((d q L k)⁻¹)
  have hNorm (ψ:ℝ) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (i:Fin 4):
      center (CanonicalSpatialRescaling.density (d q L k) 1 (μT ψ k i t))=
        yT (ψ,⟨t,ht⟩) i := by
    obtain ⟨hF,hΩ,h1,hTop,_,hTr,hP,_⟩ :=
      TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTag ψ
    have hReg := CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L k) hF hΩ h1 hTop
      (μT ψ k) (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ k) (hTr k)
      (fun i=>(hP k hk i).1) (fun i=>(hP k hk i).2.1) (fun i=>(hP k hk i).2.2.1)
      (fun i=>(hP k hk i).2.2.2.1) (fun i=>(hP k hk i).2.2.2.2.1)
      (fun i=>(hP k hk i).2.2.2.2.2) (R L k:Plane)
    have hm := hReg.2.2.2.2.2.2.2.2.1 t ht i
    simpa only [μT,yT,ClusterCorrectedTransport.centers,TransportMoment.centroid,
      TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hk,CorrectedEnergyStatic.center] using! hm.2.2
  have hT : Continuous (fun z:ℝ×Icc (0:ℝ) 1=>
      HierarchySourceCurrentWeightedDefectC1.unstable q L k (μT z.1) z.2) := by
    apply ((ContinuousUnstableObservable.continuous_value.comp continuous_fst).comp
      (CenteredChart.axesCLM.continuous.comp hYT)).congr
    intro z
    change ContinuousUnstableObservable.value (CenteredChart.axesCLM (yT z)).1=_
    congr 2
    exact congrArg CenteredChart.axesCLM (funext (fun i=>(hNorm z.1 z.2 z.2.2 i).symm))
  obtain ⟨hF,hΩ,h1,hTop,_,hTr,hP,_⟩ :=
    QuietHierarchyFiniteTagDataC1.properties hQ.2.1 hQ.2.2.2.2.2.2.2.2.1 p
  have hReg := CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L k) hF hΩ h1 hTop
    (μQ k) (μ0Q k) (hTr k) (fun i=>(hP k hk i).1) (fun i=>(hP k hk i).2.1)
    (fun i=>(hP k hk i).2.2.1) (fun i=>(hP k hk i).2.2.2.1)
    (fun i=>(hP k hk i).2.2.2.2.1) (fun i=>(hP k hk i).2.2.2.2.2) (R L k:Plane)
  have hγ := CenteredChart.axesCLM.continuous.comp_continuousOn hReg.2.2.2.2.2.2.2.2.2.1
  have hQC : Continuous (fun t:Icc (0:ℝ) 1=>
      HierarchySourceCurrentWeightedDefectC1.unstable q L k μQ t) :=
    continuousOn_iff_continuous_domRestrict.mp
      (ContinuousUnstableObservable.continuous_value.comp_continuousOn hγ.fst)
  simpa only [MaterialCombinedGeometricStop.physicalDifference,μT,μQ,if_pos rfl,
    if_neg (by decide : (1:Fin 2)≠0),ite_true] using! hT.sub (hQC.comp continuous_snd)


/-- Only value continuity and genuine local right escape are needed to
make a FIRST level time continuous; no derivative-path continuity. -/
theorem continuousAt_first_hit {P:Type*} [TopologicalSpace P] {T level:ℝ}
    {f:P → ℝ → ℝ} {hit:P → ℝ} (hF:Continuous (fun z:P×Icc (0:ℝ) T=>f z.1 z.2))
    (hHit:∀p,hit p∈Ioo (0:ℝ) T ∧ f p (hit p)=level ∧
      ∀s∈Ico (0:ℝ) (hit p),f p s<level) (p:P)
    (hEscape:∀ᶠs in 𝓝[>] (hit p),level<f p s):
    ContinuousAt hit p := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    by_cases hl0:l<0
    · exact Eventually.of_forall (fun q=>hl0.trans (hHit q).1.1)
    let K:Set (Icc (0:ℝ) T):={t|(t:ℝ)≤l}
    have hK:IsCompact K := (isClosed_le continuous_subtype_val continuous_const).isCompact
    have hNear:∀ᶠq in 𝓝 p,∀t∈K,f q t<level :=
      hK.eventually_forall_of_forall_eventually (fun t ht=>
        hF.continuousAt.eventually (gt_mem_nhds ((hHit p).2.2 t
          ⟨t.2.1,(show (t:ℝ)≤l from ht).trans_lt hl⟩)))
    filter_upwards [hNear] with q hq
    by_contra hn
    have hMem:(⟨hit q,(hHit q).1.1.le,(hHit q).1.2.le⟩:Icc (0:ℝ) T)∈K := not_lt.mp hn
    have hh:=hq _ hMem
    change f q (hit q)<level at hh
    rw [(hHit q).2.1] at hh
    exact (lt_irrefl level) hh
  · intro v hv
    have hLT:∀ᶠs in 𝓝[>] (hit p),s<min T v:=
      (eventually_lt_nhds (lt_min (hHit p).1.2 hv)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s,hgt,hsLT,hsGT⟩:=(hEscape.and (hLT.and self_mem_nhdsWithin)).exists
    have hsT:s∈Icc (0:ℝ) T:=⟨(hHit p).1.1.le.trans hsGT.le,(lt_min_iff.mp hsLT).1.le⟩
    have hFixed:Continuous (fun q:P=>f q s):=
      hF.comp (continuous_id.prodMk (continuous_const (y:=(⟨s,hsT⟩:Icc (0:ℝ) T))))
    filter_upwards [hFixed.continuousAt.eventually (lt_mem_nhds hgt)] with q hq
    have hh:hit q≤s := by
      by_contra hn
      exact (not_lt_of_gt hq) ((hHit q).2.2 s ⟨hsT.1,lt_of_not_ge hn⟩)
    exact hh.trans_lt (lt_min_iff.mp hsLT).2

/-- The positive actual derivative supplies the local strict escape
used above. This is a slope argument at one fixed original time. -/
private theorem right_escape {f:ℝ → ℝ} {t v:ℝ} (hd:HasDerivAt f v t) (hv:0<v):
    ∀ᶠs in 𝓝[>] t,f t<f s := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s:=Ici t))).mono_left
    (nhdsWithin_mono t (show Ioi t⊆Ici t\{t} from
      fun s hs=>⟨(show t<s from hs).le,by simpa only [mem_singleton_iff] using ne_of_gt (show t<s from hs)⟩))
  filter_upwards [hs.eventually (lt_mem_nhds hv),self_mem_nhdsWithin] with s hs hst
  rw [slope_def_field] at hs
  exact sub_pos.mp ((div_pos_iff.mp hs).resolve_right
    (fun h=>(not_lt.mpr (sub_pos.mpr hst).le) h.2)).1

/-- On the genuine reconstructed source chart the global physical
observable is exactly the native expanding difference. -/
private theorem physical_trace {q L v:ℝ} {n:ℕ}
    (μ:Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (A U V θ:Fin 2 → ℝ → ℝ) (ξ:Fin 2 → ℝ → Plane)
    (hA:∀h,|A h v-1|≤1/16) (hU:∀h,|U h v|≤1/16) (hV:∀h,|V h v|≤1/16)
    (hChart:∀h,CenteredChart.axesCLM (fun i=>centers
      (SourceNormalizationExteriorC1.components 0 (tau q L n) (d q L n) (μ h n)) i v)=
        FullChartSmooth.inverseTuple ((A h v,U h v,V h v),(θ h v,ξ h v))):
    MaterialCombinedGeometricStop.physicalDifference q L n μ (time 0 (tau q L n) v)=U 1 v-U 0 v := by
  have hEq(h:Fin 2):HierarchySourceCurrentWeightedDefectC1.unstable q L n (μ h) (time 0 (tau q L n) v)=U h v:=by
    have hAx:HierarchySourceCurrentWeightedDefectC1.axes q L n (μ h) (time 0 (tau q L n) v)=
        FullChartSmooth.inverseTuple ((A h v,U h v,V h v),(θ h v,ξ h v)):=by
      simpa only [HierarchySourceCurrentWeightedDefectC1.axes,ClusterCorrectedTransport.centers,
        SourceNormalizationExteriorC1.components,TransportMoment.centroid,CorrectedEnergyStatic.center] using hChart h
    have hp:(A h v,U h v,V h v)∈smallSaddleBox:=by
      refine ⟨?_,?_,?_⟩ <;> constructor <;>
        linarith only [(abs_le.mp (hA h)).1,(abs_le.mp (hA h)).2,
          (abs_le.mp (hU h)).1,(abs_le.mp (hU h)).2,(abs_le.mp (hV h)).1,(abs_le.mp (hV h)).2]
    change ContinuousUnstableObservable.value (HierarchySourceCurrentWeightedDefectC1.axes q L n (μ h) _).1=_
    rw [hAx]
    dsimp only [FullChartSmooth.inverseTuple]
    rw [ContinuousUnstableObservable.eq_actualU ((by norm_num:(1/4:ℝ)≤105/128).trans
      (ContinuousUnstableObservable.source_box_margin _ _ _ (θ h v) (hA h) (hU h) (hV h)))]
    exact (SourceShapePathRegularity.coordinates_eq
      ((A h v,U h v,V h v),(θ h v,ξ h v)) hp rfl).2.1
  exact congrArg₂ (fun a b:ℝ=>a-b) (hEq 1) (hEq 0)

/-- Genuine original transport and absolute source jets give the strict
positive difference derivative. The query is INTERIOR to the ordinary
geometric slab: a tested endpoint needs an honest right extension. -/
theorem positive_faces (Cvar B:ℝ) (hCvar:0≤Cvar):
    ∃Cb≥1,∃Cface>0,
    (∀{q hStar:ℝ},3≤q → 0<hStar → ∀ᶠL:ℝ in atTop,∀n:ℕ,
      Cb*|B| *ReferenceBox.width q L n≤1/16 ∧
      Cface*ReferenceBox.width q L n≤(lambda/4)*hStar) ∧
    ∀{T q L δ r:ℝ},0<T → T≤1 → 3≤q → Real.log 8≤L →
    Real.log 2≤3*Scales.alpha q*L → 0<δ → δ≤1/64 → 0<r → r≤1/16 →
    ∀{n N:ℕ},n≤N → 4*(d q L n*r)<δ*R L n →
    ∀(Ω:Fin 2 → ℝ → Plane → ℝ)(Ω0:Fin 2 → Plane → ℝ)(X Y:Fin 2 → ℝ → Plane → Plane),
    (∀h,Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h)) →
    (∀h,Flow.ExactTransportOn T (Ω h) (Ω0 h) (X h)) →
    (∀h,MemLp (Ω0 h) 1 volume) → (∀h,MemLp (Ω0 h) ⊤ volume) →
    ∀(μ:Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)(μ0:Fin 2 → ℕ → Fin 4 → Plane → ℝ),
    (∀h,∀k≤N,∀i,Flow.ExactTransportOn T (μ h k i) (μ0 h k i) (X h)) →
    (∀h,Ω0 h=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength (μ0 h)) →
    (∀h,∀k≤N,∀i,MemLp (μ0 h k i) 1 volume) →
    (∀h,∀k≤N,∀i,MemLp (μ0 h k i) ⊤ volume) →
    (∀h,∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x) →
    (∀h,∀k≤N,∀i,(∫x:Plane,μ0 h k i x)=1) →
    (∀h,∀k≤N,∀i,HasCompactSupport (μ0 h k i)) →
    (∀h,∀k≤N,∀i,AEStronglyMeasurable (Function.uncurry (μ h k i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))) →
    ∀Z:Fin 2 → ℝ → Plane,(∀h,ContinuousOn (Z h) (Icc (0:ℝ) T)) →
    (∀h,∀t∈Icc (0:ℝ) T,∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z h t+(R L k:Plane)) (δ*R L k) → μ h k i t x=0) →
    (∀h,∀t∈Icc (0:ℝ) T,∀i,centers (μ h n) i t∈
      Metric.closedBall (Z h t+(R L n:Plane)) (δ*R L n)) →
    (∀h,∀t∈Icc (0:ℝ) T,∀i,
      ‖centers (μ h n) i t-Vortex.centroid (centers (μ h n) 0 t) (centers (μ h n) 1 t)
        (centers (μ h n) 2 t) (centers (μ h n) 3 t)‖≤2*d q L n) →
    (∀h,∀t∈Icc (0:ℝ) T,(∑i,variance (μ h n i t))≤4*Cvar*(Scales.a q L n)^2) →
    ∀(C:Fin 2 → Plane)(Uinit θinit:Fin 2 → ℝ),(∀h,|Uinit h|≤1/16) →
    (∀h,∀i,μ0 h n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (C h+d q L n • CenteredGeometry.configuration 1 (Uinit h) 0 (θinit h) 0 i)) →
    let τ:=tau q L n
    let S:=T/τ
    let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ (d q L n) (μ h n)
    (∀h,∀s∈Icc (0:ℝ) S,∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers (ν h) i s) r → ν h i s x=0) →
    ∀(A U V θ:Fin 2 → ℝ → ℝ)(ξ:Fin 2 → ℝ → Plane),
    (∀h,∀s∈Icc (0:ℝ) S,|A h s-1|≤1/16) →
    (∀h,∀s∈Icc (0:ℝ) S,|U h s|≤1/16) →
    (∀h,∀s∈Icc (0:ℝ) S,|V h s|≤1/16) →
    (∀h,∀s∈Icc (0:ℝ) S,‖ξ h s‖≤1/16) →
    (∀h,∀s∈Icc (0:ℝ) S,CenteredChart.axesCLM (fun i=>centers (ν h) i s)=
      FullChartSmooth.inverseTuple ((A h s,U h s,V h s),(θ h s,ξ h s))) →
    ∀s∈Ioo (0:ℝ) S,∀hStar:ℝ,0<hStar → U 1 s-U 0 s=hStar →
    |U 0 s|≤|B| *ReferenceBox.width q L n →
    Cb*|B| *ReferenceBox.width q L n≤1/16 → Cface*ReferenceBox.width q L n≤(lambda/4)*hStar →
    let Δ:=fun v=>U 1 v-U 0 v
    HasDerivAt Δ (deriv Δ s) s ∧ (lambda/4)*hStar≤deriv Δ s ∧
      (∀ᶠv in 𝓝[>] s,hStar<Δ v) ∧
      HasDerivAt (MaterialCombinedGeometricStop.physicalDifference q L n μ)
        (deriv Δ s/τ) (time 0 τ s) ∧ 0<deriv Δ s/τ ∧
      (∀ᶠt in 𝓝[>] (time 0 τ s),hStar<MaterialCombinedGeometricStop.physicalDifference q L n μ t) := by
  obtain ⟨Cb,hCb,hCoeff⟩ := SourceSaddleRateDifference.exists_bound
  let CV:=HierarchySourceStableBoundC1.stableConstant Cvar
  let Cf:=2*|CV| +Cb*|B| +1
  have hCb0:0≤Cb := zero_le_one.trans hCb
  have hCf:0<Cf := by dsimp only [Cf];positivity
  refine ⟨Cb,hCb,Cf,hCf,?_,?_⟩
  · intro q hStar hq hh
    filter_upwards [ReferenceBox.eventually_all_small (B:=Cb*|B|) hq (mul_nonneg hCb0 (abs_nonneg B))
      (by norm_num : (0:ℝ)<1/16),ReferenceBox.eventually_all_small (B:=Cf) (ε:=(lambda/4)*hStar) hq hCf.le
      (mul_pos (div_pos Vortex.lambda_pos (by norm_num)) hh)] with L h1 h2
    exact fun n=>⟨(h1.2 n).le,(h2.2 n).le⟩
  intro T q L δ r hT hT1 hq hL hScale hδ hδmax hr hrmax n N hn hMargin
    Ω Ω0 X Y hFlow hTrΩ h1Ω hTopΩ μ μ0 hTr hInit h1 hTop hpos hmass hc hμ
    Z hZ hCar hCenters hRadius hVar C Uinit θinit hUi hDisk
  dsimp only
  let τ:=tau q L n
  let S:=T/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ (d q L n) (μ h n)
  have hτ:=tau_pos q L n
  have hS:0≤S:=div_nonneg hT.le hτ.le
  have hEnd:(0:ℝ)+τ*S=T:=by dsimp only [S];rw [mul_div_cancel₀ _ hτ.ne',zero_add]
  intro hSupp A U V θ ξ hA hU hV hξ hChart s hs hStar hh hFace hQuiet hCoeffSmall hSmall
  have hBounds (h:Fin 2) := HierarchySourceStableBoundC1.bound hT hT1 hq hL hScale hδ hδmax hCvar
    hr hrmax hn hMargin (hFlow h) (hTrΩ h) (h1Ω h) (hTopΩ h) (μ h) (μ0 h)
    (hTr h) (hInit h) (h1 h) (hTop h) (hpos h) (hmass h) (hc h) (hμ h)
    (Z h) (hZ h) (hCar h) (hCenters h) (hRadius h) (hVar h)
    (C h) (Uinit h) (θinit h) (hUi h) (hDisk h) (hSupp h)
    (A h) (U h) (V h) (θ h) (ξ h) (hA h) (hU h) (hV h) (hξ h) (hChart h)
  let p:=fun h:Fin 2=>(A h s,U h s,V h s)
  have hsC:=Ioo_subset_Icc_self hs
  have hp(h:Fin 2):p h∈smallSaddleBox:=by
    refine ⟨?_,?_,?_⟩ <;> constructor <;>
      linarith only [(abs_le.mp (hA h s hsC)).1,(abs_le.mp (hA h s hsC)).2,
        (abs_le.mp (hU h s hsC)).1,(abs_le.mp (hU h s hsC)).2,
        (abs_le.mp (hV h s hsC)).1,(abs_le.mp (hV h s hsC)).2]
  have hJets(h:Fin 2):HasDerivAt (U h) (deriv (U h) s) s:=by
    have hD := (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).2 hT hq hL hScale hδ hδmax
      hn hS (by norm_num : (0:ℝ)≤0) hEnd.le (hFlow h) (hTrΩ h) (h1Ω h) (hTopΩ h)
      (μ h) (μ0 h) (hTr h) (hInit h) (h1 h) (hTop h) (hpos h) (hmass h) (hc h) (hμ h)
      (A h) (U h) (V h) (θ h) (ξ h) (hA h) (hU h) (hV h) (hξ h) (hChart h)
    have ht:time 0 τ s∈Icc (0:ℝ) T:=⟨by
      change 0≤0+τ*s
      exact add_nonneg le_rfl (mul_nonneg hτ.le hs.1.le),by
      change 0+τ*s≤T
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsC.2 hτ.le)).trans_eq hEnd⟩
    have hSep(i j:Fin 4)(hij:j≠i):(1/2:ℝ)≤‖centers (ν h) i s-centers (ν h) j s‖:=by
      have hRec:=OffsetErrors.configuration_reconstruction (fun i=>centers (ν h) i s)
      rw [hChart h s hsC] at hRec
      have he:centers (ν h) i s-centers (ν h) j s=
          CenteredGeometry.configuration (A h s) (U h s) (V h s) (θ h s) (ξ h s) i-
          CenteredGeometry.configuration (A h s) (U h s) (V h s) (θ h s) (ξ h s) j:=by
        rw [←congrFun hRec i,←congrFun hRec j];exact add_sub_add_left_eq_sub _ _ _
      rw [he]
      exact (CenteredGeometry.source_box_geometry _ _ _ _ _ (hA h s hsC) (hU h s hsC) (hV h s hsC) (hξ h s hsC)).2.2 i j hij.symm
    obtain ⟨AD,UD,VD,_,hUD,_,_⟩:=hD.2.2.2 s hs (Z h (time 0 τ s)) (hCar h _ ht) (hCenters h _ ht)
      r (1/2) hr (by norm_num) (by norm_num at hrmax ⊢;exact hrmax) hMargin (hSupp h s hsC) hSep
    rw [hUD.deriv];exact hUD
  let w:=ReferenceBox.width q L n
  let res:=fun h:Fin 2=>deriv (U h) s-coordinateRate (p h)*U h s
  have hw:0≤w:=by
    exact add_nonneg (mul_nonneg (tau_pos q L n).le (Real.rpow_pos_of_pos (h_pos L) _).le) (sq_nonneg _)
  have hRes(h:Fin 2):|res h|≤|CV| *w:=by
    obtain ⟨_,_,_,_,_,_,hRate,_,_,_⟩:=hBounds h
    have hb:=hRate s hs
    have hUres:|res h|≤CV*w:=by
      dsimp only [res,p,CV,w,ReferenceBox.width] at *
      linarith only [hb,abs_nonneg (deriv (A h) s),abs_nonneg (deriv (V h) s+coordinateRate (A h s,U h s,V h s)*V h s)]
    exact hUres.trans (mul_le_mul_of_nonneg_right (le_abs_self CV) hw)
  have hcBound := (hCoeff (p 1) (hp 1) (p 0) (hp 0)).2.1
  have hLow := (hCoeff (p 1) (hp 1) (p 0) (hp 0)).2.2.2
    ((mul_le_mul_of_nonneg_left hQuiet hCb0).trans (by simpa only [mul_assoc] using hCoeffSmall))
  let cross:=U 0 s*(SourceSaddleRateDifference.coefficientV (p 1) (p 0)*(V 1 s-V 0 s)+
    SourceSaddleRateDifference.coefficientA (p 1) (p 0)*(A 1 s-A 0 s))
  have hDA:|A 1 s-A 0 s|≤1:=by
    have he:A 1 s-A 0 s=(A 1 s-1)-(A 0 s-1):=by ring
    rw [he]
    exact (abs_sub _ _).trans ((add_le_add (hA 1 s hsC) (hA 0 s hsC)).trans (by norm_num))
  have hDV:|V 1 s-V 0 s|≤1:=(abs_sub _ _).trans
    ((add_le_add (hV 1 s hsC) (hV 0 s hsC)).trans (by norm_num))
  have hCross:|cross|≤Cb*|B| *w:=by
    have hc:|SourceSaddleRateDifference.coefficientV (p 1) (p 0)*(V 1 s-V 0 s)+
        SourceSaddleRateDifference.coefficientA (p 1) (p 0)*(A 1 s-A 0 s)|≤Cb:=by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      have hh:=add_le_add (mul_le_of_le_one_right (abs_nonneg (SourceSaddleRateDifference.coefficientV (p 1) (p 0))) hDV)
        (mul_le_of_le_one_right (abs_nonneg (SourceSaddleRateDifference.coefficientA (p 1) (p 0))) hDA)
      exact hh.trans (by linarith only [hcBound,abs_nonneg (SourceSaddleRateDifference.coefficientU (p 1) (p 0))])
    dsimp only [cross]
    rw [abs_mul]
    exact (mul_le_mul hQuiet hc (abs_nonneg _) (mul_nonneg (abs_nonneg B) hw)).trans_eq (by ring)
  let Δ:=fun v=>U 1 v-U 0 v
  have hDeriv:HasDerivAt Δ (deriv (U 1) s-deriv (U 0) s) s:=(hJets 1).sub (hJets 0)
  have hIdentity:deriv Δ s=SourceSaddleRateDifference.effectiveRate (p 1) (p 0)*hStar+cross+res 1-res 0:=by
    have hi:=SourceSaddleRateDifference.expanding_difference (hp 1) (hp 0)
    change coordinateRate (p 1)*U 1 s-coordinateRate (p 0)*U 0 s=
      SourceSaddleRateDifference.effectiveRate (p 1) (p 0)*(U 1 s-U 0 s)+cross at hi
    rw [hFace] at hi
    rw [hDeriv.deriv]
    dsimp only [res]
    linarith only [hi]
  have hLower:(lambda/4)*hStar≤deriv Δ s:=by
    have hLin:=mul_le_mul_of_nonneg_right hLow hh.le
    have hr1:=(abs_le.mp (hRes 1)).1
    have hr0:=(abs_le.mp (hRes 0)).2
    have hc:=(abs_le.mp hCross).1
    have hwf:(2*|CV| +Cb*|B|)*w≤Cf*w:=mul_le_mul_of_nonneg_right (by dsimp only [Cf];linarith) hw
    change Cf*w≤(lambda/4)*hStar at hSmall
    rw [hIdentity]
    nlinarith only [hLin,hr1,hr0,hc,hwf,hSmall]
  have hPositive:0<deriv Δ s:=(mul_pos (div_pos Vortex.lambda_pos (by norm_num)) hh).trans_le hLower
  have hd:HasDerivAt Δ (deriv Δ s) s:=hDeriv.congr_deriv hDeriv.deriv.symm
  have hNativeEscape : ∀ᶠv in 𝓝[>] s,hStar<Δ v:=by
    have he:=right_escape hd hPositive
    have hf:Δ s=hStar:=hFace
    rw [hf] at he
    exact he
  let D:=MaterialCombinedGeometricStop.physicalDifference q L n μ
  have hTrace (v:ℝ) (hv:v∈Icc (0:ℝ) S):D (time 0 τ v)=Δ v:=
    physical_trace μ A U V θ ξ (fun h=>hA h v hv) (fun h=>hU h v hv)
      (fun h=>hV h v hv) (fun h=>hChart h v hv)
  have hNative : HasDerivAt (fun v=>D (time 0 τ v)) (deriv Δ s) s:=by
    apply hd.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with v hv
    exact hTrace v hv
  have hTime:(time 0 τ s)/τ=s:=by
    apply (div_eq_iff hτ.ne').mpr
    dsimp only [time];ring
  have hNative' : HasDerivAt (fun v=>D (time 0 τ v)) (deriv Δ s) ((time 0 τ s)/τ):=by
    rw [hTime];exact hNative
  have hPhysical : HasDerivAt D (deriv Δ s/τ) (time 0 τ s):=by
    have he:=hNative'.comp (time 0 τ s) ((hasDerivAt_id (time 0 τ s)).div_const τ)
    have hFun:(fun x:ℝ=>D (τ*(x/τ)))=D:=by
      funext x
      rw [mul_div_cancel₀ x hτ.ne']
    simpa only [Function.comp_def,id_eq,time,zero_add,mul_one_div,hFun] using he
  refine ⟨hd,hLower,hNativeEscape,hPhysical,div_pos hPositive hτ,?_⟩
  have hPhysFace:D (time 0 τ s)=hStar:=(hTrace s hsC).trans hFace
  have hEscape:=right_escape hPhysical (div_pos hPositive hτ)
  rw [hPhysFace] at hEscape
  exact hEscape

end EulerLean.Patch.OriginalPositiveCrossingContinuity

import EulerLean.Patch.OriginalReceiverAngularIntegral
import EulerLean.Patch.OriginalJointTaggedConfiguration
import Mathlib.Topology.Homotopy.Lifting

/-! A joint real lift of the SAME original phase on a varying physical
prefix. Physical zero fixes the real lift; arbitrary older chart witnesses
are reconciled only through their exact circle value. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalJointCanonicalPhase
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open FullChartSmooth Reconstruction SourceCommonPhasePaths
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

private theorem joint_of_circle {X : Type*} [TopologicalSpace X]
    (θ : X → unitInterval → ℝ)
    (hExp : Continuous (fun z : unitInterval×X=>Circle.exp (θ z.2 z.1)))
    (hZero : Continuous (fun x=>θ x 0))
    (hCurve : ∀ x,Continuous (θ x)) :
    Continuous (fun z : unitInterval×X=>θ z.2 z.1) := by
  exact Circle.isCoveringMap_exp.isLocalHomeomorph.continuous_lift
    Circle.isCoveringMap_exp.isSeparatedMap ⟨_,hExp⟩ rfl hZero hCurve

private theorem exp_eq_of_chart {A U V θ φ : ℝ} {ξ : Plane} (hA : 0<A)
    (h : inverseTuple ((A,U,V),(θ,ξ))=inverseTuple ((A,U,V),(φ,ξ))) :
    Circle.exp θ=Circle.exp φ := by
  let b := (fromSaddle A U V 0).1
  have hb : b≠0 := by
    change (positiveRadius A (inverseRadius A ((U+V)/2)):ℂ)*
      phase (0+inverseAngle ((U+V)/2) ((V-U)/2)/2)≠0
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (positiveRadius_pos _ _ hA).ne') (Complex.exp_ne_zero _)
  have hθ := congrArg Prod.fst (fromSaddle_orientation_shift A U V 0 θ)
  have hφ := congrArg Prod.fst (fromSaddle_orientation_shift A U V 0 φ)
  have he := congrArg (fun p : AxesOffset=>p.1.1) h
  change (fromSaddle A U V θ).1=(fromSaddle A U V φ).1 at he
  simp only [zero_add] at hθ hφ
  rw [hθ,hφ] at he
  apply Circle.coe_injective
  simpa only [Circle.coe_exp,phase,mul_comm Complex.I] using mul_right_cancel₀ hb he

private theorem joint_chart_phase {X : Type*} [TopologicalSpace X]
    (γ : unitInterval×X → AxesOffset) (hγ : Continuous γ)
    (hBox : ∀ z,γ z∈SourceQuietChartClosure.sourceBox)
    (θ : X → unitInterval → ℝ)
    (hZero : Continuous (fun x=>θ x 0)) (hCurve : ∀ x,Continuous (θ x))
    (hChart : ∀ z,γ z=inverseTuple ((Intrinsic.A (γ z).1.1 (γ z).1.2,
      ContinuousUnstableObservable.value (γ z).1,CanonicalQuietStopMonitorsC1.stableValue (γ z).1),
        (θ z.2 z.1,(γ z).2))) : Continuous (fun z : unitInterval×X=>θ z.2 z.1) := by
  let A := fun z=>Intrinsic.A (γ z).1.1 (γ z).1.2
  let U := fun z=>ContinuousUnstableObservable.value (γ z).1
  let V := fun z=>CanonicalQuietStopMonitorsC1.stableValue (γ z).1
  let p : unitInterval×X → Parameters := fun z=>((A z,U z,V z),(0,(γ z).2))
  have hA : Continuous A := by
    dsimp only [A,Intrinsic.A]
    fun_prop
  have hU : Continuous U := ContinuousUnstableObservable.continuous_value.comp hγ.fst
  have hV : Continuous V := ContinuousUnstableObservable.continuous_value.comp
    (hγ.fst.fst.prodMk hγ.fst.snd.neg)
  have hp : Continuous p := (hA.prodMk (hU.prodMk hV)).prodMk (continuous_const.prodMk hγ.snd)
  have hCaps (z : unitInterval×X) : (A z,U z,V z)∈smallSaddleBox := by
    obtain ⟨_,_,hA,hU,hV,_,_⟩ := SourceQuietChartPaths.coordinates (hBox z)
    refine ⟨?_,?_,?_⟩
    · constructor <;> linarith only [(abs_le.mp hA).1,(abs_le.mp hA).2]
    · simpa only [mem_Icc,neg_div] using abs_le.mp hU
    · simpa only [mem_Icc,neg_div] using abs_le.mp hV
  have hAp (z : unitInterval×X) : 0<A z := by
    have hh := (hCaps z).1.1
    change 15/16≤A z at hh
    linarith only [hh]
  let b := fun z=>(inverseTuple (p z)).1.1
  have hb : Continuous b := ((FullChartSmooth.contDiffOn_inverseTuple.continuousOn.comp_continuous hp
    (fun z=>⟨smallSaddleBox_subset_inverseSaddleDomain (hCaps z),mem_univ _⟩)).fst).fst
  have hb0 (z : unitInterval×X) : b z≠0 := by
    change (positiveRadius (A z) (inverseRadius (A z) ((U z+V z)/2)):ℂ)*
      phase (0+inverseAngle ((U z+V z)/2) ((V z-U z)/2)/2)≠0
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (positiveRadius_pos _ _ (hAp z)).ne') (Complex.exp_ne_zero _)
  have hPolar (z : unitInterval×X) : (γ z).1.1=(Circle.exp (θ z.2 z.1):ℂ)*b z := by
    have hh := congrArg Prod.fst (fromSaddle_orientation_shift (A z) (U z) (V z) 0 (θ z.2 z.1))
    have hc := congrArg (fun p : AxesOffset=>p.1.1) (hChart z)
    change (γ z).1.1=(fromSaddle (A z) (U z) (V z) (θ z.2 z.1)).1 at hc
    rw [hc]
    change (fromSaddle (A z) (U z) (V z) (θ z.2 z.1)).1=
      (Circle.exp (θ z.2 z.1):ℂ)*(fromSaddle (A z) (U z) (V z) 0).1
    simpa only [zero_add,Circle.coe_exp,phase,mul_comm Complex.I] using hh
  have hExpC : Continuous (fun z : unitInterval×X=>(Circle.exp (θ z.2 z.1):ℂ)) := by
    apply (hγ.fst.fst.div hb hb0).congr
    intro z
    change (γ z).1.1/b z=(Circle.exp (θ z.2 z.1):ℂ)
    rw [hPolar z,mul_div_cancel_right₀ _ (hb0 z)]
  have hExp : Continuous (fun z : unitInterval×X=>Circle.exp (θ z.2 z.1)) :=
    continuous_induced_rng.mpr hExpC
  exact joint_of_circle θ hExp hZero hCurve

/-- Joint continuity of an anchored actual chart lift, without asking for
joint derivatives or continuity of the old pointwise chart witnesses. -/
theorem continuous_on_original {X : Type*} [TopologicalSpace X]
    {q L B : ℝ} {N : ℕ} {hq0 : 1<q} (hq : 3≤q)
    (p : QuietHierarchyEulerParameterFamily.Parameters q L B N) (v : VortexState)
    {e : ∀ ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p v e) (n : Fin (N+1))
    (ψ H : X→ℝ) (hψ : Continuous ψ) (hH : Continuous H)
    (hH0 : ∀x,0≤H x) (hH1 : ∀x,H x≤1) (θ : X→ℝ→ℝ)
    (hθ0 : Continuous (fun x=>θ x 0))
    (hθ : ∀x,ContinuousOn (θ x) (Icc (0:ℝ) (H x/Scales.tau q L n)))
    (hBox : ∀x,∀t∈Icc (0:ℝ) (H x),
      axes q L n (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x)) t∈SourceQuietChartClosure.sourceBox)
    (hChart : ∀x,∀s∈Icc (0:ℝ) (H x/Scales.tau q L n),
      let g:=axes q L n (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x))
        (time 0 (Scales.tau q L n) s)
      g=inverseTuple ((Intrinsic.A g.1.1 g.1.2,ActualSaddle.U g.1.1 g.1.2,ActualSaddle.V g.1.1 g.1.2),
        (θ x s,g.2))) :
    Continuous (fun z : unitInterval×X=>θ z.2 ((H z.2/Scales.tau q L n)*(z.1:ℝ))) := by
  let τ:=Scales.tau q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  let tt : unitInterval×X→Icc (0:ℝ) 1:=fun z=>⟨H z.2*(z.1:ℝ),
    mul_nonneg (hH0 _) z.1.2.1,
    (mul_le_of_le_one_right (hH0 _) z.1.2.2).trans (hH1 _)⟩
  have ht : Continuous tt:= (hH.comp continuous_snd).mul continuous_fst.subtype_val |>.subtype_mk _
  let γ : unitInterval×X→AxesOffset:=fun z=>
    axes q L n (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ z.2)) (tt z)
  have hγ:Continuous γ:= by
    have hc:=OriginalJointTaggedConfiguration.continuous_centers hq p v hTag n
    have hh:=hc.comp ((hψ.comp continuous_snd).prodMk ht)
    change Continuous (fun z : unitInterval×X=>CenteredChart.axesCLM
      (fun i=>CorrectedEnergyStatic.center (CanonicalSpatialRescaling.density (Scales.d q L n) 1
        (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ z.2) n i (tt z)))))
    exact CenteredChart.axesCLM.continuous.comp hh
  have hNative (z : unitInterval×X) : (H z.2/τ)*(z.1:ℝ)∈Icc (0:ℝ) (H z.2/τ):=
    ⟨mul_nonneg (div_nonneg (hH0 _) hτ.le) z.1.2.1,
      mul_le_of_le_one_right (div_nonneg (hH0 _) hτ.le) z.1.2.2⟩
  have hClock (z : unitInterval×X) : time 0 τ ((H z.2/τ)*(z.1:ℝ))=tt z:=by
    change 0+τ*((H z.2/τ)*(z.1:ℝ))=H z.2*(z.1:ℝ)
    field_simp [ne_of_gt hτ]
    ring
  apply joint_chart_phase γ hγ (fun z=>hBox z.2 _ ⟨mul_nonneg (hH0 _) z.1.2.1,
    mul_le_of_le_one_right (hH0 _) z.1.2.2⟩)
    (fun x s=>θ x ((H x/τ)*(s:ℝ))) ?_ ?_ ?_
  · simpa using hθ0
  · intro x
    exact (hθ x).comp_continuous ((continuous_const.mul continuous_subtype_val))
      (fun s=>hNative (s,x))
  · intro z
    have hc:=hChart z.2 _ (hNative z)
    dsimp only at hc
    rw [hClock z] at hc
    obtain ⟨hU,hV,_⟩:=SourceQuietChartPaths.coordinates (hBox z.2 _
      ⟨mul_nonneg (hH0 _) z.1.2.1,mul_le_of_le_one_right (hH0 _) z.1.2.2⟩)
    change ContinuousUnstableObservable.value (γ z).1=ActualSaddle.U (γ z).1.1 (γ z).1.2 at hU
    change CanonicalQuietStopMonitorsC1.stableValue (γ z).1=ActualSaddle.V (γ z).1.1 (γ z).1.2 at hV
    change γ z=inverseTuple ((Intrinsic.A (γ z).1.1 (γ z).1.2,
      ActualSaddle.U (γ z).1.1 (γ z).1.2,ActualSaddle.V (γ z).1.1 (γ z).1.2),
        (θ z.2 ((H z.2/τ)*(z.1:ℝ)),(γ z).2)) at hc
    simpa only [hU,hV] using hc

/-- The existing genuine angular estimate, with a jointly continuous real
lift on a continuously varying physical prefix of the SAME original family. -/
theorem exists_bound {X : Type*} [TopologicalSpace X] : ∃ Cphase:ℝ,0<Cphase ∧
    ∀ {q L B δ rn C ε η : ℝ} (_hq : 3≤q) (_hδ : 0<δ) (_hδmax : δ≤1/64)
    (_hrn : 0<rn) (_hrnmax : rn≤1/16) (_hC : 1≤C)
    (degrees : Finset ℕ) (_hNumeric : QuietNumericalData q L B ε δ rn η (2*C) degrees)
    {N : ℕ} {hq0 : 1<q}
    {eQ : ∀ p:QuietHierarchyEulerParameterFamily.Parameters q L B N,
      LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet : QuietHierarchyEulerParameterFamily.Parameters q L B N} {u : ℝ→VortexState}
    {eT : ∀ ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ)}
    (_hQuiet : QuietData q L B δ rn C N eQ pquiet)
    (_hTagT : TriggeredHierarchyEulerParameterFamily.TagData pquiet (u 0) eT)
    (_hLower : LowerMatchingData q L B N pquiet u eQ eT)
    (ψ H : X→ℝ) (_hψ : Continuous ψ) (_hH : Continuous H)
    (_hH0 : ∀x,0<H x) (_hH1 : ∀x,H x≤1) (n : Fin (N+1)) (_hn : (n:ℕ)<N),
    let τ:=Scales.tau q L n
    let d:=Scales.d q L n
    let μ:=fun x=>TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT (ψ x)
    let μ0:=fun x=>TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) (ψ x)
    let F:=fun x=>IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT (ψ x)).vorticity t))
    let Z:=fun x=>TransportedCanonicalReference.reference 1 ((eT (ψ x)).vorticity)
    (∀x,∀t∈Icc (0:ℝ) (H x),∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 x k) (F x)
      (fun _ t=>Z x t+(Scales.R L k:Plane)) t≤δ*Scales.R L k) →
    (∀x,∀t∈Icc (0:ℝ) (H x),axes q L n (μ x) t∈SourceQuietChartClosure.sourceBox) →
    (∀x,∀t∈Icc (0:ℝ) (H x),SourceSupportRadiusContinuity.rawRadius (μ0 x n) (F x)
      (ClusterCorrectedTransport.centers (μ x n)) t≤d*(rn/2)) →
    (∀x,∀t∈Icc (0:ℝ) (H x),(∑i:Fin 4,CorrectedEnergyStatic.variance (μ x n i t))≤8*C*(Scales.a q L n)^2) →
    let S:=fun x=>H x/τ
    let γ:=fun x s=>axes q L n (μ x) (time 0 τ s)
    let A:=fun x s=>Intrinsic.A (γ x s).1.1 (γ x s).1.2
    let U:=fun x s=>ActualSaddle.U (γ x s).1.1 (γ x s).1.2
    let V:=fun x s=>ActualSaddle.V (γ x s).1.1 (γ x s).1.2
    let ξ:=fun x s=>(γ x s).2
    let price:=fun x=>(|HierarchySourceStableBoundC1.stableConstant (2*C)| +
        |HierarchySourceActionIntegralC1.actionConstant (2*C)| *S x)*Scales.ReferenceBox.width q L n+
      (|HierarchySourceMidpointScaleC1.offsetConstant (2*C)| *Scales.h L^(3*Scales.beta q)*
        Scales.R L n^(9*Scales.alpha q)+Scales.h L^Scales.beta q)*τ+
      (4*(2*C)*(8192+256))*(Scales.eta q L n)^2
    ∃θ:X→ℝ→ℝ,
      (∀x,AbsolutelyContinuousOnInterval (θ x) 0 (S x) ∧ ContinuousOn (θ x) (Icc (0:ℝ) (S x)) ∧
        θ x 0=0 ∧
        (∀s∈Icc (0:ℝ) (S x),γ x s=inverseTuple ((A x s,U x s,V x s),(θ x s,ξ x s))) ∧
        let R:=fun s=>θ x s+s-PhasePrimitive.P (U x s)
        AbsolutelyContinuousOnInterval (U x) 0 (S x) ∧ AbsolutelyContinuousOnInterval R 0 (S x) ∧
        IntervalIntegrable (fun s=>|deriv R s|) volume 0 (S x) ∧
        ∀s∈Icc (0:ℝ) (S x),
          (∫v in 0..s,|deriv R v|)≤Cphase*price x*s ∧ |R s-R 0|≤Cphase*price x*s) ∧
      Continuous (fun z : unitInterval×X=>θ z.2 (S z.2*(z.1:ℝ))) ∧
      Continuous (fun x=>θ x (S x)) ∧
      (∀x,∀s∈Icc (0:ℝ) (S x),∀φ:ℝ,
        γ x s=inverseTuple ((A x s,U x s,V x s),(φ,ξ x s)) →
        Circle.exp φ=Circle.exp (θ x s)) := by
  obtain ⟨Cphase,hCphase,hBound⟩:=OriginalReceiverAngularIntegral.exists_bound
  refine ⟨Cphase,hCphase,?_⟩
  intro q L B δ rn C ε η hq hδ hδmax hrn hrnmax hC degrees hNumeric
    N hq0 eQ pquiet u eT hQuiet hTagT hLower ψ H hψ hH hH0 hH1 n hn
  dsimp only
  intro hMacro hBox hCore hVar
  classical
  have hEach (x:X):=hBound hq hδ hδmax hrn hrnmax hC (hH0 x) (hH1 x)
    degrees hNumeric hQuiet hTagT hLower (ψ x) n hn
    (hMacro x) (hBox x) (hCore x) (hVar x)
  choose θ hθ using hEach
  refine ⟨θ,hθ,?_,?_,?_⟩
  · exact continuous_on_original hq pquiet (u 0) hTagT n ψ H hψ hH
      (fun x=>(hH0 x).le) hH1 θ
      (show Continuous (fun x=>θ x 0) from continuous_const.congr (fun x=>(hθ x).2.2.1.symm))
      (fun x=>(hθ x).2.1) hBox (fun x=>(hθ x).2.2.2.1)
  · have hj:=continuous_on_original hq pquiet (u 0) hTagT n ψ H hψ hH
      (fun x=>(hH0 x).le) hH1 θ
      (show Continuous (fun x=>θ x 0) from continuous_const.congr (fun x=>(hθ x).2.2.1.symm))
      (fun x=>(hθ x).2.1) hBox (fun x=>(hθ x).2.2.2.1)
    apply (hj.comp (continuous_const.prodMk continuous_id :
      Continuous (fun x:X=>((1:unitInterval),x)))).congr
    intro x
    change θ x ((H x/Scales.tau q L n)*1)=θ x (H x/Scales.tau q L n)
    rw [mul_one]
  · intro x s hs φ hφ
    have hb:=hBox x (time 0 (Scales.tau q L n) s) ?_
    · obtain ⟨_,_,hA,_⟩:=SourceQuietChartPaths.coordinates hb
      have hAp:0<Intrinsic.A (axes q L n
          (TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT (ψ x))
            (time 0 (Scales.tau q L n) s)).1.1
          (axes q L n (TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT (ψ x))
            (time 0 (Scales.tau q L n) s)).1.2:=by linarith only [(abs_le.mp hA).1]
      exact exp_eq_of_chart hAp (hφ.symm.trans ((hθ x).2.2.2.1 s hs))
    · dsimp only [time]
      constructor
      · exact add_nonneg le_rfl (mul_nonneg (Scales.tau_pos q L n).le hs.1)
      · have hτ:=Scales.tau_pos q L n
        have hh: s≤H x/Scales.tau q L n:=hs.2
        linarith only [(le_div_iff₀ hτ).mp hh]


/-- Continuous physical section queries use the unchanged phase, including
zero and the varying right endpoint. This is composition, not retuning. -/
theorem continuous_at_section {X : Type*} [TopologicalSpace X]
    {τ : ℝ} (hτ : τ≠0) (H t : X→ℝ) (hH : Continuous H) (ht : Continuous t)
    (hH0 : ∀x,0<H x) (ht0 : ∀x,0≤t x) (htH : ∀x,t x≤H x)
    (θ : X→ℝ→ℝ)
    (hLift : Continuous (fun z : unitInterval×X=>θ z.2 ((H z.2/τ)*(z.1:ℝ)))) :
    Continuous (fun x=>θ x (t x/τ)) := by
  let a : X→unitInterval:=fun x=>⟨t x/H x,div_nonneg (ht0 x) (hH0 x).le,
    (div_le_one (hH0 x)).mpr (htH x)⟩
  have ha : Continuous a := (ht.div hH (fun x=>(hH0 x).ne')).subtype_mk _
  apply (hLift.comp (ha.prodMk continuous_id)).congr
  intro x
  change θ x ((H x/τ)*(t x/H x))=θ x (t x/τ)
  congr 1
  field_simp [hτ,(hH0 x).ne']

/-- Real equality requires continuity and the SAME physical-zero anchor.
Unanchored or discontinuous prefix witnesses are only circle-valued equal. -/
theorem anchored_eq {S : ℝ} (hS : 0≤S) {φ θ : ℝ→ℝ}
    (hφ : ContinuousOn φ (Icc (0:ℝ) S)) (hθ : ContinuousOn θ (Icc (0:ℝ) S))
    (hExp : ∀s∈Icc (0:ℝ) S,Circle.exp (φ s)=Circle.exp (θ s)) (hZero : φ 0=θ 0) :
    EqOn φ θ (Icc (0:ℝ) S) := by
  exact Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc hφ hθ
    hExp ⟨le_rfl,hS⟩ hZero

end EulerLean.Patch.OriginalJointCanonicalPhase

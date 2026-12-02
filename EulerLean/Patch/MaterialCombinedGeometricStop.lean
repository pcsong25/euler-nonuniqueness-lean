import EulerLean.Patch.MaterialGeometricFirstExit
import EulerLean.Patch.ReceiverFineWeightedIntegral

/-! A genuine joint physical stop, before either signed expanding face. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialCombinedGeometricStop
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open MaterialGeometricFirstExit ClusterCorrectedTransport CanonicalSpatialRescaling
open HierarchyQuietSelectedTriggeredInitializationC1 SourceNormalizationJetsC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology ENNReal

/-- A proved first level or the available horizon, with strict geometry.
Both signs remain possible; no signed analytic supplier is included. -/
def Stopped {J:Type*} (Rc Rm Rv:J→ℝ) (core macroR var:J→ℝ→ℝ)
    (γ:J→ℝ→FullChartSmooth.AxesOffset) (D:ℝ→ℝ) (te H hStar S:ℝ):Prop:=
  (∀t∈Icc te S,Strict Rc Rm Rv core macroR var γ t) ∧
  (∀t∈Ico te S,|D t|<hStar) ∧ (∀t∈Icc te S,|D t|≤hStar) ∧
  ((S=H ∧ |D S|<hStar) ∨ (te<S ∧ (D S=hStar ∨ D S= -hStar)))

/-- The joint stop is constructed before using the endpoint improvement.
There is no bound on D past that stop. -/
theorem first_stop {J:Type*}[Finite J][Nonempty J]{te H hStar:ℝ}(hteH:te≤H)
    (Rc Rm Rv:J→ℝ)(core macroR var:J→ℝ→ℝ)(γ:J→ℝ→FullChartSmooth.AxesOffset)(D:ℝ→ℝ)
    (hc:∀j,ContinuousOn (core j) (Icc te H)) (hm:∀j,ContinuousOn (macroR j) (Icc te H))
    (hv:∀j,ContinuousOn (var j) (Icc te H)) (hγ:∀j,ContinuousOn (γ j) (Icc te H))
    (hD:ContinuousOn D (Icc te H))(hEntry:Strict Rc Rm Rv core macroR var γ te)
    (hDentry:|D te|<hStar)
    (hImprove:∀S∈Ioc te H,(∀t∈Icc te S,Weak Rc Rm Rv core macroR var γ t)→
      (∀t∈Icc te S,|D t|≤hStar)→Strict Rc Rm Rv core macroR var γ S):
    ∃S∈Icc te H,Stopped Rc Rm Rv core macroR var γ D te H hStar S:=by
  classical
  let j₀:J:=Classical.choice inferInstance
  let Rc':Option J→ℝ:=fun j=>j.elim hStar Rc
  let Rm':Option J→ℝ:=fun j=>j.elim 1 Rm
  let Rv':Option J→ℝ:=fun j=>j.elim 1 Rv
  let core':Option J→ℝ→ℝ:=fun j t=>j.elim |D t| (fun k=>core k t)
  let macro':Option J→ℝ→ℝ:=fun j t=>j.elim 0 (fun k=>macroR k t)
  let var':Option J→ℝ→ℝ:=fun j t=>j.elim 0 (fun k=>var k t)
  let γ':Option J→ℝ→FullChartSmooth.AxesOffset:=fun j t=>j.elim (γ j₀ te) (fun k=>γ k t)
  have hs (t:ℝ):Strict Rc' Rm' Rv' core' macro' var' γ' t↔
      Strict Rc Rm Rv core macroR var γ t ∧ |D t|<hStar:=by
    constructor
    · intro h;exact ⟨fun j=>h (some j),(h none).1⟩
    · rintro ⟨h,hDt⟩ j
      cases j with
      | none=>exact ⟨hDt,by norm_num [macro',Rm'],by norm_num [var',Rv'],(hEntry j₀).2.2.2⟩
      | some j=>exact h j
  have hw (t:ℝ):Weak Rc' Rm' Rv' core' macro' var' γ' t↔
      Weak Rc Rm Rv core macroR var γ t ∧ |D t|≤hStar:=by
    constructor
    · intro h;exact ⟨fun j=>h (some j),(h none).1⟩
    · rintro ⟨h,hDt⟩ j
      cases j with
      | none=>exact ⟨hDt,by norm_num [macro',Rm'],by norm_num [var',Rv'],interior_subset (hEntry j₀).2.2.2⟩
      | some j=>exact h j
  have hC:∀j,ContinuousOn (core' j) (Icc te H):=by
    intro j;cases j with
    | none=>exact hD.abs
    | some j=>exact hc j
  have hM:∀j,ContinuousOn (macro' j) (Icc te H):=by
    intro j;cases j with
    | none=>exact continuousOn_const
    | some j=>exact hm j
  have hV:∀j,ContinuousOn (var' j) (Icc te H):=by
    intro j;cases j with
    | none=>exact continuousOn_const
    | some j=>exact hv j
  have hG:∀j,ContinuousOn (γ' j) (Icc te H):=by
    intro j;cases j with
    | none=>exact continuousOn_const
    | some j=>exact hγ j
  by_cases hBad:∃t∈Icc te H,¬Strict Rc' Rm' Rv' core' macro' var' γ' t
  · obtain ⟨S,hS,hNot,hPast,hWeak⟩:=MaterialGeometricFirstExit.first_exit hteH Rc' Rm' Rv' core' macro' var' γ'
      hC hM hV hG ((hs te).mpr ⟨hEntry,hDentry⟩) hBad
    have hGeo (t:ℝ)(ht:t∈Icc te S):Weak Rc Rm Rv core macroR var γ t:=((hw t).mp (hWeak t ht)).1
    have hSignal (t:ℝ)(ht:t∈Icc te S):|D t|≤hStar:=((hw t).mp (hWeak t ht)).2
    have hEnd:=hImprove S hS hGeo hSignal
    have hHit:|D S|=hStar:=le_antisymm (hSignal S ⟨hS.1.le,le_rfl⟩)
      (le_of_not_gt (fun hlt=>hNot ((hs S).mpr ⟨hEnd,hlt⟩)))
    refine ⟨S,⟨hS.1.le,hS.2⟩,?_,?_,hSignal,Or.inr ⟨hS.1,?_⟩⟩
    · intro t ht
      rcases ht.2.lt_or_eq with hlt|heq
      · exact ((hs t).mp (hPast t ⟨ht.1,hlt⟩)).1
      · simpa only [heq] using hEnd
    · exact fun t ht=>((hs t).mp (hPast t ht)).2
    · rcases le_total 0 (D S) with hPos|hNeg
      · left;simpa only [abs_of_nonneg hPos] using hHit
      · right;rw [abs_of_nonpos hNeg] at hHit;linarith only [hHit]
  · have hAll (t:ℝ)(ht:t∈Icc te H):Strict Rc Rm Rv core macroR var γ t ∧ |D t|<hStar:=
      (hs t).mp (by by_contra h;exact hBad ⟨t,ht,h⟩)
    exact ⟨H,⟨hteH,le_rfl⟩,(fun t ht=>(hAll t ht).1),(fun t ht=>(hAll t ⟨ht.1,ht.2.le⟩).2),
      (fun t ht=>(hAll t ht).2.le),Or.inl ⟨rfl,(hAll H ⟨hteH,le_rfl⟩).2⟩⟩

/-- The global auxiliary uses the actual normalized centroids and retains
literal U on the real closed source chart. -/
def physicalDifference (q L:ℝ)(n:ℕ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(t:ℝ):ℝ:=
  HierarchySourceCurrentWeightedDefectC1.unstable q L n (μ 1) t-
    HierarchySourceCurrentWeightedDefectC1.unstable q L n (μ 0) t

private theorem unstable_eq {q L t:ℝ}{n:ℕ}{μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (hBox:HierarchySourceCurrentWeightedDefectC1.axes q L n μ t∈SourceQuietChartClosure.sourceBox):
    HierarchySourceCurrentWeightedDefectC1.unstable q L n μ t=
      ActualSaddle.U (HierarchySourceCurrentWeightedDefectC1.axes q L n μ t).1.1
        (HierarchySourceCurrentWeightedDefectC1.axes q L n μ t).1.2:=by
  apply ContinuousUnstableObservable.eq_actualU
  obtain ⟨p,hp,_,he⟩:=hBox
  rw [he]
  have hA:|p.1.1-1|≤1/16:=(abs_le).mpr ⟨by linarith only [hp.1.1],by linarith only [hp.1.2]⟩
  have hU:|p.1.2.1|≤1/16:=(abs_le).mpr ⟨by linarith only [hp.2.1.1],hp.2.1.2⟩
  have hV:|p.1.2.2|≤1/16:=(abs_le).mpr ⟨by linarith only [hp.2.2.1],hp.2.2.2⟩
  exact (by norm_num:(1/4:ℝ)≤105/128).trans (ContinuousUnstableObservable.source_box_margin _ _ _ _ hA hU hV)

theorem actualDifference_trace {q L te s:ℝ}{n:ℕ}{μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (hBox:∀h:Fin 2,HierarchySourceCurrentWeightedDefectC1.axes q L n (μ h) (time te (tau q L n) s)∈SourceQuietChartClosure.sourceBox):
    physicalDifference q L n μ (time te (tau q L n) s)=
      (ReceiverFineWeightedIntegral.actualDifference q L te n μ Φ s).1.2.1:=by
  rw [physicalDifference,unstable_eq (hBox 1),unstable_eq (hBox 0)]
  rfl

/-- Both global auxiliary observables are continuous on the actual
original unit history before imposing any chart or geometric stop. -/
theorem continuous_original_difference {q L B δ rn C:ℝ}{N:ℕ}{hq₀:1<q}
    (p:Parameters q L B N)(u:ℝ→VortexState)
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hQ:QuietData q L B δ rn C N eQ p)(hTag:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (ψ:ℝ)(k:Fin (N+1)):
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    ContinuousOn (physicalDifference q L k μ) (Icc (0:ℝ) 1):=by
  dsimp only
  let μQ:=QuietHierarchyInitialCarrier.tag eQ p
  let μ₀Q:=QuietHierarchyInitialCarrier.initialTag q L B p
  obtain ⟨hF,hΩ,h1,hTop,_,hTr,hP,_⟩:=QuietHierarchyFiniteTagDataC1.properties hQ.2.1 hQ.2.2.2.2.2.2.2.2.1 p
  have hk:(k:ℕ)≤N:=Nat.le_of_lt_succ k.isLt
  have hReg:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L k) hF hΩ h1 hTop
    (μQ k) (μ₀Q k) (hTr k) (fun i=>(hP k hk i).1) (fun i=>(hP k hk i).2.1)
    (fun i=>(hP k hk i).2.2.1) (fun i=>(hP k hk i).2.2.2.1)
    (fun i=>(hP k hk i).2.2.2.2.1) (fun i=>(hP k hk i).2.2.2.2.2) (R L k:Plane)
  have hγQ:=CenteredChart.axesCLM.continuous.comp_continuousOn hReg.2.2.2.2.2.2.2.2.2.1
  have hγT:=(MaterialGeometricFirstExit.continuous_original_monitors p (u 0) hTag ψ k).2.2.2
  exact (ContinuousUnstableObservable.continuous_value.comp_continuousOn hγT.fst).sub
    (ContinuousUnstableObservable.continuous_value.comp_continuousOn hγQ.fst)

/-- The inherited original lower tags give the global physical expanding
initial difference zero. This does not identify later tag histories. -/
theorem difference_at_physical_zero {q L B:ℝ}{N n:ℕ}{hq₀:1<q}(hn:n<N)
    (p:Parameters q L B N)(u:ℝ→VortexState)
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hMatch:LowerMatchingData q L B N p u eQ eT)(ψ:ℝ):
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    physicalDifference q L n μ 0=0:=by
  dsimp only
  let k:Fin (N+1):=⟨n,Nat.lt_succ_of_le hn.le⟩
  have he (i:Fin 4):TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ n i 0=
      QuietHierarchyInitialCarrier.tag eQ p n i 0:=(hMatch ψ k hn i).2.2.1
  unfold physicalDifference HierarchySourceCurrentWeightedDefectC1.unstable HierarchySourceCurrentWeightedDefectC1.axes
  simp only [show (1:Fin 2)≠0 by decide,if_false,if_true]
  simp_rw [he]
  exact sub_self _

/-- A true physical joint stop on the SAME original tagged histories.
The endpoint supplier sees only ordinary weak geometry and the expanding
bound through the candidate stop, never through an unknown future stop. -/
theorem on_original_tags {q L B δ rn C te H hStar:ℝ}{N n:ℕ}{hq₀:1<q}
    (hte:0≤te)(hteH:te≤H)(hH:H≤1)(hn:n≤N)
    (p:Parameters q L B N)(u:ℝ→VortexState)
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hQ:QuietData q L B δ rn C N eQ p)(hTag:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)(ψ:ℝ):
    let μQ:=QuietHierarchyInitialCarrier.tag eQ p
    let μT:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ:=fun h:Fin 2=>if h=0 then μQ else μT
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun j:Fin (n+1)=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μT j))
    let macroR:=fun j:Fin (n+1)=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ t=>Z t+(R L j:Plane))
    let var:=fun (j:Fin (n+1)) t=>∑i:Fin 4,variance (μT j i t)
    let γ:=fun (j:Fin (n+1)) t=>CenteredChart.axesCLM (fun i=>center (density (d q L j) 1 (μT j i t)))
    let Rc:=fun j:Fin (n+1)=>d q L j*(rn/2)
    let Rm:=fun j:Fin (n+1)=>δ*R L j
    let Rv:=fun j:Fin (n+1)=>8*C*(a q L j)^2
    let D:=physicalDifference q L n μ
    (∀t∈Icc (0:ℝ) te,Weak Rc Rm Rv core macroR var γ t)→
    Strict Rc Rm Rv core macroR var γ te→|D te|<hStar→
    (∀S∈Ioc te H,(∀t∈Icc (0:ℝ) S,Weak Rc Rm Rv core macroR var γ t)→
      (∀t∈Icc te S,|D t|≤hStar)→Strict Rc Rm Rv core macroR var γ S)→
    ∃S∈Icc te H,(∀t∈Icc (0:ℝ) S,Weak Rc Rm Rv core macroR var γ t) ∧
      Stopped Rc Rm Rv core macroR var γ D te H hStar S ∧
      ∀(Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(s:ℝ),time te (tau q L n) s∈Icc (0:ℝ) S→
        D (time te (tau q L n) s)=(ReceiverFineWeightedIntegral.actualDifference q L te n μ Φ s).1.2.1:=by
  dsimp only
  intro hPast hEntry hDentry hImprove
  let μQ:=QuietHierarchyInitialCarrier.tag eQ p
  let μT:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ:=fun h:Fin 2=>if h=0 then μQ else μT
  let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
  let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
  let core:=fun j:Fin (n+1)=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μT j))
  let macroR:=fun j:Fin (n+1)=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ t=>Z t+(R L j:Plane))
  let var:=fun (j:Fin (n+1)) t=>∑i:Fin 4,variance (μT j i t)
  let γ:=fun (j:Fin (n+1)) t=>CenteredChart.axesCLM (fun i=>center (density (d q L j) 1 (μT j i t)))
  let Rc:=fun j:Fin (n+1)=>d q L j*(rn/2)
  let Rm:=fun j:Fin (n+1)=>δ*R L j
  let Rv:=fun j:Fin (n+1)=>8*C*(a q L j)^2
  let D:=physicalDifference q L n μ
  have hSub:Icc te H⊆Icc (0:ℝ) 1:=Icc_subset_Icc hte hH
  have hCont (j:Fin (n+1)):=MaterialGeometricFirstExit.continuous_original_monitors p (u 0) hTag ψ
    ⟨j,Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.isLt).trans hn)⟩
  have hDc:=continuous_original_difference p u eQ eT hQ hTag ψ ⟨n,Nat.lt_succ_of_le hn⟩
  have hExtend (S:ℝ)(hWeak:∀t∈Icc te S,Weak Rc Rm Rv core macroR var γ t):
      ∀t∈Icc (0:ℝ) S,Weak Rc Rm Rv core macroR var γ t:=by
    intro t ht
    by_cases he:t≤te
    · exact hPast t ⟨ht.1,he⟩
    · exact hWeak t ⟨(lt_of_not_ge he).le,ht.2⟩
  obtain ⟨S,hS,hStop⟩:=first_stop hteH Rc Rm Rv core macroR var γ D
    (fun j=>(hCont j).1.mono hSub) (fun j=>(hCont j).2.1.mono hSub)
    (fun j=>(hCont j).2.2.1.mono hSub) (fun j=>(hCont j).2.2.2.mono hSub)
    (hDc.mono hSub) hEntry hDentry (fun S hS hWeak hSig=>hImprove S hS (hExtend S hWeak) hSig)
  have hFull:∀t∈Icc (0:ℝ) S,Weak Rc Rm Rv core macroR var γ t:=by
    apply hExtend S
    intro t ht j
    have hh:=hStop.1 t ht j
    exact ⟨hh.1.le,hh.2.1.le,hh.2.2.1.le,interior_subset hh.2.2.2⟩
  refine ⟨S,hS,hFull,hStop,?_⟩
  intro Φ s hs
  apply actualDifference_trace Φ
  intro h
  fin_cases h
  · have ht:time te (tau q L n) s∈Icc (0:ℝ) 1:=⟨hs.1,hs.2.trans (hS.2.trans hH)⟩
    exact interior_subset (hQ.2.2.2.2.2.2.2.2.2.2 _ ht ⟨n,Nat.lt_succ_of_le hn⟩).1
  · exact (hFull _ hs (Fin.last n)).2.2.2

/-- The physical stopped interval in its original receiver clock.
The level alternatives retain BOTH signs and the absolute physical age. -/
theorem receiver_clock {J:Type*}{Rc Rm Rv:J→ℝ}{core macroR var:J→ℝ→ℝ}
    {γ:J→ℝ→FullChartSmooth.AxesOffset}{D:ℝ→ℝ}{te H hStar S τ:ℝ}
    (hτ:0<τ)(hS:S∈Icc te H)(hStop:Stopped Rc Rm Rv core macroR var γ D te H hStar S):
    let U:=(S-te)/τ
    U∈Icc (0:ℝ) ((H-te)/τ) ∧ time te τ U=S ∧
      (∀s∈Icc (0:ℝ) U,Strict Rc Rm Rv core macroR var γ (time te τ s) ∧ |D (time te τ s)|≤hStar) ∧
      (∀s∈Ico (0:ℝ) U,|D (time te τ s)|<hStar) ∧
      ((U=(H-te)/τ ∧ |D S|<hStar) ∨ (0<U ∧ (D S=hStar ∨ D S= -hStar))):=by
  let U:=(S-te)/τ
  have hU:0≤U:=div_nonneg (sub_nonneg.mpr hS.1) hτ.le
  have hUH:U≤(H-te)/τ:=div_le_div_of_nonneg_right (sub_le_sub_right hS.2 te) hτ.le
  have he:time te τ U=S:=by
    dsimp only [time,U]
    rw [mul_div_cancel₀ _ hτ.ne']
    ring
  have ht (s:ℝ)(hs:s∈Icc (0:ℝ) U):time te τ s∈Icc te S:=
    ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hs.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans_eq he⟩
  refine ⟨⟨hU,hUH⟩,he,(fun s hs=>⟨hStop.1 _ (ht s hs),hStop.2.2.1 _ (ht s hs)⟩),?_,?_⟩
  · intro s hs
    exact hStop.2.1 _ ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hs.1),
      (add_lt_add_of_le_of_lt (le_refl te) (mul_lt_mul_of_pos_left hs.2 hτ)).trans_eq he⟩
  · rcases hStop.2.2.2 with ⟨hEq,hLess⟩|⟨hPos,hFace⟩
    · exact Or.inl ⟨by simp only [hEq],hLess⟩
    · exact Or.inr ⟨div_pos (sub_pos.mpr hPos) hτ,hFace⟩

end EulerLean.Patch.MaterialCombinedGeometricStop

import EulerLean.Patch.CanonicalQuietStopMonitorsC1
import EulerLean.Patch.HierarchyQuietSelectedTriggeredInitializationC1
import EulerLean.Vortex.SourceQuietChartInterior

/-! Actual finite material monitors and their topological first exit. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialGeometricFirstExit
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open ClusterCorrectedTransport CanonicalSpatialRescaling
open HierarchyQuietSelectedTriggeredInitializationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology ENNReal

/-- The weak region keeps the actual axes in the genuine closed source box. -/
def Weak {J:Type*} (Rc Rm Rv:J→ℝ) (core macroR var:J→ℝ→ℝ)
    (γ:J→ℝ→FullChartSmooth.AxesOffset) (t:ℝ):Prop:=
  ∀j,core j t≤Rc j ∧ macroR j t≤Rm j ∧ var j t≤Rv j ∧ γ j t∈SourceQuietChartClosure.sourceBox

/-- Strict physical faces and a true open chart neighborhood. -/
def Strict {J:Type*} (Rc Rm Rv:J→ℝ) (core macroR var:J→ℝ→ℝ)
    (γ:J→ℝ→FullChartSmooth.AxesOffset) (t:ℝ):Prop:=
  ∀j,core j t<Rc j ∧ macroR j t<Rm j ∧ var j t<Rv j ∧ γ j t∈interior SourceQuietChartClosure.sourceBox

private theorem strict_weak {J:Type*} {Rc Rm Rv:J→ℝ} {core macroR var:J→ℝ→ℝ}
    {γ:J→ℝ→FullChartSmooth.AxesOffset}{t:ℝ}(h:Strict Rc Rm Rv core macroR var γ t):
    Weak Rc Rm Rv core macroR var γ t:=by
  intro j
  exact ⟨(h j).1.le,(h j).2.1.le,(h j).2.2.1.le,interior_subset (h j).2.2.2⟩

private theorem closed_at_contact {X:Type*}[TopologicalSpace X] {te S H:ℝ}
    (hS:te<S)(hSH:S≤H)(f:ℝ→X)(hf:ContinuousOn f (Icc te H))
    {F:Set X}(hF:IsClosed F)(hPast:∀t∈Ico te S,f t∈F):f S∈F:=by
  have hPre:IsClosed {t∈Icc te H|f t∈F}:=hf.preimage_isClosed_of_isClosed isClosed_Icc hF
  have hSub:Ico te S⊆{t∈Icc te H|f t∈F}:=
    fun t ht=>⟨⟨ht.1,ht.2.le.trans hSH⟩,hPast t ht⟩
  apply ((closure_minimal hSub hPre) ?_).2
  rw [closure_Ico hS.ne]
  exact ⟨hS.le,le_rfl⟩

/-- Construct the first genuine joint exit from an arbitrary physical entry.
No globally continuous inverse saddle chart is used. -/
theorem first_exit {J:Type*}[Finite J]{te H:ℝ}(_hteH:te≤H)
    (Rc Rm Rv:J→ℝ)(core macroR var:J→ℝ→ℝ)(γ:J→ℝ→FullChartSmooth.AxesOffset)
    (hc:∀j,ContinuousOn (core j) (Icc te H))
    (hm:∀j,ContinuousOn (macroR j) (Icc te H))
    (hv:∀j,ContinuousOn (var j) (Icc te H))
    (hγ:∀j,ContinuousOn (γ j) (Icc te H))
    (hEntry:Strict Rc Rm Rv core macroR var γ te)
    (hBad:∃t∈Icc te H,¬Strict Rc Rm Rv core macroR var γ t):
    ∃S∈Ioc te H,¬Strict Rc Rm Rv core macroR var γ S ∧
      (∀t∈Ico te S,Strict Rc Rm Rv core macroR var γ t) ∧
      ∀t∈Icc te S,Weak Rc Rm Rv core macroR var γ t:=by
  have hOpenJ (j:J):IsOpen {t:Icc te H|core j t<Rc j ∧ macroR j t<Rm j ∧
      var j t<Rv j ∧ γ j t∈interior SourceQuietChartClosure.sourceBox}:=by
    have h₁:Continuous (fun t:Icc te H=>core j t):=continuousOn_iff_continuous_domRestrict.mp (hc j)
    have h₂:Continuous (fun t:Icc te H=>macroR j t):=continuousOn_iff_continuous_domRestrict.mp (hm j)
    have h₃:Continuous (fun t:Icc te H=>var j t):=continuousOn_iff_continuous_domRestrict.mp (hv j)
    have h₄:Continuous (fun t:Icc te H=>γ j t):=continuousOn_iff_continuous_domRestrict.mp (hγ j)
    exact (isOpen_lt h₁ continuous_const).inter ((isOpen_lt h₂ continuous_const).inter
      ((isOpen_lt h₃ continuous_const).inter (isOpen_interior.preimage h₄)))
  have hOpen:IsOpen {t:Icc te H|Strict Rc Rm Rv core macroR var γ t}:=by
    simpa only [Strict,ofPred_forall] using isOpen_iInter_of_finite hOpenJ
  let K:Set (Icc te H):={t|¬Strict Rc Rm Rv core macroR var γ t}
  have hK:IsCompact K:=hOpen.isClosed_compl.isCompact
  have hNe:K.Nonempty:=by
    obtain ⟨t,ht,hBad⟩:=hBad
    exact ⟨⟨t,ht⟩,hBad⟩
  obtain ⟨S,hSK,hMin⟩:=hK.exists_isMinOn hNe (f:=fun t:Icc te H=>(t:ℝ)) continuous_subtype_val.continuousOn
  have hS:te<(S:ℝ):=by
    apply lt_of_le_of_ne S.property.1
    intro heq
    exact hSK (by simpa only [←heq] using hEntry)
  have hPast:∀t∈Ico te (S:ℝ),Strict Rc Rm Rv core macroR var γ t:=by
    intro t ht
    by_contra hBad
    have hMem:(⟨t,ht.1,ht.2.le.trans S.property.2⟩:Icc te H)∈K:=hBad
    exact (not_le_of_gt ht.2) (hMin hMem)
  have hEnd:Weak Rc Rm Rv core macroR var γ S:=by
    intro j
    have hWeak:∀t∈Ico te (S:ℝ),Weak Rc Rm Rv core macroR var γ t:=
      fun t ht=>strict_weak (hPast t ht)
    exact ⟨closed_at_contact hS S.property.2 (core j) (hc j) isClosed_Iic (fun t ht=>(hWeak t ht j).1),
      closed_at_contact hS S.property.2 (macroR j) (hm j) isClosed_Iic (fun t ht=>(hWeak t ht j).2.1),
      closed_at_contact hS S.property.2 (var j) (hv j) isClosed_Iic (fun t ht=>(hWeak t ht j).2.2.1),
      closed_at_contact hS S.property.2 (γ j) (hγ j) SourceQuietChartClosure.isCompact_sourceBox.isClosed
        (fun t ht=>(hWeak t ht j).2.2.2)⟩
  refine ⟨S,⟨hS,S.property.2⟩,hSK,hPast,?_⟩
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hlt|heq
  · exact strict_weak (hPast t ⟨ht.1,hlt⟩)
  · simpa only [heq] using hEnd

/-- Strict endpoint improvements on actual closed stopped prefixes remove
all geometric faces simultaneously, including a zero-length event interval. -/
theorem continue_of_improvement {J:Type*}[Finite J]{te H:ℝ}(hteH:te≤H)
    (Rc Rm Rv:J→ℝ)(core macroR var:J→ℝ→ℝ)(γ:J→ℝ→FullChartSmooth.AxesOffset)
    (hc:∀j,ContinuousOn (core j) (Icc te H))
    (hm:∀j,ContinuousOn (macroR j) (Icc te H))
    (hv:∀j,ContinuousOn (var j) (Icc te H))
    (hγ:∀j,ContinuousOn (γ j) (Icc te H))
    (hEntry:Strict Rc Rm Rv core macroR var γ te)
    (hImprove:∀S∈Ioc te H,(∀t∈Icc te S,Weak Rc Rm Rv core macroR var γ t)→
      Strict Rc Rm Rv core macroR var γ S):
    ∀t∈Icc te H,Strict Rc Rm Rv core macroR var γ t:=by
  intro t ht
  by_contra hBad
  obtain ⟨S,hS,hExit,_,hWeak⟩:=first_exit hteH Rc Rm Rv core macroR var γ hc hm hv hγ hEntry ⟨t,ht,hBad⟩
  exact hExit (hImprove S hS hWeak)

/-- Original primitive tags give continuity even before any chart guard.
Only the actual normalized axes, not an inverse chart coordinate, appear. -/
theorem continuous_original_monitors {q L B:ℝ}{N:ℕ}{hq₀:1<q}
    (p:Parameters q L B N)(v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag:TriggeredHierarchyEulerParameterFamily.TagData p v e)(ψ:ℝ)(k:Fin (N+1)):
    let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((e ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((e ψ).vorticity)
    ContinuousOn (SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (centers (μ k))) (Icc (0:ℝ) 1) ∧
    ContinuousOn (SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (fun _ t=>Z t+(R L k:Plane))) (Icc (0:ℝ) 1) ∧
    ContinuousOn (fun t=>∑i:Fin 4,variance (μ k i t)) (Icc (0:ℝ) 1) ∧
    ContinuousOn (fun t=>CenteredChart.axesCLM (fun i=>center (density (d q L k) 1 (μ k i t)))) (Icc (0:ℝ) 1):=by
  dsimp only
  obtain ⟨hF,hΩ,h1,hTop,_,hTr,hP,_⟩:=TriggeredHierarchyFiniteTagDataC1.properties p v hTag ψ
  have hk:(k:ℕ)≤N:=Nat.le_of_lt_succ k.isLt
  have hReg:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L k) hF hΩ h1 hTop
    (TriggeredHierarchyFiniteTagDataC1.tag p v e ψ k)
    (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ k) (hTr k)
    (fun i=>(hP k hk i).1) (fun i=>(hP k hk i).2.1) (fun i=>(hP k hk i).2.2.1)
    (fun i=>(hP k hk i).2.2.2.1) (fun i=>(hP k hk i).2.2.2.2.1)
    (fun i=>(hP k hk i).2.2.2.2.2) (R L k:Plane)
  exact ⟨hReg.2.2.1,hReg.2.2.2.1,hReg.2.2.2.2.2.2.2.1,
    CenteredChart.axesCLM.continuous.comp_continuousOn hReg.2.2.2.2.2.2.2.2.2.1⟩

/-- The geometric continuation on an actual original finite Euler family.
All thresholds, monitors, entry and prehistory use their absolute times.
The endpoint H must lie inside the separately available material window. -/
theorem on_original_tags {q L B δ rn C te H:ℝ}{N n:ℕ}{hq₀:1<q}
    (hte:0≤te)(hteH:te≤H)(hH:H≤1)(hn:n≤N)
    (p:Parameters q L B N)(v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag:TriggeredHierarchyEulerParameterFamily.TagData p v e)(ψ:ℝ):
    let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((e ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((e ψ).vorticity)
    let core:=fun j:Fin (n+1)=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j))
    let macroR:=fun j:Fin (n+1)=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ t=>Z t+(R L j:Plane))
    let var:=fun (j:Fin (n+1)) t=>∑i:Fin 4,variance (μ j i t)
    let γ:=fun (j:Fin (n+1)) t=>CenteredChart.axesCLM (fun i=>center (density (d q L j) 1 (μ j i t)))
    let Rc:=fun j:Fin (n+1)=>d q L j*(rn/2)
    let Rm:=fun j:Fin (n+1)=>δ*R L j
    let Rv:=fun j:Fin (n+1)=>8*C*(a q L j)^2
    (∀t∈Icc (0:ℝ) te,Weak Rc Rm Rv core macroR var γ t)→
    Strict Rc Rm Rv core macroR var γ te→
    (∀S∈Ioc te H,(∀t∈Icc (0:ℝ) S,Weak Rc Rm Rv core macroR var γ t)→
      Strict Rc Rm Rv core macroR var γ S)→
    (∀t∈Icc (0:ℝ) H,Weak Rc Rm Rv core macroR var γ t) ∧
    ∀t∈Icc te H,Strict Rc Rm Rv core macroR var γ t:=by
  dsimp only
  intro hPast hEntry hImprove
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((e ψ).vorticity t))
  let Z:=TransportedCanonicalReference.reference 1 ((e ψ).vorticity)
  let core:=fun j:Fin (n+1)=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j))
  let macroR:=fun j:Fin (n+1)=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ t=>Z t+(R L j:Plane))
  let var:=fun (j:Fin (n+1)) t=>∑i:Fin 4,variance (μ j i t)
  let γ:=fun (j:Fin (n+1)) t=>CenteredChart.axesCLM (fun i=>center (density (d q L j) 1 (μ j i t)))
  let Rc:=fun j:Fin (n+1)=>d q L j*(rn/2)
  let Rm:=fun j:Fin (n+1)=>δ*R L j
  let Rv:=fun j:Fin (n+1)=>8*C*(a q L j)^2
  have hCont (j:Fin (n+1)):=continuous_original_monitors p v hTag ψ
    ⟨j,Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.isLt).trans hn)⟩
  have hSubset:Icc te H⊆Icc (0:ℝ) 1:=Icc_subset_Icc hte hH
  have hExtend (S:ℝ)(hS:te≤S)
      (hWeak:∀t∈Icc te S,Weak Rc Rm Rv core macroR var γ t):
      ∀t∈Icc (0:ℝ) S,Weak Rc Rm Rv core macroR var γ t:=by
    intro t ht
    by_cases htPast:t≤te
    · exact hPast t ⟨ht.1,htPast⟩
    · exact hWeak t ⟨(lt_of_not_ge htPast).le,ht.2⟩
  have hStrict:=continue_of_improvement hteH Rc Rm Rv core macroR var γ
    (fun j=>(hCont j).1.mono hSubset) (fun j=>(hCont j).2.1.mono hSubset)
    (fun j=>(hCont j).2.2.1.mono hSubset) (fun j=>(hCont j).2.2.2.mono hSubset) hEntry
    (fun S hS hWeak=>hImprove S hS (hExtend S hS.1.le hWeak))
  exact ⟨hExtend H hteH (fun t ht=>strict_weak (hStrict t ht)),hStrict⟩

/-- At physical zero, every inactive/current label below the finest
label has the genuine quiet initial strict faces by original matching.
No entry monitor bound or chart witness is assumed. -/
theorem entry_at_physical_zero {q L B δ rn C:ℝ}{N n:ℕ}{hq₀:1<q}
    (hn:n<N)(p:Parameters q L B N)(u:ℝ→VortexState)
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hQ:QuietData q L B δ rn C N eQ p)
    (hTag:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hMatch:LowerMatchingData q L B N p u eQ eT)(ψ:ℝ):
    let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    Strict (fun j:Fin (n+1)=>d q L j*(rn/2)) (fun j:Fin (n+1)=>δ*R L j)
      (fun j:Fin (n+1)=>8*C*(a q L j)^2)
      (fun j:Fin (n+1)=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j)))
      (fun j:Fin (n+1)=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ t=>Z t+(R L j:Plane)))
      (fun (j:Fin (n+1)) t=>∑i:Fin 4,variance (μ j i t))
      (fun (j:Fin (n+1)) t=>CenteredChart.axesCLM (fun i=>center (density (d q L j) 1 (μ j i t)))) 0:=by
  dsimp only
  let μT:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ₀T:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let μQ:=QuietHierarchyInitialCarrier.tag eQ p
  let μ₀Q:=QuietHierarchyInitialCarrier.initialTag q L B p
  let FT:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
  let FQ:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eQ p).vorticity t))
  let ZT:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
  let ZQ:=TransportedCanonicalReference.reference 1 ((eQ p).vorticity)
  obtain ⟨hFT,hΩT,h1T,hTopT,_,hTrT,hPT,_⟩:=TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTag ψ
  obtain ⟨hFQ,hΩQ,h1Q,hTopQ,_,hTrQ,hPQ,_⟩:=QuietHierarchyFiniteTagDataC1.properties
    hQ.2.1 hQ.2.2.2.2.2.2.2.2.1 p
  have hZT:ZT 0=0:=(TransportedCanonicalReference.bounds (q:=(3:ℝ))
    zero_lt_one (by norm_num) hFT hΩT h1T hTopT (le_refl _)).2.1
  have hZQ:ZQ 0=0:=(TransportedCanonicalReference.bounds (q:=(3:ℝ))
    zero_lt_one (by norm_num) hFQ hΩQ h1Q hTopQ (le_refl _)).2.1
  have hZT':TransportedCanonicalReference.reference 1 ((eT ψ).vorticity) 0=0:=hZT
  have hZQ':TransportedCanonicalReference.reference 1 ((eQ p).vorticity) 0=0:=hZQ
  intro j
  let k:Fin (N+1):=⟨j,Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.isLt).trans hn.le)⟩
  have hk:(k:ℕ)<N:=(Nat.le_of_lt_succ j.isLt).trans_lt hn
  have hMu (i:Fin 4):μT k i 0=μQ k i 0:=(hMatch ψ k hk i).2.2.1
  have hCenter (i:Fin 4):centers (μT k) i 0=centers (μQ k) i 0:=congrArg center (hMu i)
  have hRegT:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L k) hFT hΩT h1T hTopT
    (μT k) (μ₀T k) (hTrT k) (fun i=>(hPT k hk.le i).1) (fun i=>(hPT k hk.le i).2.1)
    (fun i=>(hPT k hk.le i).2.2.1) (fun i=>(hPT k hk.le i).2.2.2.1)
    (fun i=>(hPT k hk.le i).2.2.2.2.1) (fun i=>(hPT k hk.le i).2.2.2.2.2) (R L k:Plane)
  have hRegQ:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L k) hFQ hΩQ h1Q hTopQ
    (μQ k) (μ₀Q k) (hTrQ k) (fun i=>(hPQ k hk.le i).1) (fun i=>(hPQ k hk.le i).2.1)
    (fun i=>(hPQ k hk.le i).2.2.1) (fun i=>(hPQ k hk.le i).2.2.2.1)
    (fun i=>(hPQ k hk.le i).2.2.2.2.1) (fun i=>(hPQ k hk.le i).2.2.2.2.2) (R L k:Plane)
  let rCore:=SourceSupportRadiusContinuity.rawRadius (μ₀Q k) FQ (centers (μQ k)) 0
  have hCore0:0≤rCore:=SourceSupportRadiusContinuity.rawRadius_nonneg _ _ _ _
  have hCoreCar:∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μQ k) i 0) rCore→μQ k i 0 x=0:=
    (hRegQ.2.2.2.2.1 0 ⟨le_rfl,zero_le_one⟩ rCore hCore0).mp le_rfl
  have hCoreT:SourceSupportRadiusContinuity.rawRadius (μ₀T k) FT (centers (μT k)) 0≤rCore:=by
    apply (hRegT.2.2.2.2.1 0 ⟨le_rfl,zero_le_one⟩ rCore hCore0).mpr
    intro i
    simpa only [hCenter i,hMu i] using hCoreCar i
  let rMacro:=SourceSupportRadiusContinuity.rawRadius (μ₀Q k) FQ (fun _ t=>ZQ t+(R L k:Plane)) 0
  have hMacro0:0≤rMacro:=SourceSupportRadiusContinuity.rawRadius_nonneg _ _ _ _
  have hMacroCar:∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (ZQ 0+(R L k:Plane)) rMacro→μQ k i 0 x=0:=
    (hRegQ.2.2.2.2.2.1 0 ⟨le_rfl,zero_le_one⟩ rMacro hMacro0).mp le_rfl
  have hMacroT:SourceSupportRadiusContinuity.rawRadius (μ₀T k) FT (fun _ t=>ZT t+(R L k:Plane)) 0≤rMacro:=by
    apply (hRegT.2.2.2.2.2.1 0 ⟨le_rfl,zero_le_one⟩ rMacro hMacro0).mpr
    intro i
    simpa only [hZT',hZQ',hZT,hZQ,zero_add,hMu i] using hMacroCar i
  have hQuiet:=hQ.2.2.2.2.2.2.2.2.2.2 0 ⟨le_rfl,zero_le_one⟩ k
  refine ⟨hCoreT.trans_lt hQuiet.2.1,hMacroT.trans_lt hQuiet.2.2.1,?_,?_⟩
  · change (∑i:Fin 4,variance (μT k i 0))<8*C*(a q L k)^2
    simp_rw [hMu]
    exact hQuiet.2.2.2
  · change CenteredChart.axesCLM (fun i=>center (density (d q L k) 1 (μT k i 0)))∈_
    simp_rw [hMu]
    exact hQuiet.1

end EulerLean.Patch.MaterialGeometricFirstExit

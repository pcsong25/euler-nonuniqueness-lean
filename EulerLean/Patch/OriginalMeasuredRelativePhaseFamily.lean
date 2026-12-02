import EulerLean.Patch.OriginalMeasuredDirectionPayment
import EulerLean.Patch.OriginalMeasuredPhaseInputs

/-! The matched transmitted direction and relative phase on the same
measured original family. The actual-state exit coordinate is separate. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalMeasuredRelativePhaseFamily
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField CorrectedEnergyStatic
open CanonicalSpatialRescaling ClusterCorrectedTransport SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedInitialComparisonC1
open HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedRelativePhaseC1 OriginalMeasuredDirection OriginalMeasuredDirectionPayment
open OriginalDescendingArcFamily OriginalFirstCompactArc OriginalFixedOrdinaryArcFamily
open HierarchySourceCurrentWeightedDefectC1 QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

/-- One genuine quiet residual lift on the whole physical unit interval,
chosen independently of the triggered parameter and all measured exits. -/
theorem quiet_witness : ∃ Cphase Cres:ℝ,0<Cphase ∧ 0<Cres ∧
    ∀ {q L B δ rn C:ℝ} {N:ℕ} {hq₀:1<q}
      {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
      {p:Parameters q L B N} {u:ℝ→VortexState}
      {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    3≤q → Real.log 8≤L → Real.log 2≤3*alpha q*L → 0<δ → δ≤1/64 →
    QuietData q L B δ rn C N eQ p → InitialComparisonData q L B N p u eQ eT →
    ∀ k:Fin (N+1),(k:ℕ)<N → ∃φ:ℝ→ℝ,PhaseWitnessData q L δ 0 (1/tau q L k)
      Cphase Cres k N (eQ p).vorticity (QuietHierarchyInitialCarrier.tag eQ p) φ := by
  obtain ⟨Cres,hCres,Cphase,hCphase,hGlobal⟩:=HierarchySourceGlobalPhaseResidualC1.exists_bound
  refine ⟨Cphase,Cres,hCphase,hCres,?_⟩
  intro q L B δ rn C N hq₀ eQ p u eT hq hL hScale hδ hδ₁ hQ hComparison k hk
  let μ:=QuietHierarchyInitialCarrier.tag eQ p
  let μ₀:=QuietHierarchyInitialCarrier.initialTag q L B p
  have hn:(k:ℕ)≤N:=Nat.le_of_lt_succ k.isLt
  have hτ:=tau_pos q L k
  have he:(0:ℝ)+tau q L k*(1/tau q L k)=1:=by field_simp;ring
  obtain ⟨hF,hΩ,h1,hTop,hInit,hTr,hProps,_⟩:=QuietHierarchyFiniteTagDataC1.properties
    hQ.2.1 hQ.2.2.2.2.2.2.2.2.1 p
  have hG:HierarchySourceGlobalPhaseResidualC1.GlobalPhaseResidualData q L δ 0 (1/tau q L k)
      Cphase Cres k N (eQ p).vorticity μ:=
    (hGlobal (T:=1) zero_lt_one hq hL hScale hδ hδ₁ hn (by positivity) (by norm_num)
      he.le hF hΩ h1 hTop μ μ₀ (fun j _ i=>hTr j i)
      (Eventually.of_forall (fun x=>congrFun hInit x))
      (fun j hj i=>(hProps j hj i).1) (fun j hj i=>(hProps j hj i).2.1)
      (fun j hj i=>(hProps j hj i).2.2.1) (fun j hj i=>(hProps j hj i).2.2.2.1)
      (fun j hj i=>(hProps j hj i).2.2.2.2.1) (fun j hj i=>(hProps j hj i).2.2.2.2.2)).2
        (by rw [he];norm_num) (fun t ht=>interior_subset
          (hQ.2.2.2.2.2.2.2.2.2.2 t (by rwa [he] at ht) k).1)
  obtain ⟨φ,hAC,hCont,hZero,hRest⟩:=hG.2.2.2
  have hz:φ 0=0:=hZero.trans (((hComparison 0).2.2.2 k hk).2.2.2 0).2
  refine ⟨φ,hG.1,hG.2.1,hG.2.2.1,hAC,hCont,hZero,hz,hRest⟩

/-- On a supplied SAME continuously measured family, all phase and line
inputs are derived from the actual original packets. One positive target
and one all-later scale precede every finite cutoff and every parameter. -/
theorem on_measured_family : ∃ Cphase Cp Cquiet Cres:ℝ,
    0<Cphase ∧ 0<Cp ∧ 0<Cquiet ∧ 0<Cres ∧
    ∀ {q B δ rn ap C hStar c Cfr sEnt K Cs Cevt Cb:ℝ},
    3≤q → 0<δ → δ≤1/64 → 0<rn → rn≤ap/64 → 0<ap → ap≤1/2 → 1≤C →
    hStar∈Icc (-(1:ℝ)/16) (1/16) → 0≤Cs → ∀ P:Arc,
    0≤P.Tplus → P.Ta+P.b≤P.Tplus → 0<P.Cstate → 0≤P.Ctime →
    ∃target>0,∀ᶠ L:ℝ in atTop,∀ {ε η:ℝ} {N k:ℕ} {hq₀:1<q},
    ∀ degrees:Finset ℕ,QuietNumericalData q L B ε δ rn η (2*C) degrees → k+1<N →
    ∀ (p:Parameters q L B N) (u:ℝ→VortexState)
      (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → InitialMeanData q L B N p u eT →
    InitialComparisonData q L B N p u eQ eT →
    HierarchyQuietSelectedAngularPatchC1.QuietPatchBudgetData q L δ rn (2*C) N
      (eQ p).vorticity (QuietHierarchyInitialCarrier.tag eQ p) →
    HierarchyQuietSelectedStableRateC1.QuietStableData q L (2*C) Cb N
      (QuietHierarchyInitialCarrier.tag eQ p) →
    HierarchyQuietSelectedScaledPhaseC1.QuietOffsetGrowthData q L Cevt N
      (QuietHierarchyInitialCarrier.tag eQ p) →
    ∀ ψ ta sout:ℝ→ℝ,Continuous ψ → Continuous ta → Continuous sout →
    let n:=k+1
    let τ:=tau q L n
    let H:=fun x=>time (ta x) τ P.Tplus
    let tout:=fun x=>time (ta x) τ (sout x)
    let Ω:=fun (x:ℝ) (b:Fin 2)=>if b=0 then (eQ p).vorticity else (eT (ψ x)).vorticity
    let μ:=fun (x:ℝ) (b:Fin 2)=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT (ψ x)
    let μ₀:=fun x=>TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) (ψ x)
    (∀x,0<ta x ∧ H x≤1 ∧ sout x∈Icc (0:ℝ) (P.Ta+P.b) ∧
      tout x≤Cs*OriginalSectionSchedule.duration q L n N ∧
      OriginalMeasuredSectionContinuity.measuredRadius q L (ta x) n (μ x 1 n) (sout x)=8*K^2 ∧
      MaterialCombinedGeometricStop.physicalDifference q L n (μ x) (ta x)=hStar ∧
      (∀t∈Icc (0:ℝ) (ta x),OriginalMaterialDonorQuery.region q L δ rn C n
        (Ω x 1) (μ x 1) (μ₀ x) MaterialGeometricFirstExit.Weak t) ∧
      ArcData q L δ rn ap c C Cfr hStar sEnt P.Tplus P.Ta P.b P.δarc P.cstar P.Cgeometry
        P.CArc P.Ctime P.Cstate K P.Rpair P.Cpair P.Cgrowth target (ta x) N k
        (Ω x) (μ x) (μ₀ x) P.reference u P.rotation ∧
      OriginalDescendingReceiverEntry.Entry q L δ rn ap C hStar (tout x) N k (Ω x) (μ x) (μ₀ x)) →
    ∃ (φQ:ℝ→ℝ) (θ:ℝ→ℝ→ℝ),
      PhaseWitnessData q L δ 0 (1/tau q L k) Cquiet Cres k N
        (eQ p).vorticity (QuietHierarchyInitialCarrier.tag eQ p) φQ ∧
      (∀x,AngularData q L C Cphase (ta x) n (μ x 1) (θ x)) ∧
      Continuous (fun z:unitInterval×ℝ=>θ z.2 ((ta z.2/τ)*(z.1:ℝ))) ∧
      Continuous (fun x=>outgoingAngle (θ x) (ta x/τ) P.rotation) ∧
      Continuous (fun x=>MaterialReceiverSectionPhase.relative (μ x 1) k (tout x)
        (outgoingAngle (θ x) (ta x/τ) P.rotation) φQ) ∧
      ∀x,
        |MaterialReceiverSectionPhase.relative (μ x 1) k (tout x)
          (outgoingAngle (θ x) (ta x/τ) P.rotation) φQ-
          (outgoingConstant P.Ta hStar P.rotation+Real.pi/4-tout x/τ-tout x/tau q L k)|≤1/256 ∧
        (∀φ:ℝ,axes q L n (μ x 1) (ta x)=FullChartSmooth.inverseTuple
          ((action q L n (μ x 1) (ta x),unstable q L n (μ x 1) (ta x),stable q L n (μ x 1) (ta x)),
            (φ,offset q L n (μ x 1) (ta x))) →
          Circle.exp (outgoingAngle (θ x) (ta x/τ) P.rotation)=Circle.exp φ*P.rotation) := by
  obtain ⟨Cphase,Cp,hCphase,hCp,hDirection⟩:=exists_on_original_entries (X:=ℝ)
  obtain ⟨Cquiet,Cres,hCquiet,hCres,hQuietWitness⟩:=quiet_witness
  refine ⟨Cphase,Cp,Cquiet,Cres,hCphase,hCp,hCquiet,hCres,?_⟩
  intro q B δ rn ap C hStar c Cfr sEnt K Cs Cevt Cb hq hδ hδ₁ hrn hr hap hap₁ hC hh hCs P
    hTpl hEndArc hState hTime
  let D:=SelectedQuietPhaseDriftHelper.driftConstant B (2*C) Cquiet Cevt
  have hD:0≤D:=by dsimp only [D,SelectedQuietPhaseDriftHelper.driftConstant];positivity
  obtain ⟨target,htarget,hTarget⟩:=exists_target (tol:=(1:ℝ)/256) hTime hState (by norm_num)
  refine ⟨target,htarget,?_⟩
  filter_upwards [measured_prices_small (B:=B) (C:=C) (Cphase:=Cphase) (Cp:=Cp) (D:=D)
    hq hap hCs hCphase hCp.le hD (show (0:ℝ)<1/256 by norm_num)] with L hPaid
  intro ε η N k hq₀ degrees hNum hk p u eQ eT hQ hTag hLower hMean hComparison hBudget hStable hGrowth
    ψ ta sout hψ hta hsout
  dsimp only
  let n:=k+1
  let τ:=tau q L n
  let H:=fun x=>time (ta x) τ P.Tplus
  let tout:=fun x=>time (ta x) τ (sout x)
  let Ω:=fun (x:ℝ) (b:Fin 2)=>if b=0 then (eQ p).vorticity else (eT (ψ x)).vorticity
  let μ:=fun (x:ℝ) (b:Fin 2)=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT (ψ x)
  let μ₀:=fun x=>TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) (ψ x)
  intro hData
  have hτ:0<τ:=tau_pos q L n
  have htaH (x:ℝ):ta x≤H x:=le_add_of_nonneg_right (mul_nonneg hτ.le hTpl)
  have hta1 (x:ℝ):ta x≤1:=(htaH x).trans (hData x).2.1
  have heH (x:ℝ):tout x≤H x:=add_le_add_right (mul_le_mul_of_nonneg_left
    ((hData x).2.2.1.2.trans hEndArc) hτ.le) _
  have he0 (x:ℝ):0<tout x:= (hData x).1.trans_le
    (le_add_of_nonneg_right (mul_nonneg hτ.le (hData x).2.2.1.1))
  have he1 (x:ℝ):tout x≤1:=(heH x).trans (hData x).2.1
  have heCont:Continuous tout:=by dsimp only [tout,time];fun_prop
  have hArc (x:ℝ):ArcData q L δ rn ap c C Cfr hStar sEnt P.Tplus P.Ta P.b P.δarc P.cstar P.Cgeometry
      P.CArc P.Ctime P.Cstate K P.Rpair P.Cpair P.Cgrowth target (ta x) N k
      (Ω x) (μ x) (μ₀ x) P.reference u P.rotation:=(hData x).2.2.2.2.2.2.2.1
  choose Φ hΦ hIn hFull using fun x=>(hArc x).2.2.2.2.2.2
  have hPre (x t:ℝ)(ht:t∈Icc (0:ℝ) (ta x)):=
    (hData x).2.2.2.2.2.2.1 t ht ⟨n,Nat.lt_succ_self n⟩
  have hMacro (x:ℝ)(t:ℝ)(ht:t∈Icc (0:ℝ) (ta x))(j:ℕ)(hj:j≤N):
      SourceSupportRadiusContinuity.rawRadius (μ₀ x j)
        (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT (ψ x)).vorticity t)))
        (fun _ t=>TransportedCanonicalReference.reference 1 ((eT (ψ x)).vorticity) t+(R L j:Plane)) t≤δ*R L j:=
    ((hArc x).2.2.2.2.1 t ⟨ht.1,ht.2.trans (htaH x)⟩ j hj).le.trans
      (half_le_self (mul_nonneg hδ.le (R_pos L j).le))
  have hrmax:rn≤1/16:=hr.trans (by nlinarith only [hap₁])
  obtain ⟨θ,hθ,hJoint,hθCont,hBounds⟩:=hDirection hq hδ hδ₁ hrn hrmax hC hh degrees hNum hk
    hQ hTag hLower ψ ta hψ hta (fun x=>(hData x).1) hta1 H (fun x=>Φ x (ta x)) sout
    P.reference u P.rotation hMacro
    (fun x t ht=>(hPre x t ht).2.2.2) (fun x t ht=>(hPre x t ht).1)
    (fun x t ht=>(hPre x t ht).2.2.1)
    (fun x=>(hData x).2.2.2.2.2.1) hFull
    (fun x=>(hData x).2.2.1) (fun x=>(hData x).2.2.2.2.1)
  let kf:Fin (N+1):=⟨k,Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩
  obtain ⟨φQ,hWitness⟩:=hQuietWitness hq hNum.1 hNum.2.1 hδ hδ₁ hQ hComparison kf (Nat.lt_of_succ_lt hk)
  have hWitness':PhaseWitnessData q L δ 0 (1/tau q L k) Cquiet Cres k N
      (eQ p).vorticity (QuietHierarchyInitialCarrier.tag eQ p) φQ:=hWitness
  have hQuietCont:ContinuousOn φQ (Icc (0:ℝ) 1):=by
    have hc:=hWitness'.2.2.2.2.1
    simpa only [zero_add,mul_one_div_cancel (tau_pos q L k).ne'] using hc
  have hLine (x:ℝ):SelectedCurrentAdjacentLineHelper.CurrentAdjacentData q L δ ap (tout x) (tout x) 0
      k N (eT (ψ x)).vorticity (μ x 1):=
    OriginalMeasuredPhaseInputs.at_entry hq hδ hδ₁ hrn hr hap hap₁ (Nat.lt_of_succ_lt hk)
      (he0 x) (he1 x) degrees hNum p u hTag hMean (ψ x) (eQ p).vorticity
      (QuietHierarchyInitialCarrier.tag eQ p) (hData x).2.2.2.2.2.2.2.2
  refine ⟨φQ,θ,hWitness',hθ,hJoint,hθCont,?_,?_⟩
  · exact continuous_relative_on_original hq hk.le p (u 0) hTag ψ tout
      (fun x=>outgoingAngle (θ x) (ta x/τ) P.rotation) hψ heCont hθCont
      (fun x=>(he0 x).le) he1 hδ₁ tout (fun _=>0) (fun _=>le_rfl) hLine φQ hQuietCont
  intro x
  have hDprice:|outgoingAngle (θ x) (ta x/τ) P.rotation-
      (θ x 0-tout x/τ+outgoingConstant P.Ta hStar P.rotation)|≤
      Cphase*angularPrice q L C (ta x) n*(ta x/τ)+2*Cp*|B| *ReferenceBox.width q L n+
      P.Ctime*arcError q L P.Tplus P.cstar P.Cgeometry P.CArc C (ta x) (Φ x (ta x)) P.reference n (μ x 1):=
    (hBounds x).1
  have hRelative:=relative_on_quiet_history (Tquiet:=1) (θzero:=θ x 0)
    hq hδ hδ₁ hrn hrmax hC hCquiet.le zero_lt_one le_rfl degrees hNum hQ hBudget hStable hGrowth
    kf φQ hWitness (ψ x) (he0 x).le (he1 x) le_rfl (hLine x) hDprice
  have hAllPaid:=hPaid hState hTime hTarget (hData x).1 (hta1 x) hk (he0 x).le le_rfl hδ₁
    (hData x).2.2.2.1 (hFull x) (hData x).2.2.1 (hData x).2.2.2.2.1 (hLine x)
  rw [(hθ x).2.2.1,zero_add] at hRelative
  refine ⟨hRelative.trans hAllPaid,?_⟩
  intro φ hChart
  apply (hBounds x).2 φ
  have hCoord:=SourceQuietChartPaths.coordinates
    (hPre x (ta x) ⟨(hData x).1.le,le_rfl⟩).2.2.2
  have hU:HierarchySourceCurrentWeightedDefectC1.unstable q L n (μ x 1) (ta x)=
      ActualSaddle.U (axes q L n (μ x 1) (ta x)).1.1 (axes q L n (μ x 1) (ta x)).1.2:=hCoord.1
  have hV:stable q L n (μ x 1) (ta x)=
      ActualSaddle.V (axes q L n (μ x 1) (ta x)).1.1 (axes q L n (μ x 1) (ta x)).1.2:=hCoord.2.1
  change axes q L n (μ x 1) (ta x)=FullChartSmooth.inverseTuple
    ((action q L n (μ x 1) (ta x),HierarchySourceCurrentWeightedDefectC1.unstable q L n (μ x 1) (ta x),
      stable q L n (μ x 1) (ta x)),(φ,offset q L n (μ x 1) (ta x))) at hChart
  rw [hU,hV] at hChart
  exact hChart

end EulerLean.Patch.OriginalMeasuredRelativePhaseFamily

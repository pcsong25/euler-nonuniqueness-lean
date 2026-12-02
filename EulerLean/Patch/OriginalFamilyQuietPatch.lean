import EulerLean.Patch.OriginalFamilyParameterCompatibility
import EulerLean.Patch.HierarchyQuietSelectedAngularPatchC1

/-! Quiet fine angular patch on the SAME original family.
The actual budget proof is reused from AngularPatchC1, specialized to the
numeric guards it uses; no selected factory or new real phase is chosen. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFamilyQuietPatchHelper
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedAngularPatchC1 QuietHierarchyEulerParameterFamily
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCommonLowerJetsC1
open MaterialStreamHessian
open scoped ENNReal Topology

private theorem quiet_budget {q L B δ r C:ℝ} {N:ℕ} {hq0:1<q}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hr:0<r)
    (hL:Real.log 8≤L) (hMargin:∀n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n)
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet:Parameters q L B N} (hQuiet:QuietData q L B δ r C N eQ pquiet):
    QuietPatchBudgetData q L δ r (2*C) N (eQ pquiet).vorticity (QuietHierarchyInitialCarrier.tag eQ pquiet):=by
  classical
  have hTag:=hQuiet.2.1
  have hPrefix:=hQuiet.2.2.2.2.2.2.2.2.1
  have hData:=hQuiet.2.2.2.2.2.2.2.2.2.2
  let μ:=QuietHierarchyInitialCarrier.tag eQ pquiet
  let μ0:=QuietHierarchyInitialCarrier.initialTag q L B pquiet
  let F:=IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((eQ pquiet).vorticity s))
  let Z:=TransportedCanonicalReference.reference 1 (eQ pquiet).vorticity
  have hProps:=QuietHierarchyFiniteTagDataC1.properties hTag hPrefix pquiet
  have hflow:=hProps.1
  have hΩtr:=hProps.2.1
  have hInit:=hProps.2.2.2.2.1
  have htr:=hProps.2.2.2.2.2.1
  have hTags:=hProps.2.2.2.2.2.2.1
  have hInitAE:(QuietHierarchyEulerParameterFamily.initial q L B pquiet)=ᵐ[volume]
      HierarchyVelocitySplitting.density q L N strength μ0:=Eventually.of_forall fun x=>congrFun hInit x
  have hRegular (k:Fin (N+1)):=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L k)
    hflow hΩtr hProps.2.2.1 hProps.2.2.2.1 (μ k) (μ0 k) (htr k)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).1)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).2.1)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).2.2.1)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).2.2.2.1)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.1)
    (fun i=>(hTags k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.2) (Scales.R L k:Plane)
  dsimp only [QuietPatchBudgetData]
  intro n tin s ht
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let t:=time tin τ s
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity ((eQ pquiet).vorticity t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let Hn:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s
  have hd:0<d:=Scales.d_pos q L n
  have hn:(n:ℕ)≤N:=Nat.le_of_lt_succ n.isLt
  have hMacro:∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k i t x=0:=by
    intro k hk i
    let j:Fin (N+1):=⟨k,Nat.lt_succ_of_le hk⟩
    exact (((hRegular j).2.2.2.2.2.1 t ht (δ*Scales.R L k)
      (mul_nonneg hδ.le (Scales.R_pos L k).le)).mp (hData t ht j).2.2.1.le) i
  have hFirst:= (hRegular n).2.2.2.2.2.2.2.2.1 t ht
  have hTop (i:Fin 4):MemLp (μ n i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n i) (hTags n hn i).2.1 t ht).1
  have hp (i:Fin 4):=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
    (htr n i t ht) (memLp_one_iff_integrable.mp (hTags n hn i).1) (hTags n hn i).2.2.1
  have hSq (i:Fin 4):=SourceProbabilityMoments.variance_and_twentyFourth hd (hTop i)
    (hMacro n hn i) (hp i).2.1
  have hMom (i:Fin 4):Integrable (fun x:Plane=>μ n i t x • x) volume ∧
      Integrable (fun x:Plane=>ν i s x • x) volume ∧ center (ν i s)=d⁻¹ • center (μ n i t) ∧
      Integrable (fun x:Plane=>μ n i t x*‖x-center (μ n i t)‖^2) volume ∧
      Integrable (fun x:Plane=>ν i s x*‖x-center (ν i s)‖^2) volume ∧
      variance (ν i s)=(d⁻¹)^2*variance (μ n i t) ∧ 0≤variance (μ n i t) ∧ 0≤variance (ν i s):=
    ⟨(hFirst i).1,(hFirst i).2.1,(hFirst i).2.2,(hSq i).1,(hSq i).2.1,
      (hSq i).2.2.1,(hSq i).2.2.2.1,(hSq i).2.2.2.2.1⟩
  have hCenters (i:Fin 4):centers (μ n) i t∈Metric.closedBall
      (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n):=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n i) (hTags n hn i).1 t ht).1
      (hTop i) (hp i).2.1 ((hp i).2.2.trans (hTags n hn i).2.2.2.1)
      (mul_nonneg hδ.le (Scales.R_pos L n).le) (hMacro n hn i)).2.2
  have hCore (i:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers ν i s) r→ν i s x=0:=by
    have hPhysical:∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (center (μ n i t)) (d*(r/2))→μ n i t x=0:=
      (((hRegular n).2.2.2.2.1 t ht (d*(r/2)) (mul_nonneg hd.le (half_pos hr).le)).mp
        (hData t ht n).2.1.le) i
    have hh:=((SourceCenteredCarrierScalingC1.properties (r:=r/2) hd (hTop i) (hMacro n hn i)).2.2.2).mp hPhysical
    filter_upwards [hh] with x hx hout
    exact hx (fun hin=>hout (Metric.closedBall_subset_ball (half_lt_self hr) hin))
  have hChart:∃p:FullChartSmooth.Parameters,p.1∈smallSaddleBox ∧ ‖p.2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (ν i s))=FullChartSmooth.inverseTuple p:=by
    have hb:CenteredChart.axesCLM (fun i=>center (ν i s))∈SourceQuietChartClosure.sourceBox:=
      interior_subset (hData t ht n).1
    exact hb
  obtain ⟨p,hBox,hξ,hActual⟩:=hChart
  have hA:|p.1.1-1|≤1/16:=abs_le.mpr ⟨by linarith only [hBox.1.1],by linarith only [hBox.1.2]⟩
  have hU:|p.1.2.1|≤1/16:=abs_le.mpr ⟨by linarith only [hBox.2.1.1],hBox.2.1.2⟩
  have hV:|p.1.2.2|≤1/16:=abs_le.mpr ⟨by linarith only [hBox.2.2.1],hBox.2.2.2⟩
  have hRec:=OffsetErrors.configuration_reconstruction (fun i=>center (ν i s))
  rw [hActual] at hRec
  have hGap (i j:Fin 4) (hij:j≠i):(1/2:ℝ)≤‖centers ν i s-centers ν j s‖:=by
    have hi:=congrFun hRec i
    have hj:=congrFun hRec j
    change Vortex.centroid (center (ν 0 s)) (center (ν 1 s)) (center (ν 2 s)) (center (ν 3 s))+
      FullChartSmooth.inverseConfiguration p i=center (ν i s) at hi
    change Vortex.centroid (center (ν 0 s)) (center (ν 1 s)) (center (ν 2 s)) (center (ν 3 s))+
      FullChartSmooth.inverseConfiguration p j=center (ν j s) at hj
    have he:centers ν i s-centers ν j s=FullChartSmooth.inverseConfiguration p i-
        FullChartSmooth.inverseConfiguration p j:=by
      change center (ν i s)-center (ν j s)=_
      rw [←hi,←hj]
      exact add_sub_add_left_eq_sub _ _ _
    rw [he]
    exact (CenteredGeometry.source_box_geometry p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 hA hU hV hξ).2.2 i j hij.symm
  have hH:=HierarchyNormalizedSourceHessianAt.bound_at hq hL hδ hδmax hr hn
    (hMargin n) strength (by intro i;fin_cases i <;> norm_num [strength])
    hflow hΩtr μ μ0 (fun k _ i=>htr k i) hInitAE
    (fun k hk i=>(hTags k hk i).1) (fun k hk i=>(hTags k hk i).2.1)
    (fun k hk i=>(hTags k hk i).2.2.1) (fun k hk i=>(hTags k hk i).2.2.2.1)
    tin s ht (Z t) hMacro hCenters
  have hVar0:0≤∑i:Fin 4,variance (ν i s):=Finset.sum_nonneg fun i _=>(hMom i).2.2.2.2.2.2.2
  have hVar:(∑i:Fin 4,variance (ν i s))≤4*(2*C)*(Scales.eta q L n)^2:=by
    have he:(∑i:Fin 4,variance (ν i s))=(d⁻¹)^2*(∑i:Fin 4,variance (μ n i t)):=by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _=>(hMom i).2.2.2.2.2.1
    rw [he]
    have hPhysical:(∑i:Fin 4,variance (μ n i t))≤4*(2*C)*(Scales.a q L n)^2:=by
      simpa only [show (4:ℝ)*(2*C)=8*C by ring] using (hData t ht n).2.2.2.le
    calc
      _≤(d⁻¹)^2*(4*(2*C)*(Scales.a q L n)^2):=mul_le_mul_of_nonneg_left hPhysical (sq_nonneg _)
      _=_:=by dsimp only [Scales.a,d];field_simp [Scales.d_pos q L n |>.ne']
  have hh1:Scales.h L≤1:=by
    rw [Scales.h,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Scales.L_pos_of_log_eight_le hL).le
  have hCap:Hn≤256:=hH.2.2.2.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (Scales.h_pos L).le hh1 (n:=3)) (by norm_num:(0:ℝ)≤256))
  have hE:(1024/(1/2:ℝ)^3+Hn)*(∑i:Fin 4,variance (ν i s))≤33792*(2*C)*(Scales.eta q L n)^2:=by
    norm_num only [show (1024:ℝ)/(1/2)^3=8192 by norm_num]
    calc
      _≤(8192+256)*(∑i:Fin 4,variance (ν i s)):=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl hCap) hVar0
      _≤(8192+256)*(4*(2*C)*(Scales.eta q L n)^2):=mul_le_mul_of_nonneg_left hVar (by norm_num)
      _=_:=by ring
  exact ⟨hMom,hMacro,hCenters,hCore,hGap,hH.1,hH.2.1,hH.2.2.1,hH.2.2.2,hVar0,hVar,hE⟩

private theorem angular_bound {q L δ r tin S Cphase Cres Cvar:ℝ} {n N:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ} {Φ:ℝ→ℝ}
    (hr:0<r) (hrmax:r≤1/16) (hCres:0≤Cres) (hn:n≤N)
    (hEnd:tin+Scales.tau q L n*S≤1)
    (hMargin:4*(Scales.d q L n*r)<δ*Scales.R L n)
    (hBudget:QuietPatchBudgetData q L δ r Cvar N Ω μ)
    (hWitness:PhaseWitnessData q L δ tin S Cphase Cres n N Ω μ Φ):
    QuietAngularPatchData q L r tin S (patchConstant Cvar Cres) n Ω μ Φ:=by
  dsimp only [QuietAngularPatchData]
  intro s hs
  have hτ:=Scales.tau_pos q L n
  have ht:time tin (Scales.tau q L n) s∈Icc (0:ℝ) 1:=by
    have hLow:=mul_lt_mul_of_pos_left hs.1 hτ
    rw [mul_neg,mul_div_cancel₀ _ hτ.ne'] at hLow
    have hPos:0<tin+Scales.tau q L n*s:=by linarith only [hLow]
    exact ⟨hPos.le,(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2.le hτ.le)).trans hEnd⟩
  have hQ:=hBudget ⟨n,Nat.lt_succ_of_le hn⟩ tin s ht
  have hResidual:=hWitness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hh:=hResidual s hs (TransportedCanonicalReference.reference 1 Ω (time tin (Scales.tau q L n) s))
    hQ.2.1 hQ.2.2.1 r (1/2) hr (by norm_num) (by norm_num at hrmax ⊢;exact hrmax)
    hMargin hQ.2.2.2.1 hQ.2.2.2.2.1
  have hPatch:=hh.2.2.2.2.2.2.2
  have hE:=hQ.2.2.2.2.2.2.2.2.2.2.2
  have hp:=hPatch.trans (mul_le_mul_of_nonneg_left hE hCres)
  simpa only [patchConstant,mul_assoc,mul_left_comm,mul_comm] using hp
theorem exists_constants : ∃Cres>0,∃Cphase>0,
    ∀{q L B δ rn CQ:ℝ} {N:ℕ} {hq₁:1<q},
    3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→0<δ→δ≤1/64→ 0 < rn → rn ≤ 1/16 →
    (∀m:ℕ,4*(Scales.d q L m*rn)<δ*Scales.R L m)→
    (∀m:ℕ,B*Scales.ReferenceBox.width q L m<1/16)→
    ∀(p:Parameters q L B N) (u:ℝ→VortexState)
      (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p→
    TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    LowerMatchingData q L B N p u eQ eT→
    ∀ψ:ℝ,∀n:ℕ,n<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    (∀t∈Icc (0:ℝ) T,∀j≤n,CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L j) 1 (μ 1 j i t)))∈SourceQuietChartClosure.sourceBox)→
    ∃Φ:Fin (n+1)→Fin 2→ℝ→ℝ,
      ((∀j:Fin (n+1),∀h:Fin 2,PhaseWitnessData q L δ 0 (T/Scales.tau q L j) Cphase Cres j N (Ω h) (μ h) (Φ j h)) ∧
      (∀j:Fin (n+1),ActualReceiverCenteredPaths.ChartRows q L T j μ (Φ j)) ∧
      ClosedParameterData q L T n μ Φ ∧ ActualParameterJetsData q L T n N Ω μ Φ ∧
      ∀j:Fin (n+1),∀φ:ℝ→ℝ,
        OriginalReceiverStoppedCharts.QuietLift q L j (μ 0) φ→EqOn φ (Φ j 0) (Icc (0:ℝ) T)) ∧
      QuietPatchBudgetData q L δ rn (2*CQ) N (Ω 0) (μ 0) ∧
      ∀j:Fin (n+1),QuietAngularPatchData q L rn 0 (T/Scales.tau q L j)
        (patchConstant (2*CQ) Cres) j (Ω 0) (μ 0) (Φ j 0) :=by
  obtain ⟨Cres,hCres,Cphase,hCphase,hFamilies⟩:=OriginalFamilyParameterCompatibilityHelper.exists_constants
  refine ⟨Cres,hCres,Cphase,hCphase,?_⟩
  intro q L B δ rn CQ N hq₁ hq hL hScale hδ hδmax hrn hrnmax hMargin hWidth
    p u eQ eT hQuiet hTagT hLower ψ n hn T hT hT1
  dsimp only
  intro hBoxT
  obtain ⟨Φ,hΦ,hRows,hClosed,hJets,hQuietEq⟩:=hFamilies hq hL hScale hδ hδmax hWidth
    p u eQ eT hQuiet hTagT hLower ψ n hn T hT hT1 hBoxT
  have hBudget:=quiet_budget hq hδ hδmax hrn hL hMargin hQuiet
  refine ⟨Φ,⟨hΦ,hRows,hClosed,hJets,hQuietEq⟩,hBudget,?_⟩
  intro j
  apply angular_bound hrn hrnmax hCres.le ((Nat.le_of_lt_succ j.isLt).trans hn.le)
    (by rw [zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L j).ne'];exact hT1)
    (hMargin j) hBudget (hΦ j 0)

end EulerLean.Patch.OriginalFamilyQuietPatchHelper

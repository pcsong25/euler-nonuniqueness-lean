import EulerLean.Patch.HierarchyQuietSelectedNeutralUpperC1
import EulerLean.Patch.HierarchyNormalizedSourceHessianAt
import EulerLean.Patch.SourceCenteredCarrierScalingC1

/-! Actual quiet angular averaging error on the SAME selected global lifts. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedAngularPatchC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology

open HierarchyQuietSelectedNeutralUpperC1 MaterialStreamHessian

def patchConstant (Cvar Cres:ℝ):ℝ:=33792*Cvar*Cres

/-- OUTPUT only: actual closed query geometry, moments and WHOLE raw Hessian. -/
def QuietPatchBudgetData (q L δ r Cvar:ℝ) (N:ℕ) (Ω:ℝ→Plane→ℝ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  ∀n:Fin (N+1),∀tin s:ℝ,time tin (Scales.tau q L n) s∈Icc (0:ℝ) 1→
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let t:=time tin τ s
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let Z:=TransportedCanonicalReference.reference 1 Ω t
    let Hn:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s
    let E:=(1024/(1/2:ℝ)^3+Hn)*(∑i:Fin 4,variance (ν i s))
    (∀i,Integrable (fun x:Plane=>μ n i t x • x) volume ∧
      Integrable (fun x:Plane=>ν i s x • x) volume ∧
      center (ν i s)=d⁻¹ • center (μ n i t) ∧
      Integrable (fun x:Plane=>μ n i t x*‖x-center (μ n i t)‖^2) volume ∧
      Integrable (fun x:Plane=>ν i s x*‖x-center (ν i s)‖^2) volume ∧
      variance (ν i s)=(d⁻¹)^2*variance (μ n i t) ∧
      0≤variance (μ n i t) ∧ 0≤variance (ν i s)) ∧
    (∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k i t x=0) ∧
    (∀i,centers (μ n) i t∈Metric.closedBall (Z+(Scales.R L n:Plane)) (δ*Scales.R L n)) ∧
    (∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers ν i s) r→ν i s x=0) ∧
    (∀i j:Fin 4,j≠i→(1/2:ℝ)≤‖centers ν i s-centers ν j s‖) ∧
    eLpNorm (fun y=>spatialHessian (Function.uncurry Vn) (s,y)) ⊤
      ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) (centers ν) s))<⊤ ∧
    MemLp (fun y=>spatialHessian (Function.uncurry Vn) (s,y)) ⊤
      ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) (centers ν) s)) ∧
    0≤Hn ∧ Hn≤256*(Scales.h L)^3 ∧
    0≤∑i:Fin 4,variance (ν i s) ∧
    (∑i:Fin 4,variance (ν i s))≤4*Cvar*(Scales.eta q L n)^2 ∧
    E≤33792*Cvar*(Scales.eta q L n)^2

private theorem quiet_budget {q L B δ r C ε η:ℝ} {N:ℕ} {hq0:1<q}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hr:0<r)
    (degrees:Finset ℕ) (hNumeric:QuietNumericalData q L B ε δ r η (2*C) degrees)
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
  have hH:=HierarchyNormalizedSourceHessianAt.bound_at hq hNumeric.1 hδ hδmax hr hn
    (hNumeric.2.2.2.2.1 n) strength (by intro i;fin_cases i <;> norm_num [strength])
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
    exact neg_nonpos.mpr (Scales.L_pos_of_log_eight_le hNumeric.1).le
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

/-- OUTPUT only: the quiet angular error on its SAME genuine global lift. -/
def QuietAngularPatchData (q L _r tin S CpatchQ:ℝ) (n:ℕ)
    (Ω:ℝ→Plane→ℝ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:ℝ→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let γ:=fun s=>CenteredChart.axesCLM (fun i=>centers ν i s)
  let p:=fun s:ℝ=>((Intrinsic.A (γ s).1.1 (γ s).1.2,ActualSaddle.U (γ s).1.1 (γ s).1.2,
    ActualSaddle.V (γ s).1.1 (γ s).1.2),(Φ (time tin τ s),(γ s).2))
  let e:=fun s j=>deriv (centroid (ν j)) s-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s j
  ∀s∈Ioo (-(tin/τ)) S,|HierarchySourcePhaseResidualC1.patch (p s) (e s)|≤CpatchQ*(Scales.eta q L n)^2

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

def QuietPatchRelativePhaseData (q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ : ℝ) (n N : ℕ)
    (Ω : Fin 2→ℝ→Plane→ℝ) (μ : Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) : Prop :=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let s0:=tin/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components tin τ d (μ h n)
  let un:=fun h=>velocity tin τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s j=>centers (ν h) j s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  ∃Φ:Fin 2→ℝ→ℝ,(∀h,PhaseWitnessData q L δ tin S Cphase Cres n N (Ω h) (μ h) (Φ h)) ∧ (
    let Θ:=fun h s=>Φ h (time tin τ s)
    let ΔΘ:=fun s=>Θ 1 s-Θ 0 s
    AbsolutelyContinuousOnInterval ΔΘ (-s0) S ∧ ContinuousOn ΔΘ (Icc (-s0) S) ∧
    ContDiffOn ℝ 1 ΔΘ (Ioo (-s0) S) ∧ ΔΘ (-s0)=0 ∧
    ∀s∈Ioo (-s0) S,∀Z:Fin 2→Plane,∀r ell:ℝ,
      0 < r → 0 < ell → r ≤ ell/8 → 4*(d*r) < δ*Scales.R L n →
      (∀h,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (Z h+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ h k j (time tin τ s) x=0)→
      (∀h j,centers (μ h n) j (time tin τ s)∈Metric.closedBall
        (Z h+(Scales.R L n:Plane)) (δ*Scales.R L n))→
      (∀h j,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers (ν h) j s) r→ν h j s x=0)→
      (∀h i j,j≠i→ell≤‖centers (ν h) i s-centers (ν h) j s‖)→
      let p:Fin 2→FullChartSmooth.Parameters:=fun h=>
        ((Intrinsic.A (γ h s).1.1 (γ h s).1.2,ActualSaddle.U (γ h s).1.1 (γ h s).1.2,
          ActualSaddle.V (γ h s).1.1 (γ h s).1.2),(Θ h s,(γ h s).2))
      let m:=fun h=>Vortex.centroid (y h s 0) (y h s 1) (y h s 2) (y h s 3)
      let Fℓ:=fun h=>HierarchyNormalizedRemoteSplit.centered tin τ d
        (HierarchyNormalizedRemoteSplit.lower q L n strength (μ h)) s (m h)
      let Fᵤ:=fun h=>HierarchyNormalizedRemoteSplit.centered tin τ d
        (HierarchyNormalizedRemoteSplit.upper q L N n strength (μ h)) s (m h)
      let Pℓ:=fun h=>SourcePhaseProjection.projected (p h) (Fℓ h)
      let Pᵤ:=fun h=>SourcePhaseProjection.projected (p h) (Fᵤ h)
      let e:=fun h j=>deriv (centroid (ν h j)) s-
        PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) s j
      let E:=fun h=>(1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r)
        (centers (ν h)) (Vn h) s)*(∑j,CorrectedEnergyStatic.variance (ν h j s))
      let ρ:=(SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0))+
        (Pℓ 1-Pℓ 0)+(Pᵤ 1-Pᵤ 0)+
        (HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0))
      let R:=SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1)+
        SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*((p 1).1.2.1-(p 0).1.2.1)+
        SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)+ρ
      (∀h,SourcePhaseProjection.projected (p h) (fun x=>Vn h s (m h+x))=Pℓ h+Pᵤ h) ∧
      |SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1|≤Clinear ∧
      |SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1|≤Clinear ∧
      |SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1|≤Clinear ∧
      HasDerivAt ΔΘ R s ∧ deriv ΔΘ s=R ∧
      |ρ|≤Cquad*((‖(p 1).2.2‖+‖(p 0).2.2‖)*‖(p 1).2.2-(p 0).2.2‖+
        ‖(p 0).2.2‖^2*‖SourceQuadraticOffsetDifference.shapeCoordinates (p 1)-
          SourceQuadraticOffsetDifference.shapeCoordinates (p 0)‖)+
        |Pℓ 1-Pℓ 0|+|Pᵤ 1-Pᵤ 0|+Cres*(E 1+E 0)) ∧
    ScaledQueryData q L tin S Cscaled Cevt n μ Φ ∧
    QuietAngularPatchData q L r tin S CpatchQ n (Ω 0) (μ 0) (Φ 0)

private theorem forget_four {α:Type*} {P Q R W:α→Prop}
    (h:∃x,P x ∧ Q x ∧ R x ∧ W x):∃x,P x ∧ Q x ∧ R x:=
  h.imp (fun _ hx=>⟨hx.1,hx.2.1,hx.2.2.1⟩)

private theorem attach_four {α:Type*} {P Q R W:α→Prop}
    (h:∃x,P x ∧ Q x ∧ R x) (hW:∀x,P x→W x):∃x,P x ∧ Q x ∧ R x ∧ W x:=
  h.imp (fun x hx=>⟨hx.1,hx.2.1,hx.2.2,hW x hx.1⟩)

private theorem forget_patch {q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ:ℝ}
    {n N:ℕ} {Ω:Fin 2→ℝ→Plane→ℝ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    (h:QuietPatchRelativePhaseData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ n N Ω μ):
    ScaledRelativePhaseData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt n N Ω μ:=
  forget_four h

private theorem append_patch {q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r Cvar:ℝ}
    {n N:ℕ} {Ω:Fin 2→ℝ→Plane→ℝ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    (hr:0<r) (hrmax:r≤1/16) (hCres:0≤Cres) (hn:n≤N)
    (hEnd:tin+Scales.tau q L n*S≤1) (hMargin:4*(Scales.d q L n*r)<δ*Scales.R L n)
    (hBudget:QuietPatchBudgetData q L δ r Cvar N (Ω 0) (μ 0))
    (h:ScaledRelativePhaseData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt n N Ω μ):
    QuietPatchRelativePhaseData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r
      (patchConstant Cvar Cres) n N Ω μ:=by
  apply attach_four h
  intro Φ hWitness
  exact angular_bound hr hrmax hCres hn hEnd hMargin hBudget (hWitness 0)

def SelectedQuietPatchCapability (q L B δ Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ:ℝ) (N:ℕ) (p:Parameters q L B N) (u:ℝ→VortexState)
    {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀tin S:ℝ,0≤tin→0≤S→
    0<tin+Scales.tau q L n*S→tin+Scales.tau q L n*S≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    (∀t∈Icc (0:ℝ) (tin+Scales.tau q L n*S),CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L n) 1 (μ 1 n i t)))∈SourceQuietChartClosure.sourceBox)→
    QuietPatchRelativePhaseData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt r CpatchQ n N Ω μ

theorem exists_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃Cupper>0,∃Cupperproj>0,
    ∃Cscaled>0,∃Cquad>0,∃Clinear≥1,∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let CpatchQ:=patchConstant Cvar Cres
    0<CpatchQ ∧
    let Cevt:=eventConstant Cvar
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      AuxiliaryData q L sEnt u ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      HierarchyQuietSelectedAdjacentLineC1.AdjacentLineCapability q L Bquiet δ c N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialAlignmentData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialComparisonData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPhaseCapability q L Bquiet δ Cphase N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedRelativePhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  ∧
      QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedScaledPhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      UpperData q L δ Cupper Cupperproj N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      QuietPatchBudgetData q L δ rn Cvar N (eQ pquiet).vorticity (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedQuietPatchCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  :=by
  obtain ⟨Cupper,hCupper,Cupperproj,hCupperproj,Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,
    Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,hChooser⟩:=HierarchyQuietSelectedNeutralUpperC1.exists_constants
      hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  have hPatchPos:0<patchConstant (2*Cquiet) Cres:=by dsimp only [patchConstant];positivity
  refine ⟨Cupper,hCupper,Cupperproj,hCupperproj,Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,
    Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,hPatchPos,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lrequest
  obtain ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hFamilies⟩:=hChooser Lrequest
  refine ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,?_⟩
  intro N
  obtain ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,hScaled,hNeutral,hUpper⟩:=hFamilies N
  have hBudget:=quiet_budget hq hδ hδmax hrn degrees hNumeric hQuiet
  have hrn16:rn≤1/16:=by linarith only [hrnmax,hapmax]
  have hNew:SelectedQuietPatchCapability q L (HierarchyQuietUnstableFacesC1.referenceConstant (2*Cquiet))
      δ Cphase Cres Cquad Clinear Cscaled (eventConstant (2*Cquiet)) rn
      (patchConstant (2*Cquiet) Cres) N pquiet u eQ eT:=by
    dsimp only [SelectedQuietPatchCapability]
    intro ψ n hn tin S htin hS hPos hEnd hBox
    exact append_patch hrn hrn16 hCres.le (Nat.le_of_lt_succ n.isLt) hEnd
      (hNumeric.2.2.2.2.1 n) hBudget (hScaled ψ n hn tin S htin hS hPos hEnd hBox)
  refine ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,?_,hNeutral,hUpper,hBudget,hNew⟩
  dsimp only [SelectedScaledPhaseCapability]
  intro ψ n hn tin S htin hS hPos hEnd hBox
  exact forget_patch (hNew ψ n hn tin S htin hS hPos hEnd hBox)

end EulerLean.Patch.HierarchyQuietSelectedAngularPatchC1

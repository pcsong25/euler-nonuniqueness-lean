import EulerLean.Patch.HierarchyQuietSelectedCoefficientPathsC1

/-! Actual current-prefix concentration at the SAME selected technical constant.
Only literal provisional geometric/growth stops are queried; original age is retained. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedCurrentConcentrationC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedNeutralUpperC1
open HierarchyQuietSelectedAngularPatchC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology

open HierarchyQuietSelectedCoefficientPathsC1 HierarchySourceCurrentWeightedDefectC1
open HierarchySourceCurrentWeightedTotalBudgetC1 HierarchySourceCurrentWeightedAllowanceC1

/-- OUTPUT only: actual first/square rows precede every normalized query. -/
def CurrentMomentData (q L T:ℝ) (n:ℕ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  ∀h,∀t∈Icc (0:ℝ) T,∀i,
    let d:=Scales.d q L n
    let ρ:=density d 1 (μ h n i t)
    Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
    Integrable (fun y:Plane=>ρ y • y) volume ∧ center ρ=d⁻¹ • center (μ h n i t) ∧
    Integrable (fun x:Plane=>μ h n i t x*‖x-center (μ h n i t)‖^2) volume ∧
    Integrable (fun y:Plane=>ρ y*‖y-center ρ‖^2) volume ∧
    variance ρ=(d⁻¹)^2*variance (μ h n i t) ∧ 0≤variance (μ h n i t) ∧ 0≤variance ρ

/-- OUTPUT only: the literal original-age budget and strict improvement. -/
def CurrentConcentrationData (q L δ rn c C Cfr hStar sEnt tin S:ℝ) (n:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let T:=tin+τ*S
  let Sf:=T/τ
  let B:=HierarchyQuietUnstableFacesC1.referenceConstant (2*C)
  let b:=B*Scales.ReferenceBox.width q L n
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ 1 n)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω 1 t))
  CurrentMomentData q L T n μ ∧
  RawData q L rn (2*C) T n (μ 1) (Ω 1) ∧
  BudgetData q L rn (2*C) c tin S sEnt cw CW hStar b n (μ 1) (Ω 1) ∧
  AllowanceData q L rn (HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda)
    tin S B n (μ 1) (Ω 1) ∧
  (0<T→HierarchySourceConcentrationC1.Concentration (Scales.eta q L n) rn C Sf ν un ∧
    HierarchySourceCurrentWeightedOtherStopsC1.ImprovementData q L rn C T n (μ 1) ∧
    ∀t∈Icc (0:ℝ) T,
      ‖SourceMeanCenter.center (μ 1 n) t-TransportedCanonicalReference.reference 1 (Ω 1) t-
        (Scales.R L n:Plane)‖≤δ*Scales.R L n/4 ∧
      ∀i:Fin 4,(∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
        (TransportedCanonicalReference.reference 1 (Ω 1) t+(Scales.R L n:Plane))
        (3*δ*Scales.R L n/4)→μ 1 n i t x=0) ∧
        SourceEssentialSupport.essentialSupport (μ 1 n i t)⊆Metric.ball
          (TransportedCanonicalReference.reference 1 (Ω 1) t+(Scales.R L n:Plane)) (δ*Scales.R L n))

/-- Honest simultaneous raw stops on the SAME selected original histories. -/
def SelectedCurrentConcentrationCapability (q L B δ rn c C Cfr hStar sEnt:ℝ) (N:ℕ)
    (p:Parameters q L B N) (u:ℝ→VortexState) {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀tin S:ℝ,0≤tin→0≤S→
    tin+Scales.tau q L n*S≤1→tin/Scales.tau q L n≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    let T:=tin+Scales.tau q L n*S
    let A:=fun h s=>action q L n (μ h) (time tin (Scales.tau q L n) s)
    let U:=fun h s=>unstable q L n (μ h) (time tin (Scales.tau q L n) s)
    let V:=fun h s=>stable q L n (μ h) (time tin (Scales.tau q L n) s)
    let Δ:=fun s=>U 1 s-U 0 s
    let a:=fun s=>SourceSaddleRateDifference.effectiveRate (A 1 s,U 1 s,V 1 s) (A 0 s,U 0 s,V 0 s)
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,axes q L n (μ 1) t∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,core n t≤Scales.d q L n*(rn/2))→
    (∀t∈Icc (0:ℝ) T,(∑i:Fin 4,variance (μ 1 n i t))≤8*C*(Scales.a q L n)^2)→
    (∀t∈Ioo (0:ℝ) T,∀k∈(Finset.range (N+1)).erase (n:ℕ),∀i j:Fin 4,j≠i→
      c*Scales.d q L k+2*core k t≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀s∈Icc (0:ℝ) S,s≤sEnt→|Δ s|≤2*hStar)→
    (∀s∈Icc sEnt S,(cw/2)*Scales.epsilon q L n≤CurrentWeightedDifferenceIntegral.weight a s*Δ s ∧
      CurrentWeightedDifferenceIntegral.weight a s*Δ s≤2*CW*Scales.epsilon q L n)→
    (sEnt≤S→Δ S≤hStar)→
    CurrentConcentrationData q L δ rn c C Cfr hStar sEnt tin S n Ω μ

private theorem selected_bound {q L B δ rn c C Cfr hStar sEnt Cr ε η:ℝ} {N:ℕ} {hq₁:1<q}
    (_hq:3≤q) (hδ:0<δ) (hrn:0<rn)
    (hB:B=HierarchyQuietUnstableFacesC1.referenceConstant (2*C))
    (degrees:Finset ℕ) (hNumeric:QuietNumericalData q L B ε δ rn η (2*C) degrees)
    {p:Parameters q L B N} {u:ℝ→VortexState}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hQuiet:QuietData q L B δ rn C N eQ p)
    (hTagT:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hCapability:CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn C Cr):
    SelectedCurrentConcentrationCapability q L B δ rn c C Cfr hStar sEnt N p u eQ eT:=by
  classical
  dsimp only [SelectedCurrentConcentrationCapability]
  intro ψ n hn tin S htin hS hEnd hPre
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let Ω0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyEulerParameterFamily.initial q L B p
    else TriggeredHierarchyInitialData.initial q L B p (u 0) ψ
  let X:=fun (h:Fin 2)=>if h=0 then (eQ p).flow else (eT ψ).flow
  let Y:=fun (h:Fin 2)=>if h=0 then (eQ p).inverseFlow else (eT ψ).inverseFlow
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let T:=tin+Scales.tau q L n*S
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let Z:=fun h=>TransportedCanonicalReference.reference 1 (Ω h)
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
  intro hMacroStop hBoxStop hCoreStop hVarStop hGapStop hEarly hLate hTerminal
  have hτ:0<τ:=Scales.tau_pos q L n
  have hd:0<d:=Scales.d_pos q L n
  have hT0:0≤T:=add_nonneg htin (mul_nonneg hτ.le hS)
  have hTime (t:ℝ) (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hEnd⟩
  have hMacro (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z h t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ h k i t x=0:=by
    let j:Fin (N+1):=⟨k,Nat.lt_succ_of_le hk⟩
    apply (((hReg h j).2.2.2.2.2.1 t (hTime t ht) _
      (mul_nonneg hδ.le (Scales.R_pos L k).le)).mp ?_) i
    fin_cases h
    · exact (hQData t (hTime t ht) j).2.2.1.le
    · exact hMacroStop t ht k hk
  have hTop (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):MemLp (μ h n i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hAll h).1
      ((hAll h).2.2.2.2.2.1 n i) ((hAll h).2.2.2.2.2.2.1 n hn.le i).2.1 t (hTime t ht)).1
  have hMoment:CurrentMomentData q L T n μ:=by
    intro h t ht i
    have hFirst:=(hReg h n).2.2.2.2.2.2.2.2.1 t (hTime t ht) i
    have hp:=ActiveTransportTransfer.properties_of_original_transport ((hAll h).1.inverse_at t (hTime t ht))
      ((hAll h).2.2.2.2.2.1 n i t (hTime t ht))
      (memLp_one_iff_integrable.mp ((hAll h).2.2.2.2.2.2.1 n hn.le i).1)
      ((hAll h).2.2.2.2.2.2.1 n hn.le i).2.2.1
    have hh:=SourceProbabilityMoments.variance_and_twentyFourth hd (hTop h t ht i)
      (hMacro h t ht n hn.le i) hp.2.1
    exact ⟨hFirst.1,hFirst.2.1,hFirst.2.2,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1⟩
  have hBox (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T):axes q L n (μ h) t∈SourceQuietChartClosure.sourceBox:=by
    fin_cases h
    · exact interior_subset (hQData t (hTime t ht) n).1
    · exact hBoxStop t ht
  have hSupp (h:Fin 2) (v:ℝ) (hv:v∈Icc (0:ℝ) (T/τ)) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.ball
        (centers (SourceNormalizationExteriorC1.components 0 τ d (μ h n)) i v) rn→
        SourceNormalizationExteriorC1.components 0 τ d (μ h n) i v x=0:=by
    let t:=time 0 τ v
    have ht:t∈Icc (0:ℝ) T:=by
      constructor
      · simpa only [t,time,zero_add] using mul_nonneg hτ.le hv.1
      · dsimp only [t,time]
        rw [zero_add]
        simpa only [mul_comm] using (le_div_iff₀ hτ).mp hv.2
    have hPhysical:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μ h n) i t) (d*(rn/2))→μ h n i t x=0:=by
      apply (((hReg h n).2.2.2.2.1 t (hTime t ht) _ (mul_nonneg hd.le (half_pos hrn).le)).mp ?_) i
      fin_cases h
      · exact (hQData t (hTime t ht) n).2.1.le
      · exact hCoreStop t ht
    have hh:=(SourceCenteredCarrierScalingC1.properties hd (hTop h t ht i)
      (hMacro h t ht n hn.le i)).2.2.2.mp hPhysical
    filter_upwards [hh] with x hx hout
    exact hx (fun hin=>hout (Metric.closedBall_subset_ball (half_lt_self hrn) hin))
  have hSame (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (k:ℕ)
      (hk:k∈(Finset.range (N+1)).erase (n:ℕ)) (i:Fin 4):
      ∀ᵐy∂(volume:Measure Plane),μ 1 k i t y≠0→∀j∈Finset.univ.erase i,
        ∀ᵐx∂(volume:Measure Plane),μ 1 k j t x≠0→c*Scales.d q L k≤‖y-x‖:=by
    have hkN:k≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))
    let jK:Fin (N+1):=⟨k,Nat.lt_succ_of_le hkN⟩
    let σ:=SourceSupportRadiusContinuity.rawRadius (μ0 1 k)
      (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))) (centers (μ 1 k)) t
    have hCore (j:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μ 1 k) j t) σ→μ 1 k j t x=0:=
      (((hReg 1 jK).2.2.2.2.1 t (hTime t (Ioo_subset_Icc_self ht)) σ
        (SourceSupportRadiusContinuity.rawRadius_nonneg _ _ _ _)).mp le_rfl) j
    filter_upwards [hCore i] with y hy hyA j hj
    filter_upwards [hCore j] with x hx hxA
    have hyB:‖y-centers (μ 1 k) i t‖≤σ:=by
      have hm:y∈Metric.closedBall (centers (μ 1 k) i t) σ:=by
        by_contra hout
        exact hyA (hy hout)
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hm
    have hxB:‖x-centers (μ 1 k) j t‖≤σ:=by
      have hm:x∈Metric.closedBall (centers (μ 1 k) j t) σ:=by
        by_contra hout
        exact hxA (hx hout)
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hm
    have hg:=hGapStop t ht k hk i j (Finset.ne_of_mem_erase hj)
    change c*Scales.d q L k+2*σ≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖ at hg
    have htri:=norm_sub_le_norm_sub_add_norm_sub (centers (μ 1 k) i t) y (centers (μ 1 k) j t)
    have htri2:=norm_sub_le_norm_sub_add_norm_sub y x (centers (μ 1 k) j t)
    rw [norm_sub_rev (centers (μ 1 k) i t) y] at htri
    nlinarith only [hg,htri,htri2,hyB,hxB]
  have hDisk (i:Fin 4):μ0 1 n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      ((Scales.R L n:Plane)+d • CenteredGeometry.configuration 1 (p.val n) 0 0 0 i):=by
    apply Eventually.of_forall
    intro x
    simp only [μ0,if_neg (by norm_num:(1:Fin 2)≠0),TriggeredHierarchyFiniteTagDataC1.initialTag,dif_pos hn.le,
      TriggeredHierarchyInitialData.initialTag,TriggeredHierarchyInitialData.centers,if_neg hn.ne,
      QuietHierarchyEulerParameterFamily.radii,QuietHierarchyEulerParameterFamily.centers,
      TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,d,sub_eq_add_neg]
  have hUinit:|p.val n|≤1/16:=(p.property n).trans (hNumeric.2.2.2.2.2.2.2.2.2.1 n).le
  have hRef (v:ℝ) (hv:v∈Icc (0:ℝ) S):|unstable q L n (μ 0) (time tin τ v)|≤
      HierarchyQuietUnstableFacesC1.referenceConstant (2*C)*Scales.ReferenceBox.width q L n:=by
    have ht:time tin τ v∈Icc (0:ℝ) 1:=⟨add_nonneg htin (mul_nonneg hτ.le hv.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hτ.le)).trans hEnd⟩
    have htT:time tin τ v∈Icc (0:ℝ) T:=⟨ht.1,
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hτ.le)⟩
    have hy:(fun i=>center (density d 1 (μ 0 n i (time tin τ v))))=
        QuietHierarchyEulerParameterFamily.normalizedCenters eQ p (time tin τ v) n:=by
      funext i
      simpa only [μ,ite_true,QuietHierarchyInitialCarrier.tag,dif_pos hn.le,
        QuietHierarchyEulerParameterFamily.normalizedCenters,QuietHierarchyEulerParameterFamily.radii,
        CorrectedEnergyStatic.center,d] using (hMoment 0 (time tin τ v) htT i).2.2.1
    change |ContinuousUnstableObservable.value (CenteredChart.axesCLM
      (fun i=>center (density d 1 (μ 0 n i (time tin τ v))))).1|≤_
    rw [hy]
    simpa only [QuietHierarchyEulerParameterFamily.unstable,hB] using
      hQuiet.2.2.2.2.2.2.2.2.2.1 (time tin τ v) ht n
  have hCur:=hCapability zero_lt_one le_rfl hn.le htin hS hEnd hPre Ω Ω0 X Y
    (fun h=>(hAll h).1) (fun h=>(hAll h).2.1) (fun h=>(hAll h).2.2.1) (fun h=>(hAll h).2.2.2.1)
    μ μ0 (fun h k _ i=>(hAll h).2.2.2.2.2.1 k i)
    (fun h=>Eventually.of_forall fun x=>congrFun (hAll h).2.2.2.2.1 x)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.2.1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.2.2)
    hMacro hSame hBox hSupp (by intro t ht;simpa only [show (4:ℝ)*(2*C)=8*C by ring] using hVarStop t ht)
    (Scales.R L n:Plane) (p.val n) 0 hUinit hDisk (Scales.epsilon q L n)
    (Scales.epsilon_pos (Scales.L_pos_of_log_eight_le hNumeric.1) q n) hRef hEarly hLate hTerminal
  exact ⟨hMoment,hCur.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1,hCur.1.1.1.2,hCur.1.1.2,
    fun hPos=>⟨hCur.1.2 hPos,(hCur.2 hPos).1,(hCur.2 hPos).2 rfl⟩⟩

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
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoefficientPathsCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentConcentrationCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  :=by
  obtain ⟨Cupper,hCupper,Cupperproj,hCupperproj,Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,
    Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,hPatchPos,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,hChooser⟩:=HierarchyQuietSelectedCoefficientPathsC1.exists_constants
      hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨Cupper,hCupper,Cupperproj,hCupperproj,Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,
    Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,hPatchPos,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lrequest
  obtain ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hFamilies⟩:=hChooser Lrequest
  refine ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,?_⟩
  intro N
  obtain ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,hScaled,hNeutral,hUpper,hBudget,hPatch,hPaths⟩:=hFamilies N
  exact ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,hScaled,hNeutral,hUpper,hBudget,hPatch,hPaths,
    selected_bound hq hδ hrn rfl degrees hNumeric hQuiet hTop.2.1 hCapability⟩

end EulerLean.Patch.HierarchyQuietSelectedCurrentConcentrationC1

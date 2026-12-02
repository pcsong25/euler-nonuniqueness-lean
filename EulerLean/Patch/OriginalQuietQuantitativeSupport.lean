import EulerLean.Patch.OriginalTimewiseCoreSupport
import EulerLean.Patch.HierarchyQuietSelectedAngularPatchC1
import EulerLean.Patch.HierarchyAllQuietOtherStopsC1

/-! The genuine quiet-family concentration packet retains its sharp
eta^(1/45) physical core on every original disk and the whole unit interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalQuietQuantitativeSupport
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedAngularPatchC1
open QuietHierarchyEulerParameterFamily HierarchySourceCurrentWeightedDefectC1
open scoped ENNReal Topology

/-- Requery the cofinal generic quiet supplier on the SAME original
transported family. The full concentration packet precedes physical support. -/
theorem on_original_quiet {q L B δ rn C C0 c ε η:ℝ} {N:ℕ} {hq₀:1<q}
    (hrmax:rn≤1/32) (hc:c≤1/4)
    (hB:B≤HierarchyQuietUnstableFacesC1.referenceConstant (2*C))
    (degrees:Finset ℕ) (hNum:QuietNumericalData q L B ε δ rn η (2*C) degrees)
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p:Parameters q L B N} (hQ:QuietData q L B δ rn C N eQ p)
    (hBudget:QuietPatchBudgetData q L δ rn (2*C) N (eQ p).vorticity (QuietHierarchyInitialCarrier.tag eQ p))
    (hGeneric:HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L C0 c δ rn C) :
    let μ:=QuietHierarchyInitialCarrier.tag eQ p
    let Ω:=(eQ p).vorticity
    (∀n:Fin (N+1),HierarchySourceConcentrationC1.Concentration (eta q L n) rn C (1/tau q L n)
      (SourceNormalizationExteriorC1.components 0 (tau q L n) (d q L n) (μ n))
      (velocity 0 (tau q L n) (d q L n) (fun t=>canonicalVelocity (Ω t)))) ∧
    ∀ n:Fin (N+1),∀ t∈Icc (0:ℝ) 1,
      (∀i:Fin 4,OriginalTimewiseCoreSupport.CoreAt q L (C*(2:ℝ)^(2/5:ℝ)) n (μ n i t)) ∧
      |action q L n μ t-1|<1/32 ∧ |stable q L n μ t|<1/32 ∧ ‖offset q L n μ t‖<1/32 := by
  classical
  dsimp only
  let μ:=QuietHierarchyInitialCarrier.tag eQ p
  let μ₀:=QuietHierarchyInitialCarrier.initialTag q L B p
  let Ω:=(eQ p).vorticity
  let Z:=TransportedCanonicalReference.reference 1 Ω
  obtain ⟨hF,hΩ,h1,hTop,hInit,hTr,hProps,_⟩:=QuietHierarchyFiniteTagDataC1.properties
    hQ.2.1 hQ.2.2.2.2.2.2.2.2.1 p
  have hTime (k:ℕ)(s:ℝ)(hs:s∈Icc (0:ℝ) (1/tau q L k)):time 0 (tau q L k) s∈Icc (0:ℝ) 1:=by
    simpa only [time,zero_add,Set.mem_Icc] using
      And.intro (mul_nonneg (tau_pos q L k).le hs.1)
        ((mul_comm _ _).le.trans ((le_div_iff₀ (tau_pos q L k)).mp hs.2))
  have hCarrier (t:ℝ)(ht:t∈Icc (0:ℝ) 1)(k:ℕ)(hk:k≤N)(i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(R L k:Plane)) (δ*R L k)→μ k i t x=0:=by
    have hb:=hBudget ⟨0,Nat.zero_lt_succ N⟩ t 0 (by simpa only [time,mul_zero,add_zero] using ht)
    simpa only [time,mul_zero,add_zero] using hb.2.1 k hk i
  have hTopNow (k:ℕ)(hk:k≤N)(i:Fin 4)(t:ℝ)(ht:t∈Icc (0:ℝ) 1):MemLp (μ k i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hF (hTr k i) (hProps k hk i).2.1 t ht).1
  have hQuiet (k:ℕ)(hk:k≤N)(s:ℝ)(hs:s∈Icc (0:ℝ) (1/tau q L k)):
      let ν:=SourceNormalizationExteriorC1.components 0 (tau q L k) (d q L k) (μ k)
      (∃A U V θ:ℝ,∃ξ:Plane,|A-1|≤1/16 ∧ |U|≤1/16 ∧ |V|≤1/16 ∧ ‖ξ‖≤1/16 ∧
        CenteredChart.axesCLM (fun j=>centers ν j s)=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ))) ∧
      ∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers ν i s) rn→ν i s x=0:=by
    let kf:Fin (N+1):=⟨k,Nat.lt_succ_of_le hk⟩
    have ht:=hTime k s hs
    have hb:=hBudget kf 0 s ht
    have hBox:=interior_subset (hQ.2.2.2.2.2.2.2.2.2.2 _ ht kf).1
    obtain ⟨_,_,hA,hU,hV,hξ,θ,hChart⟩:=SourceQuietChartPaths.coordinates hBox
    refine ⟨⟨_,_,_,θ,_,hA,hU,hV,hξ,?_⟩,hb.2.2.2.1⟩
    simpa only [axes,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers] using hChart
  have hGap:=SourceChartPhysicalPairGapC1.all_times hrmax hF μ μ₀ (fun k hk i=>hTr k i)
    (fun k hk i=>(hProps k hk i).2.1) (fun t k _=>Z t+(R L k:Plane)) (fun _ k _=>δ*R L k)
    hCarrier hQuiet
  have hRows (n:Fin (N+1)):
      HierarchySourceConcentrationC1.Concentration (eta q L n) rn C (1/tau q L n)
        (SourceNormalizationExteriorC1.components 0 (tau q L n) (d q L n) (μ n))
        (velocity 0 (tau q L n) (d q L n) (fun t=>canonicalVelocity (Ω t))) ∧
      ∀s∈Icc (0:ℝ) (1/tau q L n),
        |action q L n μ (time 0 (tau q L n) s)-1|<1/32 ∧
        |stable q L n μ (time 0 (tau q L n) s)|<1/32 ∧
        ‖offset q L n μ (time 0 (tau q L n) s)‖<1/32 := by
    have hn:(n:ℕ)≤N:=Nat.le_of_lt_succ n.isLt
    let τ:=tau q L n
    let S:=Icc (0:ℝ) (1/τ)
    let γ:=fun s=>axes q L n μ (time 0 τ s)
    have hγ:∀s∈S,γ s∈SourceQuietChartClosure.sourceBox:=
      fun s hs=>interior_subset (hQ.2.2.2.2.2.2.2.2.2.2 _ (hTime n s hs) n).1
    obtain ⟨θ,hCoord⟩:=SourceQuietChartPaths.exists_phase γ S hγ
    have hAxEq (t:ℝ)(ht:t∈Icc (0:ℝ) 1):axes q L n μ t=CenteredChart.axesCLM (normalizedCenters eQ p t n):=by
      apply congrArg CenteredChart.axesCLM
      funext i
      have hm:=((hBudget n t 0 (by simpa only [time,mul_zero,add_zero] using ht)).1 i).2.2.1
      simpa only [SourceNormalizationExteriorC1.components,time,mul_zero,add_zero,μ,
        QuietHierarchyInitialCarrier.tag,dif_pos hn,radii,normalizedCenters,CorrectedEnergyStatic.center,Fin.eta] using hm
    have hUb (s:ℝ)(hs:s∈S):|ContinuousUnstableObservable.value (γ s).1|≤
        HierarchyQuietUnstableFacesC1.referenceConstant (2*C)*ReferenceBox.width q L n:=by
      dsimp only [γ]
      rw [hAxEq _ (hTime n s hs)]
      exact (hQ.2.2.2.2.2.2.2.2.2.1 _ (hTime n s hs) n).trans
        (mul_le_mul_of_nonneg_right hB (add_nonneg
          (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)))
    have hDisk (i:Fin 4):μ₀ n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (a q L n)
        ((R L n:Plane)+d q L n • CenteredGeometry.configuration 1 (p.val n) 0 0 0 i):=
      Eventually.of_forall (fun x=>by
        simp only [μ₀,QuietHierarchyInitialCarrier.initialTag,dif_pos hn,QuietHierarchyEulerParameterFamily.centers,
          TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg])
    have hResult:=hGeneric zero_lt_one le_rfl hn hF hΩ h1 hTop μ μ₀ (fun k _ i=>hTr k i)
      (Eventually.of_forall (fun x=>congrFun hInit x))
      (fun k hk i=>(hProps k hk i).1) (fun k hk i=>(hProps k hk i).2.1)
      (fun k hk i=>(hProps k hk i).2.2.1) (fun k hk i=>(hProps k hk i).2.2.2.1)
      (fun k hk i=>(hProps k hk i).2.2.2.2.1) (fun k hk i=>(hProps k hk i).2.2.2.2.2)
      hCarrier (by
        intro t ht k hk i
        have hkN:k≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
        have hd:0<d q L k:=d_pos q L k
        exact (hGap t (Ioo_subset_Icc_self ht) k hkN i).mono (fun y hy hActive j hj=>
          (hy hActive j hj).mono (fun z hz hzActive=>
            (mul_le_mul_of_nonneg_right hc hd.le).trans (hz hzActive))))
      (fun t ht=>(hQ.2.2.2.2.2.2.2.2.2.2 t ht n).2.2.2.le)
      (p.val n) 0 ((p.property n).trans (hNum.2.2.2.2.2.2.2.2.2.1 n).le) hDisk
      (fun s hs=>(hQuiet n hn s hs).2)
      (fun s=>Intrinsic.A (γ s).1.1 (γ s).1.2) (fun s=>ContinuousUnstableObservable.value (γ s).1)
      (fun s=>CanonicalQuietStopMonitorsC1.stableValue (γ s).1) θ (fun s=>(γ s).2)
      (fun s hs=>(hCoord s hs).1) hUb (fun s hs=>(hCoord s hs).2.2.1)
      (fun s hs=>(hCoord s hs).2.2.2.1) (fun s hs=>by
        simpa only [γ,axes,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers] using
          (hCoord s hs).2.2.2.2)
    refine ⟨hResult.2.2.2.1,?_⟩
    intro s hs
    have hShape:=hResult.2.2.2.2.2.2.2.1 s hs
    exact ⟨hShape.1,hShape.2.1,hShape.2.2.1⟩
  refine ⟨fun n=>(hRows n).1,?_⟩
  intro n t ht
  let s:=t/tau q L n
  have hs:s∈Icc (0:ℝ) (1/tau q L n):=
    ⟨div_nonneg ht.1 (tau_pos q L n).le,(div_le_div_iff_of_pos_right (tau_pos q L n)).mpr ht.2⟩
  have hClock:time 0 (tau q L n) s=t:=by simp only [s,time,zero_add,mul_div_cancel₀ _ (tau_pos q L n).ne']
  refine ⟨?_,?_⟩
  · intro i
    have hCore:=OriginalTimewiseCoreSupport.from_concentration (hRows n).1 s hs i
      (hClock.symm ▸ hTopNow n (Nat.le_of_lt_succ n.isLt) i t ht)
      (hClock.symm ▸ hCarrier t ht n (Nat.le_of_lt_succ n.isLt) i)
    rwa [hClock] at hCore
  · have hShape:=(hRows n).2 s hs
    rwa [hClock] at hShape

end EulerLean.Patch.OriginalQuietQuantitativeSupport

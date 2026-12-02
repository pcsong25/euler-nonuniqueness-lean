import EulerLean.Patch.OriginalTopTestedEndpoint
import EulerLean.Patch.TriggeredHierarchyCommonMacroPrefixC1
import EulerLean.Scales.TriggeredInitialCarrierParameters
import EulerLean.Patch.OriginalMaterialDonorQuery

/-! Top donor from lower ordinary monitors alone.
The true top macro radius is continued using its own strict endpoint
improvement. No top macro/core/pair monitor is an incoming premise. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalTopLowerMonitors
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open CorrectedEnergyStatic SourceNormalizationJetsC1 MatchedTriggeredOutgoingImpulse
open TriggeredOutgoingFullAgeImpulseHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- Convert the GIVEN genuine tested-top capability at its literal fixed
Rp/Cp/Cg/K and original family. Numerical initial margins are actual scale
bounds, not a future top guard; no witness or source is reselected. -/
theorem from_given_top {q L B δ rn ap Rpair Cpair Cstar K T:ℝ} {N:ℕ} {hq0:1<q}
    (hq:3≤q) (hL0:0≤L) (hδ:0<δ) (hRap:Rpair≤ap/64)
    (hb:∀j:ℕ,B*ReferenceBox.width q L j<1/16)
    (u:ℝ→VortexState)
    (hMargin:∀j:ℕ,Scales.a q L j+max 2 ‖ConfigurationField.centralState (u 0).1 (u 0).2‖*
      Scales.d q L j≤δ*Scales.R L j/2)
    (hT:0<T) (hT1:T≤1) (p:Parameters q L B N)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ:ℝ) :
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
      let Z:=TransportedCanonicalReference.reference 1 Ω
      let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (ClusterCorrectedTransport.centers (μ k))
      let macroRadius:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (fun _ t=>Z t+(Scales.R L k:Plane))
      let axes:=fun k t=>CenteredChart.axesCLM (fun j=>center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))
      (∀H:ℝ,0<H→H≤T→
        (∀t∈Icc (0:ℝ) H,∀j≤N,macroRadius j t≤δ*Scales.R L j)→
        (∀t∈Icc (0:ℝ) H,∀j<N,axes j t∈SourceQuietChartClosure.sourceBox ∧ core j t≤Scales.d q L j*(rn/2))→
(∀t∈Icc (0:ℝ) H,
        TransportedCanonicalReference.reference H Ω t=Z t ∧
        CanonicalClusterExteriorReferenceC1.reference H Ω (Scales.Gamma q L N) (μ N) 0 t=
          CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0 t) ∧
      (let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L N*strength i) (fun i=>μ N i 0);
        Integrable (fun x:Plane=>ω x •x) volume ∧ (∫x:Plane,ω x •x)=0) ∧
      TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K H N μ Ω u (Circle.exp ψ) ∧
      TriggeredHierarchyTopImprovementOnPrefixC1.StrictData q L δ ap Rpair Cstar K H N μ μ0 Ω ∧
      (∀t∈Icc (0:ℝ) H,∀i j:Fin 4,i≠j→(ap/2)*Scales.d q L N<‖center (μ N i t)-center (μ N j t)‖) ∧
      ∀ k:ℕ,N=k+1→∀ Cgeometry:ℝ,
        0<H/Scales.tau q L N ∧
        Cstar*((Scales.eta q L N)^2+HierarchyRemoteClockCapsC1.clockCap q L N*(H/Scales.tau q L N))≤1/8 ∧
        OutgoingStageData q L H 0 (H/Scales.tau q L N) rn ap Rpair Cpair Cstar K ((Scales.eta q L N)^2) N N Ω μ u (Circle.exp ψ) ∧
        FullAgeImpulseData H q L δ 0 Cgeometry K 0 0 (H/Scales.tau q L N) N k Ω μ) →
      (∀t∈Icc (0:ℝ) T,∀k<N,macroRadius k t≤δ*Scales.R L k)→
      (∀t∈Icc (0:ℝ) T,∀k<N,axes k t∈SourceQuietChartClosure.sourceBox ∧ core k t≤Scales.d q L k*(rn/2))→
      ((∀t∈Icc (0:ℝ) T,
        TransportedCanonicalReference.reference T Ω t=Z t ∧
        CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0 t=
          CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0 t) ∧
      (let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L N*strength i) (fun i=>μ N i 0);
        Integrable (fun x:Plane=>ω x •x) volume ∧ (∫x:Plane,ω x •x)=0) ∧
      TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ) ∧
      TriggeredHierarchyTopImprovementOnPrefixC1.StrictData q L δ ap Rpair Cstar K T N μ μ0 Ω ∧
      (∀t∈Icc (0:ℝ) T,∀i j:Fin 4,i≠j→(ap/2)*Scales.d q L N<‖center (μ N i t)-center (μ N j t)‖) ∧
      ∀ k:ℕ,N=k+1→∀ Cgeometry:ℝ,
        0<T/Scales.tau q L N ∧
        Cstar*((Scales.eta q L N)^2+HierarchyRemoteClockCapsC1.clockCap q L N*(T/Scales.tau q L N))≤1/8 ∧
        OutgoingStageData q L T 0 (T/Scales.tau q L N) rn ap Rpair Cpair Cstar K ((Scales.eta q L N)^2) N N Ω μ u (Circle.exp ψ) ∧
        FullAgeImpulseData T q L δ 0 Cgeometry K 0 0 (T/Scales.tau q L N) N k Ω μ) ∧
      (∀k:ℕ,N=k+1→∀Cgeometry Ctail:ℝ,
        OriginalMaterialDonorQuery.DonorWindow q L δ rn ap K Rpair Cpair Cstar Cgeometry Ctail
          0 0 0 0 ψ T N k Ω μ μ0 u) := by
  dsimp only
  intro hTested hLowerMacro hLower
  let Ω := (e ψ).vorticity
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ0 := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let Z := TransportedCanonicalReference.reference 1 Ω
  let ρ := SourceSupportRadiusContinuity.rawRadius (μ0 N) F (fun _ t=>Z t+(R L N:Plane))
  let Good : Set ℝ := ρ ⁻¹' Iic (δ*R L N)
  obtain ⟨hF,hΩ,h1,hTop,_,hTr,hTags,_⟩ :=
    TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  obtain ⟨_,_,_,hMacroC,_,hMI,_,_,_,_,_,_,_,_⟩ :=
    CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L N) hF hΩ h1 hTop
      (μ N) (μ0 N) (hTr N) (fun i=>(hTags N le_rfl i).1)
      (fun i=>(hTags N le_rfl i).2.1) (fun i=>(hTags N le_rfl i).2.2.1)
      (fun i=>(hTags N le_rfl i).2.2.2.1) (fun i=>(hTags N le_rfl i).2.2.2.2.1)
      (fun i=>(hTags N le_rfl i).2.2.2.2.2) (R L N:Plane)
  have hC : ContinuousOn ρ (Icc (0:ℝ) T) := hMacroC.mono (Icc_subset_Icc_right hT1)
  obtain ⟨M,_,_,hPrefix,_,_,hStart⟩ :=
    TriggeredHierarchyCommonMacroPrefixC1.common_prefix (p:=p) (v:=u 0) hq hL0 hδ hb hMargin he
  have hInitial : ρ 0<δ*R L N := by
    have hR := mul_pos hδ (R_pos L N)
    have hBound : ρ 0≤3*δ*R L N/4 :=
      (hMI 0 ⟨le_rfl,zero_le_one⟩ _ (by nlinarith only [hR] : (0:ℝ)≤3*δ*R L N/4)).mpr (by
        intro i
        simpa only [μ,TriggeredHierarchyFiniteTagDataC1.tag,dif_pos (le_refl N)] using
          (hStart ψ 0 ⟨le_rfl,hPrefix.le⟩ ⟨N,Nat.lt_succ_self N⟩ i).1)
    linarith only [hBound,hR]
  have hClosed : IsClosed (Good∩Icc (0:ℝ) T) := by
    simpa only [Good,inter_comm] using
      hC.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hAll : Icc (0:ℝ) T⊆Good :=
    hClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hInitial.le (by
      intro t ht hPast
      have hStrict : ρ t<δ*R L N := by
        by_cases ht0 : t=0
        · simpa only [ht0] using hInitial
        · have htp : 0<t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have hWhole (z:ℝ) (hz:z∈Icc (0:ℝ) t) (j:ℕ) (hj:j≤N) :
              SourceSupportRadiusContinuity.rawRadius (μ0 j) F (fun _ s=>Z s+(R L j:Plane)) z≤δ*R L j := by
            rcases lt_or_eq_of_le hj with hj|rfl
            · exact hLowerMacro z ⟨hz.1,hz.2.trans ht.2.le⟩ j hj
            · exact hPast hz
          have hh := hTested t htp ht.2.le hWhole
            (fun z hz=>hLower z ⟨hz.1,hz.2.trans ht.2.le⟩)
          exact (hh.2.2.2.1 t ⟨ht.1,le_rfl⟩).2.2.2.1
      have hNear : Good∈𝓝[Icc (0:ℝ) T] t := by
        filter_upwards [(hC t (Ico_subset_Icc_self ht)).eventually (gt_mem_nhds hStrict)] with s hs
        exact hs.le
      have hi : Ioc t T⊆Icc (0:ℝ) T := fun s hs=>⟨ht.1.trans hs.1.le,hs.2⟩
      rw [←nhdsWithin_Ioc_eq_nhdsGT ht.2]
      exact (nhdsWithin_mono t hi) hNear)
  have hWhole (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:ℕ) (hj:j≤N) :
      SourceSupportRadiusContinuity.rawRadius (μ0 j) F (fun _ s=>Z s+(R L j:Plane)) t≤δ*R L j := by
    rcases lt_or_eq_of_le hj with hj|rfl
    · exact hLowerMacro t ht j hj
    · exact hAll ht
  have hResult := hTested T hT le_rfl hWhole hLower
  refine ⟨hResult,?_⟩
  intro k hk Cgeometry Ctail
  subst N
  obtain ⟨hS,hBudget,hStage,hFull⟩ := hResult.2.2.2.2.2 k rfl Cgeometry
  dsimp only [OriginalMaterialDonorQuery.DonorWindow,time]
  simp only [mul_zero,add_zero,sub_zero,zero_add] at *
  refine ⟨hBudget,hStage,hFull,?_,?_⟩
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    omega
  · intro t ht j hj hjk
    have hjEq : j=k+1 := by omega
    subst j
    have hs := hResult.2.2.2.1 t ht
    refine ⟨hs.2.2.2.1.le,?_,?_⟩
    · intro i l hli
      exact (hResult.2.2.2.2.1 t ht i l hli.symm).le
    · exact hs.2.2.1.le.trans (mul_le_mul_of_nonneg_left hRap (d_pos q L (k+1)).le)


/-- One all-later threshold, using the fixed-witness conversion above. -/
theorem exists_threshold {q δ rn ap:ℝ} (hq:3≤q)(hδ:0<δ)(hδmax:δ≤1/64)
    (hrn:0<rn)(hap:0<ap)(hapmax:ap≤1/2)(hrnmax:rn≤ap/64)(B Kmin:ℝ):
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤ap/64 ∧ ∃Cpair≥1,∃K₀≥max 16 Kmin,
    ∀K≥K₀,∃Cstar≥1,∀a<0,∀(u:ℝ→VortexState)(C₀:ℝ),
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u→
      ∀Lbase:ℝ,∃L₀≥Lbase,∀L≥L₀,Real.log 8≤L ∧
      ∀{N:ℕ}{hq0:1<q}(p:Parameters q L B N)
        {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e→∀ψ T:ℝ,0<T→T≤1→
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
      let Z:=TransportedCanonicalReference.reference 1 Ω
      let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (ClusterCorrectedTransport.centers (μ k))
      let macroRadius:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (fun _ t=>Z t+(Scales.R L k:Plane))
      let axes:=fun k t=>CenteredChart.axesCLM (fun j=>center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))
      (∀t∈Icc (0:ℝ) T,∀k<N,macroRadius k t≤δ*Scales.R L k)→
      (∀t∈Icc (0:ℝ) T,∀k<N,axes k t∈SourceQuietChartClosure.sourceBox ∧ core k t≤Scales.d q L k*(rn/2))→
      ((∀t∈Icc (0:ℝ) T,
        TransportedCanonicalReference.reference T Ω t=Z t ∧
        CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0 t=
          CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0 t) ∧
      (let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L N*strength i) (fun i=>μ N i 0);
        Integrable (fun x:Plane=>ω x •x) volume ∧ (∫x:Plane,ω x •x)=0) ∧
      TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ) ∧
      TriggeredHierarchyTopImprovementOnPrefixC1.StrictData q L δ ap Rpair Cstar K T N μ μ0 Ω ∧
      (∀t∈Icc (0:ℝ) T,∀i j:Fin 4,i≠j→(ap/2)*Scales.d q L N<‖center (μ N i t)-center (μ N j t)‖) ∧
      ∀ k:ℕ,N=k+1→∀ Cgeometry:ℝ,
        0<T/Scales.tau q L N ∧
        Cstar*((Scales.eta q L N)^2+HierarchyRemoteClockCapsC1.clockCap q L N*(T/Scales.tau q L N))≤1/8 ∧
        OutgoingStageData q L T 0 (T/Scales.tau q L N) rn ap Rpair Cpair Cstar K ((Scales.eta q L N)^2) N N Ω μ u (Circle.exp ψ) ∧
        FullAgeImpulseData T q L δ 0 Cgeometry K 0 0 (T/Scales.tau q L N) N k Ω μ) ∧
      (∀k:ℕ,N=k+1→∀Cgeometry Ctail:ℝ,
        OriginalMaterialDonorQuery.DonorWindow q L δ rn ap K Rpair Cpair Cstar Cgeometry Ctail
          0 0 0 0 ψ T N k Ω μ μ0 u) := by
  obtain ⟨Rp,hRp,hRrn,hRap,Cp,hCp,K0,hK0,hFactory⟩ :=
    OriginalTopTestedEndpoint.exists_threshold hq hδ hδmax hrn hap hapmax hrnmax B Kmin
  refine ⟨Rp,hRp,hRrn,hRap,Cp,hCp,K0,hK0,?_⟩
  intro K hK
  obtain ⟨Cg,hCg,hGiven⟩ := hFactory K hK
  refine ⟨Cg,hCg,?_⟩
  intro a ha u C0 hSource Lbase
  obtain ⟨Ltop,hLtop,hLater⟩ := hGiven a ha u C0 hSource Lbase
  obtain ⟨Linit,hLinit,_,hInit⟩ :=
    TriggeredInitialCarrierParameters.exists_threshold hq hδ (u 0) Ltop
  obtain ⟨Lbox,hBox⟩ := eventually_atTop.mp
    (ReferenceBox.eventually_all_small (B:=max B 0) hq (le_max_right _ _) (by norm_num : (0:ℝ)<1/16))
  refine ⟨max Linit Lbox,hLtop.trans (hLinit.trans (le_max_left _ _)),?_⟩
  intro L hL
  have hLi := (le_max_left Linit Lbox).trans hL
  have hLt := hLinit.trans hLi
  obtain ⟨hL8,hRun⟩ := hLater L hLt
  have hL0 : 0≤L := (L_pos_of_log_eight_le hL8).le
  have hb (j:ℕ) : B*ReferenceBox.width q L j<1/16 := by
    have hw : 0≤ReferenceBox.width q L j := by
      dsimp only [ReferenceBox.width]
      exact add_nonneg (mul_nonneg (tau_pos q L j).le (Real.rpow_pos_of_pos (h_pos L) _).le) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right (le_max_left B 0) hw).trans_lt
      ((hBox L ((le_max_right Linit Lbox).trans hL)).2 j)
  refine ⟨hL8,?_⟩
  intro N hq0 p e he ψ T hT hT1
  exact from_given_top hq hL0 hδ hRap hb u (hInit L hLi) hT hT1 p he ψ
    (fun H hH hHT=>hRun p he ψ H hH (hHT.trans hT1))

end EulerLean.Patch.OriginalTopLowerMonitors

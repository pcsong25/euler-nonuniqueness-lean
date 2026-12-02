import EulerLean.Patch.OriginalDormantReceiverDifference
import EulerLean.Patch.OriginalMaterialMacroContinuation
import EulerLean.Patch.OriginalMaterialDonorQuery

/-! Before the next finer section, a coarser receiver has a short
native history starting at physical zero. On this whole history its
actual difference stays below half the positive section. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalDormantReceiverContinuation
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 ClusterCorrectedTransport HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedCurrentConcentrationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open MaterialGeometricFirstExit MaterialCombinedGeometricStop OriginalMaterialDonorQuery OriginalStageSeparation
open scoped Topology

/-- Mixed geometry of the already active levels on tested prefixes
suffices for all smaller original receivers. Their own four faces and
the enclosing disks are continued together from the original data. -/
theorem eventually_continue {q B δ rn ap c C Cfr hStar sEnt Csched : ℝ}
    (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64) (hrn : 0<rn) (hrn₁ : rn≤ap/64)
    (hap : 0<ap) (hap₁ : ap≤1/2) (hc : c≤ap/4) (hC : 1≤C) (hh : 0<hStar)
    (he : 0<sEnt) (hCs : 0≤Csched) (u : ℝ→VortexState) :
    ∀ᶠ L : ℝ in atTop,∀ {ε η T : ℝ} {N : ℕ} {hq₀ : 1<q},∀ degrees : Finset ℕ,
    QuietNumericalData q L B ε δ rn η (2*C) degrees → ∀ (p : Parameters q L B N)
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → SelectedCurrentConcentrationCapability q L B δ rn c C Cfr hStar sEnt N p u eQ eT →
    ∀ (ψ : ℝ) (k : ℕ),k<N → 0<T → T≤1 → T≤Csched*(∑ j∈Finset.Icc (k+1) N,tau q L j*(1+ell q L j)) →
    let Ω := fun b : Fin 2=>if b=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))
    let Z := TransportedCanonicalReference.reference 1 (Ω 1)
    let macroR := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane))
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
    let W := region q L δ rn C k (Ω 1) (μ 1) μ₀ Weak
    let I := region q L δ rn C k (Ω 1) (μ 1) μ₀ Strict
    (∀ H∈Ioc (0:ℝ) T,(∀ t∈Icc (0:ℝ) H,W t) → (∀ t∈Icc (0:ℝ) H,∀ j≤N,macroR j t≤δ*R L j) →
      ∀ t∈Icc (0:ℝ) H,∀ j≤N,k<j → StageBounds q L rn ap j (μ 1 j) (core j t) t) →
    (∀ t∈Icc (0:ℝ) T,W t) ∧ (∀ t∈Icc (0:ℝ) T,I t) ∧
    (∀ t∈Icc (0:ℝ) T,∀ j≤N,macroR j t<δ*R L j/2) ∧
    ∀ j : Fin (N+1),(j:ℕ)≤k → CurrentConcentrationData q L δ rn c C Cfr hStar sEnt 0 (T/tau q L j) j Ω μ ∧
      ∀ t∈Icc (0:ℝ) T,|physicalDifference q L j μ t|≤hStar/2 := by
  have hr : rn≤1/16 := by linarith only [hrn₁,hap₁]
  filter_upwards [OriginalMaterialMacroContinuation.eventually_continue (B:=B) hq hδ hδ₁ hrn hrn₁ hap hap₁ (u 0),
    OriginalLowerShortClockConcentration.eventually_on_original_lower (B:=B) (c:=c) (Cfr:=Cfr) hq hδ hδ₁ hrn hr hC hh he hCs,
    OriginalDormantReceiverDifference.eventually_below (B:=B) hq hδ hδ₁ hrn hr hC hh hCs] with L hConf hLower hEarly
  intro ε η T N hq₀ degrees hNum p eQ eT hQ hTag hMatch hConc ψ k hk hT hT₁ hSchedule
  dsimp only
  intro hUpper
  let Ω := fun b : Fin 2=>if b=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))
  let Z := TransportedCanonicalReference.reference 1 (Ω 1)
  let ρ := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane))
  let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
  let W := region q L δ rn C k (Ω 1) (μ 1) μ₀ Weak
  let I := region q L δ rn C k (Ω 1) (μ 1) μ₀ Strict
  have hWidth := hNum.2.2.2.2.2.2.2.2.2.1
  have hStage (H:ℝ) (hH:H∈Ioc (0:ℝ) T) (hW:∀t∈Icc (0:ℝ) H,W t)
      (hM:∀t∈Icc (0:ℝ) H,∀j≤N,ρ j t≤δ*R L j) (t:ℝ) (ht:t∈Icc (0:ℝ) H) (j:ℕ) (hj:j≤N) :
      StageBounds q L rn ap j (μ 1 j) (core j t) t := by
    by_cases h : j≤k
    · have hw := hW t ht ⟨j,Nat.lt_succ_of_le h⟩
      exact Or.inl ⟨hw.2.2.2,hw.1.trans (mul_le_mul_of_nonneg_left (half_le_self hrn.le) (d_pos q L j).le)⟩
    · exact hUpper H hH hW hM t ht j hj (lt_of_not_ge h)
  have hPack (H:ℝ) (hH:H∈Ioc (0:ℝ) T) (hW:∀t∈Icc (0:ℝ) H,W t) :
      (∀ t∈Icc (0:ℝ) H,∀ j≤N,ρ j t<δ*R L j/2) ∧ (∀ t∈Icc (0:ℝ) H,I t) ∧
      ∀ j:Fin (N+1),(j:ℕ)≤k → CurrentConcentrationData q L δ rn c C Cfr hStar sEnt 0 (H/tau q L j) j Ω μ ∧
        ∀ t∈Icc (0:ℝ) H,|physicalDifference q L j μ t|≤hStar/2 := by
    have hH₁ := hH.2.trans hT₁
    have hS := hH.2.trans hSchedule
    have hHalf := (hConf hWidth p hTag ψ H hH.1.le hH₁ (fun S hSH =>
      hStage S ⟨hSH.1,hSH.2.trans hH.2⟩ (fun z hz=>hW z ⟨hz.1,hz.2.trans hSH.2⟩))).1
    have hM (t:ℝ) (ht:t∈Icc (0:ℝ) H) (j:ℕ) (hj:j≤N) : ρ j t≤δ*R L j :=
      (hHalf t ht j hj).le.trans (half_le_self (mul_nonneg hδ.le (R_pos L j).le))
    have hSep := OriginalStageSeparation.on_tests hδ.le hH₁ hrn hrn₁ hap₁ p (u 0) hTag ψ hM (hStage H hH hW hM)
    have hGap (t:ℝ) (ht:t∈Ioo (0:ℝ) H) (j:ℕ) (hj:j≤N) (i l:Fin 4) (hil:l≠i) :
        c*d q L j+2*core j t≤‖centers (μ 1 j) i t-centers (μ 1 j) l t‖ := by
      have ht' := Ioo_subset_Icc_self ht
      have h1 : core j t≤(ap/2)*d q L j/32 := hSep.2 t ht' j hj
      have h2 := mul_le_mul_of_nonneg_right hc (d_pos q L j).le
      exact (by nlinarith only [h1,h2,mul_nonneg hap.le (d_pos q L j).le] :
        c*d q L j+2*core j t≤(ap/2)*d q L j).trans (hSep.1 t ht' j hj i l hil)
    have hRows (j:Fin (N+1)) (hj:(j:ℕ)≤k) := hLower degrees hNum p u eQ eT hQ hTag hMatch hConc ψ (k+1)
      (Nat.succ_le_of_lt hk) j (Nat.lt_succ_of_le hj) hH.1 hH₁ hS hM
      (fun t ht=>(hW t ht ⟨j,Nat.lt_succ_of_le hj⟩).2.2.2)
      (fun t ht=>(hW t ht ⟨j,Nat.lt_succ_of_le hj⟩).1)
      (fun t ht=>(hW t ht ⟨j,Nat.lt_succ_of_le hj⟩).2.2.1)
      (fun t ht l hl=>hGap t ht l (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hl))))
    refine ⟨hHalf,?_,?_⟩
    · intro t ht j
      have hj := Nat.le_of_lt_succ j.isLt
      exact (hRows ⟨j,Nat.lt_succ_of_le (hj.trans hk.le)⟩ hj).2.2 t ht
    · intro j hj
      refine ⟨(hRows j hj).1,?_⟩
      exact hEarly degrees hNum p u eQ eT hQ hTag hMatch ψ j (Nat.lt_succ_of_le hj) (Nat.succ_le_of_lt hk)
        hH.1 hH₁ hS hM (fun t ht=>(hW t ht ⟨j,Nat.lt_succ_of_le hj⟩).2.2.2)
        (fun t ht=>(hW t ht ⟨j,Nat.lt_succ_of_le hj⟩).1) (fun t ht=>(hW t ht ⟨j,Nat.lt_succ_of_le hj⟩).2.2.1)
  have hI₀ : I 0 := MaterialGeometricFirstExit.entry_at_physical_zero hk p u eQ eT hQ hTag hMatch ψ
  have hPast (t:ℝ) (ht:t∈Icc (0:ℝ) 0) : W t := by
    have ht₀ := le_antisymm ht.2 ht.1
    subst t
    intro j
    exact ⟨(hI₀ j).1.le,(hI₀ j).2.1.le,(hI₀ j).2.2.1.le,interior_subset (hI₀ j).2.2.2⟩
  obtain ⟨hW,hI⟩ := MaterialGeometricFirstExit.on_original_tags le_rfl hT.le hT₁ hk.le p (u 0) hTag ψ hPast hI₀
    (fun H hH hWH=>(hPack H hH hWH).2.1 H ⟨hH.1.le,le_rfl⟩)
  have hFin := hPack T ⟨hT,le_rfl⟩ hW
  exact ⟨hW,hI,hFin.1,hFin.2.2⟩

end EulerLean.Patch.OriginalDormantReceiverContinuation
